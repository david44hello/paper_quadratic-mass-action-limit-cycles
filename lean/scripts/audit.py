#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
"""Check source hygiene, comparator configuration, and axiom dependencies."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_TARGET = "PlanarQuadraticCycles.two_occupied_positive_nests_unique"
EXPECTED_UNDERLYING = "PositiveCycles.theorem_A_direct"
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
FORBIDDEN_CHALLENGE = re.compile(
    r"\b(?:admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
IDENT = r"[^\W\d][\w']*"
NAME = re.compile(rf"{IDENT}(?:\.{IDENT})*")
REPORT = re.compile(
    rf"^'({NAME.pattern})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)


def fail_walk(error):
    raise error


def scan_sources():
    """Scan local Lean files, including comments, strings, and hidden files."""
    violations = []
    for folder, dirs, files in os.walk(ROOT, onerror=fail_walk):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake"})
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = Path(folder) / filename
            rel = path.relative_to(ROOT).as_posix()
            pattern = FORBIDDEN_CHALLENGE if rel == "RegistryChallenge.lean" else FORBIDDEN
            source = path.read_text(encoding="utf-8")
            for match in pattern.finditer(source):
                line = source.count("\n", 0, match.start()) + 1
                violations.append(f"{rel}:{line}: {match.group()}")
    challenge = (ROOT / "RegistryChallenge.lean").read_text(encoding="utf-8")
    if len(re.findall(r"\bsorry\b", challenge)) != 1:
        violations.append("RegistryChallenge.lean must contain exactly one comparison placeholder.")
    if violations:
        raise ValueError("Forbidden Lean source constructs:\n" + "\n".join(violations))


def validate_config():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    expected = {
        "challenge_module": "RegistryChallenge",
        "solution_module": "RegistrySolution",
        "theorem_names": [EXPECTED_TARGET],
        "definition_names": [],
        "permitted_axioms": sorted(PERMITTED),
        "enable_nanoda": True,
    }
    normalized = dict(config)
    if isinstance(normalized.get("permitted_axioms"), list):
        normalized["permitted_axioms"] = sorted(normalized["permitted_axioms"])
    if normalized != expected:
        raise ValueError("Unexpected comparator.json configuration.")


def read_claims():
    locations = {}
    compared = []
    mapped = unmapped = 0
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", strict=True)
        header = next(rows, [])
        if header.count("lean_declaration") != 1 or header.count("role") != 1:
            raise ValueError("CLAIM_MAP.tsv must have lean_declaration and role columns")
        col_decl = header.index("lean_declaration")
        col_role = header.index("role")
        for row in rows:
            if not row:
                continue
            if len(row) != len(header):
                raise ValueError(f"CLAIM_MAP.tsv:{rows.line_num}: expected {len(header)} fields")
            name = row[col_decl].strip()
            role = row[col_role].strip()
            if not name:
                unmapped += 1
                continue
            if not NAME.fullmatch(name):
                raise ValueError(f"CLAIM_MAP.tsv:{rows.line_num}: invalid declaration {name!r}")
            if role not in {"compared", "support"}:
                raise ValueError(f"CLAIM_MAP.tsv:{rows.line_num}: invalid role {role!r}")
            if role == "compared":
                compared.append(name)
            locations.setdefault(name, set()).add(rows.line_num)
            mapped += 1
    if compared != [EXPECTED_TARGET]:
        raise ValueError(f"Expected single compared row [{EXPECTED_TARGET!r}], got {compared!r}")
    if set(locations.keys()) != {EXPECTED_TARGET, EXPECTED_UNDERLYING}:
        raise ValueError("CLAIM_MAP.tsv must cover the compared declaration and PositiveCycles.theorem_A_direct.")
    return locations, mapped, unmapped


def check_reports(expected_names, output):
    reports = {}
    for match in REPORT.finditer(output):
        name, listing = match.groups()
        if name in reports:
            raise ValueError(f"Duplicate axiom report for {name}")
        axioms = {a.strip() for a in listing.split(",") if a.strip()} if listing else set()
        extra = axioms - PERMITTED
        if extra:
            raise ValueError(f"{name} has unapproved dependencies: {', '.join(sorted(extra))}")
        reports[name] = sorted(axioms)
    if set(reports.keys()) != set(expected_names):
        raise ValueError(
            f"Axiom reports differ from CLAIM_MAP.tsv: missing {sorted(set(expected_names) - reports.keys())}, "
            f"unexpected {sorted(reports.keys() - set(expected_names))}"
        )
    return reports


def probe(names):
    run = subprocess.run(
        ["lake", "env", "lean", "-j1", "PrintAxioms.lean"],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    print(run.stdout, end="")
    return check_reports(names, run.stdout)


def test_reports():
    valid = "'p' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
    check_reports(["p"], valid)
    check_reports(["p"], "'p' does not depend on any axioms\n")
    for invalid in ("", valid + valid, valid.replace("propext", "unexpected"), valid.replace("'p'", "'q'")):
        try:
            check_reports(["p"], invalid)
        except ValueError:
            continue
        raise RuntimeError("An invalid dependency report was accepted.")
    print("PASS static self-tests (comparator config, CLAIM_MAP, source scan, report parser).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true", help="check config, sources, and claim-map syntax")
    parser.add_argument("--test", action="store_true", help="run static parser and config self-tests")
    args = parser.parse_args()
    validate_config()
    scan_sources()
    locations, mapped, unmapped = read_claims()
    if args.test:
        test_reports()
        return
    if args.scan:
        print(f"PASS source scan and CLAIM_MAP syntax ({mapped} mapped, {unmapped} unmapped).")
        return
    reports = probe(sorted(locations))
    print(f"PASS axiom audit ({len(reports)} declarations, strictly within {sorted(PERMITTED)}).")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, csv.Error, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")
