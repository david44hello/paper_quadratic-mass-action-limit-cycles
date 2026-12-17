#!/usr/bin/env python3
"""Verify the mapped declarations and their Lean dependency reports."""
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.M)
TARGETS = ["PositiveCycles." + suffix for suffix in (
    "theorem_A_direct", "corollary_B_full", "eleven_full", "Examples.eight_cycles_direct"
)]


def validate_config():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    expected = {
        "challenge_module": "RegistryChallenge",
        "solution_module": "RegistrySolution",
        "theorem_names": TARGETS,
        "definition_names": [],
        "permitted_axioms": sorted(STANDARD),
    }
    config["permitted_axioms"] = sorted(config["permitted_axioms"])
    if config != expected:
        sys.exit("Unexpected comparator configuration.")


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    names = [row["declaration"] for row in rows]
    compared = [row["declaration"] for row in rows if row["role"] == "compared"]
    if compared != TARGETS or names[:len(TARGETS)] != TARGETS:
        sys.exit("Comparison targets and claim map disagree.")
    if len(names) != len(set(names)):
        sys.exit("Duplicate declaration in the map.")
    for row in rows:
        path = ROOT / (row["module"].replace(".", "/") + ".lean")
        if not path.is_file() or row["role"] not in {"support", "compared"}:
            sys.exit(f"Check the module or role of {row['declaration']}.")
        if not row["tex_lines"] or not row["claim"] or None in row:
            sys.exit(f"Incomplete or malformed claim for {row['declaration']}.")
    return names


def probes(names):
    def read_commands(filename, command):
        source = (ROOT / filename).read_text(encoding="utf-8")
        return re.findall("^" + re.escape(command) + r"(\S+)$", source, re.M)

    quick = read_commands("PrintAxioms.lean", "#print axioms ")
    if quick != read_commands("PrintAxioms.lean", "#check @"):
        sys.exit("Quick type and dependency reports differ.")
    if quick[:len(TARGETS)] != TARGETS or not set(quick) <= set(names) or len(quick) != len(set(quick)):
        sys.exit("Unexpected quick probe selection.")
    if read_commands("Audit.lean", "#print axioms ") != names:
        sys.exit("Audit.lean and CLAIM_MAP.tsv differ.")
    return [("PrintAxioms.lean", quick), ("Audit.lean", names)]


def check_reports(names, output):
    results = REPORT.findall(output)
    if [name for name, _ in results] != names:
        raise ValueError("The Lean reports do not exactly match the requested declaration list.")
    for name, entries in results:
        extra = {entry.strip() for entry in entries.split(",") if entry.strip()} - STANDARD
        if extra:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(extra)}")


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
    print("Map, comparator configuration and report parser passed the static tests.")


def main():
    validate_config()
    names = claims()
    jobs = probes(names)
    if sys.argv[1:] == ["--test"]:
        test_reports()
        return
    if sys.argv[1:]:
        sys.exit("Usage: python3 scripts/audit.py [--test]")
    for probe, expected in jobs:
        result = subprocess.run(["lake", "env", "lean", "-j1", probe], cwd=ROOT,
                                stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="")
        result.check_returncode()
        check_reports(expected, result.stdout)
    print(f"Verified dependency reports for {len(names)} mapped declarations including {len(TARGETS)} comparison targets.")


if __name__ == "__main__":
    main()
