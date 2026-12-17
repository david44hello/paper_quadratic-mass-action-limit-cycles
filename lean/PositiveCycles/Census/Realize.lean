/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Census.Index
public import PositiveCycles.Census.Orientation
public import PositiveCycles.Census.Critical
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! # Regularity, singularity and two distinct equilibria in one rate family -/

@[expose] public section
noncomputable section
namespace PositiveCycles

open Set Filter Topology

namespace Census

variable {d : Diagram} {I : Indices} {k : Site → ℝ} {f : Field} {z w : Point}

theorem different (hz : Positive z) (hw : Positive w) (hne : z ≠ w) :
    (Real.log w.1 - Real.log z.1, Real.log w.2 - Real.log z.2) ≠ (0:Point) := by
  intro h
  apply hne
  have h₁ : Real.log w.1 - Real.log z.1 = 0 := congrArg Prod.fst h
  have h₂ : Real.log w.2 - Real.log z.2 = 0 := congrArg Prod.snd h
  exact Prod.ext (Real.log_injOn_pos hz.1 hw.1 (sub_eq_zero.mp h₁).symm)
    (Real.log_injOn_pos hz.2 hw.2 (sub_eq_zero.mp h₂).symm)

theorem log_flow (d : Diagram) (I : Indices) (hk : ∀ i, 0 < k i) (hz : Positive z) (hw : Positive w) :
    (table d I).affine (0,Real.log w.1 - Real.log z.1,Real.log w.2 - Real.log z.2) =
      logs (flow I k w) - logs (flow I k z) := by
  funext i
  simp only [logs,flow,Pi.sub_apply,Real.log_mul (hk _).ne' (power_pos hw _).ne',
    Real.log_mul (hk _).ne' (power_pos hz _).ne']
  simp only [power,Real.log_mul (pow_pos hz.1 _).ne' (pow_pos hz.2 _).ne',
    Real.log_mul (pow_pos hw.1 _).ne' (pow_pos hw.2 _).ne',Real.log_pow,Table.affine,
    table,X,Y,Function.comp_apply,LinearMap.coe_mk,AddHom.coe_mk]
  ring

namespace Enumerates

variable (e : Enumerates d I)
include e

theorem regular_iff : Regular (Class d) ↔ (table d I).HasRegular := by
  rw [Regular,same_sign_cases (fun x => x ≠ 0)]
  constructor
  · rintro ⟨g,hg,p,hp,he⟩
    obtain ⟨r,hr,rfl⟩ := write_rates hg
    exact ⟨_,e.good hr hp,by rw [e.determinant]; exact mul_ne_zero (mul_pos hp.1.1 hp.1.2).ne' he⟩
  rintro ⟨q,hq,hn⟩
  obtain ⟨f,hf,hp,h⟩ := e.realize hq
  exact ⟨f,hf,_,hp,by rwa [h]⟩

theorem singular_iff : Singular (Class d) ↔ (table d I).HasSingular := by
  rw [Singular,same_sign_cases (fun x => x = 0)]
  constructor
  · rintro ⟨g,hg,p,hp,he⟩
    obtain ⟨r,hr,rfl⟩ := write_rates hg
    exact ⟨_,e.good hr hp,by rw [e.determinant,he,mul_zero]⟩
  rintro ⟨q,hq,hn⟩
  obtain ⟨f,hf,hp,h⟩ := e.realize hq
  exact ⟨f,hf,_,hp,h.trans hn⟩

theorem interpolate (hr : Regular (Class d)) (hf : f ∈ Family d)
    (hz : PosEq f z) (hw : PosEq f w) (hne : z ≠ w) :
    ∃ q r, (table d I).Good q ∧ (table d I).Good r ∧
      (table d I).Q q = z.1*z.2*f.det z ∧ (table d I).Q r = w.1*w.2*f.det w ∧
      (¬ ∃ k : ℝ, 0 < k ∧ r = k • q) ∧
      ∃ t ∈ Ioo (0:ℝ) 1, (table d I).Q (blend q r t) = 0 := by
  obtain ⟨k,hk,rfl⟩ := write_rates hf
  exact ⟨_,_,e.good hk hz,e.good hk hw,e.determinant _ _,e.determinant _ _,
    fun he => different hz.1 hw.1 hne (Table.projective (e.regular_iff.mp hr)
      (e.good hk hz).1 (log_flow d I hk hz.1 hw.1) he),
    Table.critical (e.regular_iff.mp hr) (e.good hk hz) (e.good hk hw)
      (log_flow d I hk hz.1 hw.1) (different hz.1 hw.1 hne)⟩

end Enumerates

end Census
end PositiveCycles
