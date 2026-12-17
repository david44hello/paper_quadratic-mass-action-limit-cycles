/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import PositiveCycles.Finiteness.ZoomScale
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Select a convergent sequence of vertical returns and bound its scaled paths -/

@[expose] public section
noncomputable section
namespace PositiveCycles.Magnify
open Set Filter Topology Plane Spin LocalFlow
open scoped ContDiff

variable {f : Field} {p q z : Point} {C D : Orbit} {a l h s L N : ℝ} {φ ψ x y : ℝ → ℝ}

variable {w v : Point} {γ : ℝ → Point} {t T : ℝ}

variable {r b B : ℝ}

theorem bound_path {K : Set Point} (hk : IsCompact K) (hz : z ∈ K)
    (hf : Equilibrium f z) (B : ℝ) :
    ∃ R : ℝ, ∀ r > (0:ℝ), ∀ (γ : ℝ → Point) (T : ℝ),
      PeriodicSolution f γ T → γ 0 = z + r • up → range γ ⊆ K →
        ∀ t ∈ Icc (0:ℝ) B, ‖path f z r t‖ ≤ R := by
  obtain ⟨k,hk'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    f.smooth.locallyLipschitz.locallyLipschitzOn
  refine ⟨‖up‖ * Real.exp (k * B),?_⟩
  intro r hr γ T hγ h₀ hK t ht
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f.eval) (s := fun _ => K)
    (a := 0) (b := t) (g := fun _ => z) (δ := dist (γ 0) z)
    (fun _ _ => hk') hγ.continuous.continuousOn
    (fun s _ => (hγ.2.2.1 s).hasDerivWithinAt)
    (fun s _ => hK (mem_range_self _)) continuousOn_const
    (fun s _ => by rw [show f.eval z = 0 from hf]; exact (hasDerivAt_const s z).hasDerivWithinAt)
    (fun _ _ => hz) le_rfl t (right_mem_Icc.mpr ht.1)
  rw [dist_eq_norm,dist_eq_norm,← recover hf hr hγ h₀ t,h₀,add_sub_cancel_left,
    add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sub_zero,mul_assoc] at h
  exact ((mul_le_mul_iff_right₀ hr).mp h).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 k.coe_nonneg)) (norm_nonneg _))

theorem accumulate (hf : Canonical f p q) (hz : z = p ∨ z = q)
    (hb : 0 < f.Q.xy) (he : Balance.atZero f ≠ Balance.atInfinity f)
    (hi : (Nest f z).Infinite) : Nonempty (Accumulation f z) := by
  let C := Set.Infinite.natEmbedding (Nest f z) hi
  have ho : Occupied f z := hi.nonempty
  obtain ⟨K,hk,hK,_,hs⟩ := Envelope.compact_nest hf hz ho hb he
  obtain ⟨b,B,hb',_,hp⟩ := periods hf hz ho hb he
  have h (n : ℕ) : ∃ r : ℝ, 0 < r ∧ z + r • up ∈ (C n).val :=
    (Coverage.ray_unique (C n).property.1.1 (C n).property.2 up_ne).exists
  choose r hr hm using h
  have hinj : Function.Injective r := by
    intro i j heq
    apply C.injective
    apply Subtype.ext
    by_contra hn
    have hdis := (C i).property.1.1.disjoint (C j).property.1.1 hn
    exact disjoint_left.mp hdis (hm i) (heq.symm ▸ hm j)
  choose γ T ht hγ hC h₀ _ using
    (fun n => hp _ (C n).property _ (hm n))
  have hrange (n) : range (γ n) ∈ Nest f z := by rw [hC]; exact (C n).property
  have hm' (n : ℕ) : (γ n 0,T n) ∈ K ×ˢ Icc b B :=
    ⟨hs _ (hrange n) (mem_range_self _),ht n⟩
  obtain ⟨⟨w,P⟩,hw,φ,hφ,hseq⟩ := (hk.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (γ n 0,T n)) hm'
  have hfix := fixed hf hz
  obtain ⟨R,hR⟩ := bound_path hk hK hfix P
  refine ⟨⟨r ∘ φ,T ∘ φ,w.2-z.2,P,hinj.comp hφ.injective,fun n => hr _,?_,
    hseq.snd_nhds,hb'.trans_le hw.2.1,fun n => ⟨_,hγ _,h₀ _,hrange _⟩,
    R,fun n => hR _ (hr _) _ _ (hγ _) (h₀ _) (hs _ (hrange _))⟩⟩
  have hx : Tendsto (fun n => (γ (φ n) 0).2-z.2) atTop (𝓝 (w.2-z.2)) :=
    hseq.fst_nhds.snd_nhds.sub tendsto_const_nhds
  simpa [h₀,up,Function.comp_def] using hx

end PositiveCycles.Magnify
