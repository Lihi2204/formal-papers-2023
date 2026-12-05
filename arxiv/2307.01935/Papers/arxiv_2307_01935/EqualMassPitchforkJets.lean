module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01935.EqualMassBifurcation
public import Papers.arxiv_2307_01935.EqualMassTrapezoid

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pairwise Equal-Mass `ℬ_{TP}(r₂)` Pitchfork Derivatives & 3-Jet Calculations

Formalization of the radial derivatives `hasDerivAt_trapH` of the trapezoid Hessian entries at
`ℓ₁ = 3 / 4` and the exact third directional derivative `trap_l_jet` (`l = (1 / 3) f_{u₁ u₁ u₁}`)
along the null eigenvector `(P₁₁, P₁₂)` at `(π / 2, π / 2)` (`arXiv:2307.01935v1`, Section 5.3.3,
lines 1675–1683), proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2307_01935

open Filter Matrix Set
open scoped Topology ContDiff

/-! ### 1. 3-Jet Algebra at `0` -/

private lemma cd_ev_diff {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ (n + 1) f 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s :=
  (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)

private def HasJet1 (f : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  ContDiffAt ℝ 1 f 0 ∧ f 0 = v₀ ∧ deriv f 0 = v₁

private def HasJet2 (f : ℝ → ℝ) (v₀ v₁ v₂ : ℝ) : Prop :=
  ContDiffAt ℝ 2 f 0 ∧ f 0 = v₀ ∧ HasJet1 (deriv f) v₁ v₂

private def HasJet3 (f : ℝ → ℝ) (v₀ v₁ v₂ v₃ : ℝ) : Prop :=
  ContDiffAt ℝ 3 f 0 ∧ f 0 = v₀ ∧ HasJet2 (deriv f) v₁ v₂ v₃

private lemma hasJet1_of_hasJet2 {f : ℝ → ℝ} {v₀ v₁ v₂ : ℝ} (hf : HasJet2 f v₀ v₁ v₂) :
    HasJet1 f v₀ v₁ := ⟨hf.1.of_le (by norm_num), hf.2.1, hf.2.2.2.1⟩

private lemma hasJet2_of_hasJet3 {f : ℝ → ℝ} {v₀ v₁ v₂ v₃ : ℝ} (hf : HasJet3 f v₀ v₁ v₂ v₃) :
    HasJet2 f v₀ v₁ v₂ :=
  ⟨hf.1.of_le (by norm_num), hf.2.1, hasJet1_of_hasJet2 hf.2.2⟩

private lemma hasJet3_deriv_three {f : ℝ → ℝ} {v₀ v₁ v₂ v₃ : ℝ}
    (hf : HasJet3 f v₀ v₁ v₂ v₃) : deriv (deriv (deriv f)) 0 = v₃ := hf.2.2.2.2.2.2

private lemma hasJet1_congr {f g : ℝ → ℝ} {v₀ v₁ : ℝ} (heq : f =ᶠ[𝓝 0] g)
    (hg : HasJet1 g v₀ v₁) : HasJet1 f v₀ v₁ :=
  ⟨hg.1.congr_of_eventuallyEq heq, (heq.self_of_nhds).trans hg.2.1, heq.deriv_eq.trans hg.2.2⟩

private lemma hasJet2_congr {f g : ℝ → ℝ} {v₀ v₁ v₂ : ℝ} (heq : f =ᶠ[𝓝 0] g)
    (hg : HasJet2 g v₀ v₁ v₂) : HasJet2 f v₀ v₁ v₂ :=
  ⟨hg.1.congr_of_eventuallyEq heq, (heq.self_of_nhds).trans hg.2.1,
    hasJet1_congr heq.deriv hg.2.2⟩

private lemma hasJet3_congr {f g : ℝ → ℝ} {v₀ v₁ v₂ v₃ : ℝ} (heq : f =ᶠ[𝓝 0] g)
    (hg : HasJet3 g v₀ v₁ v₂ v₃) : HasJet3 f v₀ v₁ v₂ v₃ :=
  ⟨hg.1.congr_of_eventuallyEq heq, (heq.self_of_nhds).trans hg.2.1,
    hasJet2_congr heq.deriv hg.2.2⟩

private lemma hasJet1_const (c : ℝ) : HasJet1 (fun _ ↦ c) c 0 :=
  ⟨contDiffAt_const, rfl, deriv_const 0 c⟩

private lemma hasJet2_const (c : ℝ) : HasJet2 (fun _ ↦ c) c 0 0 :=
  ⟨contDiffAt_const, rfl, hasJet1_congr (Eventually.of_forall fun _ ↦ deriv_const _ c)
    (hasJet1_const 0)⟩

private lemma hasJet3_const (c : ℝ) : HasJet3 (fun _ ↦ c) c 0 0 0 :=
  ⟨contDiffAt_const, rfl, hasJet2_congr (Eventually.of_forall fun _ ↦ deriv_const _ c)
    (hasJet2_const 0)⟩

private lemma hasJet1_add {f g : ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ}
    (hf : HasJet1 f f₀ f₁) (hg : HasJet1 g g₀ g₁) :
    HasJet1 (fun s ↦ f s + g s) (f₀ + g₀) (f₁ + g₁) :=
  ⟨hf.1.add hg.1, by simp [hf.2.1, hg.2.1],
    by rw [((hf.1.differentiableAt one_ne_zero).hasDerivAt.fun_add
      (hg.1.differentiableAt one_ne_zero).hasDerivAt).deriv, hf.2.2, hg.2.2]⟩

private lemma hasJet2_add {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2 f f₀ f₁ f₂) (hg : HasJet2 g g₀ g₁ g₂) :
    HasJet2 (fun s ↦ f s + g s) (f₀ + g₀) (f₁ + g₁) (f₂ + g₂) := by
  refine ⟨hf.1.add hg.1, by simp [hf.2.1, hg.2.1], hasJet1_congr ?_ (hasJet1_add hf.2.2 hg.2.2)⟩
  filter_upwards [cd_ev_diff hf.1, cd_ev_diff hg.1] with s hfs hgs
  exact (hfs.hasDerivAt.fun_add hgs.hasDerivAt).deriv

private lemma hasJet3_add {f g : ℝ → ℝ} {f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : ℝ}
    (hf : HasJet3 f f₀ f₁ f₂ f₃) (hg : HasJet3 g g₀ g₁ g₂ g₃) :
    HasJet3 (fun s ↦ f s + g s) (f₀ + g₀) (f₁ + g₁) (f₂ + g₂) (f₃ + g₃) := by
  refine ⟨hf.1.add hg.1, by simp [hf.2.1, hg.2.1], hasJet2_congr ?_ (hasJet2_add hf.2.2 hg.2.2)⟩
  filter_upwards [cd_ev_diff hf.1, cd_ev_diff hg.1] with s hfs hgs
  exact (hfs.hasDerivAt.fun_add hgs.hasDerivAt).deriv

private lemma hasJet1_smul (c : ℝ) {f : ℝ → ℝ} {f₀ f₁ : ℝ} (hf : HasJet1 f f₀ f₁) :
    HasJet1 (fun s ↦ c * f s) (c * f₀) (c * f₁) :=
  ⟨contDiffAt_const.mul hf.1, by simp [hf.2.1],
    by rw [(hf.1.differentiableAt one_ne_zero).hasDerivAt.const_mul c |>.deriv, hf.2.2]⟩

private lemma hasJet2_smul (c : ℝ) {f : ℝ → ℝ} {f₀ f₁ f₂ : ℝ} (hf : HasJet2 f f₀ f₁ f₂) :
    HasJet2 (fun s ↦ c * f s) (c * f₀) (c * f₁) (c * f₂) := by
  refine ⟨contDiffAt_const.mul hf.1, by simp [hf.2.1], hasJet1_congr ?_ (hasJet1_smul c hf.2.2)⟩
  filter_upwards [cd_ev_diff hf.1] with s hfs; exact (hfs.hasDerivAt.const_mul c).deriv

private lemma hasJet3_smul (c : ℝ) {f : ℝ → ℝ} {f₀ f₁ f₂ f₃ : ℝ} (hf : HasJet3 f f₀ f₁ f₂ f₃) :
    HasJet3 (fun s ↦ c * f s) (c * f₀) (c * f₁) (c * f₂) (c * f₃) := by
  refine ⟨contDiffAt_const.mul hf.1, by simp [hf.2.1], hasJet2_congr ?_ (hasJet2_smul c hf.2.2)⟩
  filter_upwards [cd_ev_diff hf.1] with s hfs; exact (hfs.hasDerivAt.const_mul c).deriv

private lemma hasJet1_sub {f g : ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ}
    (hf : HasJet1 f f₀ f₁) (hg : HasJet1 g g₀ g₁) :
    HasJet1 (fun s ↦ f s - g s) (f₀ - g₀) (f₁ - g₁) := by
  simpa [sub_eq_add_neg] using hasJet1_add hf (hasJet1_smul (-1) hg)

private lemma hasJet2_sub {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2 f f₀ f₁ f₂) (hg : HasJet2 g g₀ g₁ g₂) :
    HasJet2 (fun s ↦ f s - g s) (f₀ - g₀) (f₁ - g₁) (f₂ - g₂) := by
  simpa [sub_eq_add_neg] using hasJet2_add hf (hasJet2_smul (-1) hg)

private lemma hasJet3_sub {f g : ℝ → ℝ} {f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : ℝ}
    (hf : HasJet3 f f₀ f₁ f₂ f₃) (hg : HasJet3 g g₀ g₁ g₂ g₃) :
    HasJet3 (fun s ↦ f s - g s) (f₀ - g₀) (f₁ - g₁) (f₂ - g₂) (f₃ - g₃) := by
  simpa [sub_eq_add_neg] using hasJet3_add hf (hasJet3_smul (-1) hg)

private lemma hasJet1_mul {f g : ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ}
    (hf : HasJet1 f f₀ f₁) (hg : HasJet1 g g₀ g₁) :
    HasJet1 (fun s ↦ f s * g s) (f₀ * g₀) (f₁ * g₀ + f₀ * g₁) :=
  ⟨hf.1.mul hg.1, by simp [hf.2.1, hg.2.1], by
    rw [((hf.1.differentiableAt one_ne_zero).hasDerivAt.fun_mul
      (hg.1.differentiableAt one_ne_zero).hasDerivAt).deriv, hf.2.1, hf.2.2, hg.2.1, hg.2.2]⟩

private lemma hasJet2_mul {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2 f f₀ f₁ f₂) (hg : HasJet2 g g₀ g₁ g₂) :
    HasJet2 (fun s ↦ f s * g s) (f₀ * g₀) (f₁ * g₀ + f₀ * g₁)
      (f₂ * g₀ + 2 * f₁ * g₁ + f₀ * g₂) := by
  have hm : HasJet1 (fun s ↦ deriv f s * g s + f s * deriv g s) (f₁ * g₀ + f₀ * g₁)
      (f₂ * g₀ + 2 * f₁ * g₁ + f₀ * g₂) := by
    convert hasJet1_add (hasJet1_mul hf.2.2 (hasJet1_of_hasJet2 hg))
      (hasJet1_mul (hasJet1_of_hasJet2 hf) hg.2.2) using 1
    ring
  refine ⟨hf.1.mul hg.1, by simp [hf.2.1, hg.2.1], hasJet1_congr ?_ hm⟩
  filter_upwards [cd_ev_diff hf.1, cd_ev_diff hg.1] with s hfs hgs
  exact (hfs.hasDerivAt.fun_mul hgs.hasDerivAt).deriv

private lemma hasJet3_mul {f g : ℝ → ℝ} {f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : ℝ}
    (hf : HasJet3 f f₀ f₁ f₂ f₃) (hg : HasJet3 g g₀ g₁ g₂ g₃) :
    HasJet3 (fun s ↦ f s * g s) (f₀ * g₀) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * f₁ * g₁ + f₀ * g₂)
      (f₃ * g₀ + 3 * f₂ * g₁ + 3 * f₁ * g₂ + f₀ * g₃) := by
  have hm : HasJet2 (fun s ↦ deriv f s * g s + f s * deriv g s) (f₁ * g₀ + f₀ * g₁)
      (f₂ * g₀ + 2 * f₁ * g₁ + f₀ * g₂) (f₃ * g₀ + 3 * f₂ * g₁ + 3 * f₁ * g₂ + f₀ * g₃) := by
    convert hasJet2_add (hasJet2_mul hf.2.2 (hasJet2_of_hasJet3 hg))
      (hasJet2_mul (hasJet2_of_hasJet3 hf) hg.2.2) using 1 <;> ring
  refine ⟨hf.1.mul hg.1, by simp [hf.2.1, hg.2.1], hasJet2_congr ?_ hm⟩
  filter_upwards [cd_ev_diff hf.1, cd_ev_diff hg.1] with s hfs hgs
  exact (hfs.hasDerivAt.fun_mul hgs.hasDerivAt).deriv

private lemma hasJet1_comp_neg {f : ℝ → ℝ} {v₀ v₁ : ℝ} (hf : HasJet1 f v₀ v₁) :
    HasJet1 (fun s ↦ f (-s)) v₀ (-v₁) := by
  have hc : ContDiffAt ℝ 1 (fun s ↦ f (-s)) 0 :=
    (by simpa using hf.1 : ContDiffAt ℝ 1 f (-id (0 : ℝ))).comp (0 : ℝ) contDiffAt_id.neg
  refine ⟨hc, by simpa using hf.2.1, ?_⟩
  have hd : HasDerivAt f v₁ (-0) := by
    simpa [hf.2.2] using (hf.1.differentiableAt one_ne_zero).hasDerivAt
  simpa [Function.comp_def] using (hd.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg).deriv

private lemma hasJet2_comp_neg {f : ℝ → ℝ} {v₀ v₁ v₂ : ℝ} (hf : HasJet2 f v₀ v₁ v₂) :
    HasJet2 (fun s ↦ f (-s)) v₀ (-v₁) v₂ := by
  have hc : ContDiffAt ℝ 2 (fun s ↦ f (-s)) 0 :=
    (by simpa using hf.1 : ContDiffAt ℝ 2 f (-id (0 : ℝ))).comp (0 : ℝ) contDiffAt_id.neg
  have hm : HasJet1 (fun s ↦ -1 * deriv f (-s)) (-v₁) v₂ := by
    simpa using hasJet1_smul (-1) (hasJet1_comp_neg hf.2.2)
  refine ⟨hc, by simpa using hf.2.1, hasJet1_congr ?_ hm⟩
  have ht : Tendsto (Neg.neg : ℝ → ℝ) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_neg : ContinuousAt Neg.neg (0 : ℝ)).tendsto
  filter_upwards [ht.eventually (cd_ev_diff hf.1)] with s hfs
  simpa [Function.comp_def] using (hfs.hasDerivAt.comp s (hasDerivAt_id' s).neg).deriv

private lemma hasJet3_comp_neg {f : ℝ → ℝ} {v₀ v₁ v₂ v₃ : ℝ} (hf : HasJet3 f v₀ v₁ v₂ v₃) :
    HasJet3 (fun s ↦ f (-s)) v₀ (-v₁) v₂ (-v₃) := by
  have hc : ContDiffAt ℝ 3 (fun s ↦ f (-s)) 0 :=
    (by simpa using hf.1 : ContDiffAt ℝ 3 f (-id (0 : ℝ))).comp (0 : ℝ) contDiffAt_id.neg
  have hm : HasJet2 (fun s ↦ -1 * deriv f (-s)) (-v₁) v₂ (-v₃) := by
    simpa using hasJet2_smul (-1) (hasJet2_comp_neg hf.2.2)
  refine ⟨hc, by simpa using hf.2.1, hasJet2_congr ?_ hm⟩
  have ht : Tendsto (Neg.neg : ℝ → ℝ) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_neg : ContinuousAt Neg.neg (0 : ℝ)).tendsto
  filter_upwards [ht.eventually (cd_ev_diff hf.1)] with s hfs
  simpa [Function.comp_def] using (hfs.hasDerivAt.comp s (hasDerivAt_id' s).neg).deriv

private lemma hasJet1_sin_mul (w : ℝ) : HasJet1 (fun s ↦ Real.sin (w * s)) 0 w :=
  ⟨Real.contDiff_sin.contDiffAt.comp 0 (contDiffAt_const.mul contDiffAt_id), by simp, by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul w).sin).deriv⟩

private lemma hasJet1_cos_mul (w : ℝ) : HasJet1 (fun s ↦ Real.cos (w * s)) 1 0 :=
  ⟨Real.contDiff_cos.contDiffAt.comp 0 (contDiffAt_const.mul contDiffAt_id), by simp, by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul w).cos).deriv⟩

private lemma hasJet2_sin_mul (w : ℝ) : HasJet2 (fun s ↦ Real.sin (w * s)) 0 w 0 := by
  have hm : HasJet1 (fun s ↦ w * Real.cos (w * s)) w 0 := by
    simpa using hasJet1_smul w (hasJet1_cos_mul w)
  refine ⟨Real.contDiff_sin.contDiffAt.comp 0 (contDiffAt_const.mul contDiffAt_id), by simp,
    hasJet1_congr (Eventually.of_forall fun s ↦ ?_) hm⟩
  simpa [mul_comm] using (((hasDerivAt_id' s).const_mul w).sin).deriv

private lemma hasJet2_cos_mul (w : ℝ) : HasJet2 (fun s ↦ Real.cos (w * s)) 1 0 (-w ^ 2) := by
  have hm : HasJet1 (fun s ↦ -w * Real.sin (w * s)) 0 (-w ^ 2) := by
    simpa [sq] using hasJet1_smul (-w) (hasJet1_sin_mul w)
  refine ⟨Real.contDiff_cos.contDiffAt.comp 0 (contDiffAt_const.mul contDiffAt_id), by simp,
    hasJet1_congr (Eventually.of_forall fun s ↦ ?_) hm⟩
  simpa [mul_comm] using (((hasDerivAt_id' s).const_mul w).cos).deriv

private lemma hasJet3_sin_mul (w : ℝ) : HasJet3 (fun s ↦ Real.sin (w * s)) 0 w 0 (-w ^ 3) := by
  have hm : HasJet2 (fun s ↦ w * Real.cos (w * s)) w 0 (-w ^ 3) := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hasJet2_smul w (hasJet2_cos_mul w)
  refine ⟨Real.contDiff_sin.contDiffAt.comp 0 (contDiffAt_const.mul contDiffAt_id), by simp,
    hasJet2_congr (Eventually.of_forall fun s ↦ ?_) hm⟩
  simpa [mul_comm] using (((hasDerivAt_id' s).const_mul w).sin).deriv

private lemma hasJet3_cos_mul (w : ℝ) : HasJet3 (fun s ↦ Real.cos (w * s)) 1 0 (-w ^ 2) 0 := by
  have hm : HasJet2 (fun s ↦ -w * Real.sin (w * s)) 0 (-w ^ 2) 0 := by
    simpa [sq] using hasJet2_smul (-w) (hasJet2_sin_mul w)
  refine ⟨Real.contDiff_cos.contDiffAt.comp 0 (contDiffAt_const.mul contDiffAt_id), by simp,
    hasJet2_congr (Eventually.of_forall fun s ↦ ?_) hm⟩
  simpa [mul_comm] using (((hasDerivAt_id' s).const_mul w).cos).deriv

private lemma rpow_sq_half_neg {d : ℝ} (hd : 0 < d) (k : ℕ) :
    (d ^ 2) ^ (-(k : ℝ) / 2) = d⁻¹ ^ k := by
  rw [show (d ^ 2 : ℝ) = d ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hd.le,
    show (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by ring, Real.rpow_neg hd.le,
    Real.rpow_natCast, inv_pow]

private lemma rpow_deriv_ev {n : ℕ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ (n + 1) g 0) (hg0 : 0 < g 0)
    (p : ℝ) : deriv (fun s ↦ (g s) ^ p) =ᶠ[𝓝 0] fun s ↦ p * (deriv g s * (g s) ^ (p - 1)) := by
  filter_upwards [cd_ev_diff hg, hg.continuousAt.eventually (Ioi_mem_nhds hg0)] with s hgs hspos
  exact ((hgs.hasDerivAt.rpow_const (Or.inl hspos.ne')).deriv).trans (by ring)

private lemma hasJet1_rpow {g : ℝ → ℝ} {g₀ g₁ d : ℝ} (hg : HasJet1 g g₀ g₁) (hd : 0 < d)
    (hg₀ : g₀ = d ^ 2) (k : ℕ) :
    HasJet1 (fun s ↦ (g s) ^ (-(k : ℝ) / 2)) (d⁻¹ ^ k)
      (-(k : ℝ) / 2 * g₁ * d⁻¹ ^ (k + 2)) := by
  have hgpos : 0 < g 0 := hg.2.1.symm ▸ hg₀.symm ▸ sq_pos_of_pos hd
  refine ⟨hg.1.rpow_const_of_ne hgpos.ne', ?_, ?_⟩
  · dsimp only; rw [hg.2.1, hg₀, rpow_sq_half_neg hd k]
  · rw [((hg.1.differentiableAt one_ne_zero).hasDerivAt.rpow_const (Or.inl hgpos.ne')).deriv,
      hg.2.1, hg.2.2, hg₀, show -(k : ℝ) / 2 - 1 = -((k + 2 : ℕ) : ℝ) / 2 by push_cast; ring,
      rpow_sq_half_neg hd (k + 2)]; ring

private lemma hasJet2_rpow {g : ℝ → ℝ} {g₀ g₁ g₂ d : ℝ} (hg : HasJet2 g g₀ g₁ g₂) (hd : 0 < d)
    (hg₀ : g₀ = d ^ 2) (k : ℕ) :
    HasJet2 (fun s ↦ (g s) ^ (-(k : ℝ) / 2)) (d⁻¹ ^ k) (-(k : ℝ) / 2 * g₁ * d⁻¹ ^ (k + 2))
      (-(k : ℝ) / 2 * g₂ * d⁻¹ ^ (k + 2) +
        (k : ℝ) * ((k : ℝ) + 2) / 4 * g₁ ^ 2 * d⁻¹ ^ (k + 4)) := by
  have hgpos : 0 < g 0 := hg.2.1.symm ▸ hg₀.symm ▸ sq_pos_of_pos hd
  have hm := hasJet1_smul (-(k : ℝ) / 2)
    (hasJet1_mul hg.2.2 (hasJet1_rpow (hasJet1_of_hasJet2 hg) hd hg₀ (k + 2)))
  have hm' : HasJet1 (fun s ↦ -(k : ℝ) / 2 * (deriv g s * g s ^ (-(k : ℝ) / 2 - 1)))
      (-(k : ℝ) / 2 * g₁ * d⁻¹ ^ (k + 2))
      (-(k : ℝ) / 2 * g₂ * d⁻¹ ^ (k + 2) +
        (k : ℝ) * ((k : ℝ) + 2) / 4 * g₁ ^ 2 * d⁻¹ ^ (k + 4)) := by
    convert hm using 1
    · ext s; rw [show -(k : ℝ) / 2 - 1 = -((k + 2 : ℕ) : ℝ) / 2 by push_cast; ring]
    · ring
    · push_cast; ring
  refine ⟨hg.1.rpow_const_of_ne hgpos.ne', ?_, hasJet1_congr (rpow_deriv_ev (n := 1) hg.1 hgpos _)
    hm'⟩
  dsimp only; rw [hg.2.1, hg₀, rpow_sq_half_neg hd k]

private lemma hasJet3_inv_sqrt_cube {g : ℝ → ℝ} {g₀ g₁ g₂ g₃ d : ℝ} (hg : HasJet3 g g₀ g₁ g₂ g₃)
    (hd : 0 < d) (hg₀ : g₀ = d ^ 2) :
    HasJet3 (fun s ↦ 1 / (Real.sqrt (g s)) ^ 3) (d⁻¹ ^ 3) (-(3 / 2) * g₁ * d⁻¹ ^ 5)
      (-(3 / 2) * g₂ * d⁻¹ ^ 5 + (15 / 4) * g₁ ^ 2 * d⁻¹ ^ 7)
      (-(3 / 2) * g₃ * d⁻¹ ^ 5 + (45 / 4) * g₁ * g₂ * d⁻¹ ^ 7 - (105 / 8) * g₁ ^ 3 * d⁻¹ ^ 9) := by
  have hgpos : 0 < g 0 := hg.2.1.symm ▸ hg₀.symm ▸ sq_pos_of_pos hd
  have hm := hasJet2_smul (-(3 : ℝ) / 2)
    (hasJet2_mul hg.2.2 (hasJet2_rpow (hasJet2_of_hasJet3 hg) hd hg₀ 5))
  have hm' : HasJet2 (fun s ↦ -(3 : ℝ) / 2 * (deriv g s * g s ^ (-(3 : ℝ) / 2 - 1)))
      (-(3 / 2) * g₁ * d⁻¹ ^ 5) (-(3 / 2) * g₂ * d⁻¹ ^ 5 + (15 / 4) * g₁ ^ 2 * d⁻¹ ^ 7)
      (-(3 / 2) * g₃ * d⁻¹ ^ 5 + (45 / 4) * g₁ * g₂ * d⁻¹ ^ 7 - (105 / 8) * g₁ ^ 3 * d⁻¹ ^ 9) := by
    convert hm using 1
    · ext s; rw [show -(3 : ℝ) / 2 - 1 = -((5 : ℕ) : ℝ) / 2 by norm_num]
    · ring
    · norm_num; ring
    · norm_num; ring
  have h3 : HasJet3 (fun s ↦ (g s) ^ (-(3 : ℝ) / 2)) (d⁻¹ ^ 3) (-(3 / 2) * g₁ * d⁻¹ ^ 5)
      (-(3 / 2) * g₂ * d⁻¹ ^ 5 + (15 / 4) * g₁ ^ 2 * d⁻¹ ^ 7)
      (-(3 / 2) * g₃ * d⁻¹ ^ 5 + (45 / 4) * g₁ * g₂ * d⁻¹ ^ 7 - (105 / 8) * g₁ ^ 3 * d⁻¹ ^ 9) := by
    refine ⟨hg.1.rpow_const_of_ne hgpos.ne', ?_, hasJet2_congr (rpow_deriv_ev (n := 2) hg.1 hgpos _)
      hm'⟩
    dsimp only; rw [hg.2.1, hg₀]; simpa using rpow_sq_half_neg hd 3
  refine hasJet3_congr ?_ h3
  filter_upwards [hg.1.continuousAt.eventually (Ioi_mem_nhds hgpos)] with s hspos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hspos.le, one_div,
    ← Real.rpow_neg hspos.le]; norm_num

/-! ### 2. Radial Derivatives of Trapezoid Hessian Entries at `ℓ₁ = 3 / 4` -/

private lemma hasDerivAt_inv_sqrt_five {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hpos : 0 < Real.sqrt (f x)) :
    HasDerivAt (fun t ↦ 1 / (Real.sqrt (f t)) ^ 5) (-5 * f' / (2 * (Real.sqrt (f x)) ^ 7)) x := by
  have hfx : f x ≠ 0 := fun h0 ↦ by rw [h0, Real.sqrt_zero] at hpos; exact lt_irrefl 0 hpos
  refine ((((Real.hasDerivAt_sqrt hfx).comp x hf).pow 5).inv
    (pow_ne_zero 5 hpos.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [one_div]) |>.congr_deriv
        (by simp only [Pi.pow_apply, Function.comp_apply]; field_simp [hpos.ne']; ring)

/-- Exact radial derivatives of `trapH11`, `trapH22`, and `trapH12` for `0 < r`. -/
theorem hasDerivAt_trapH (r : ℝ) (hr : 0 < r) :
    let ds := trapezoidDistSame (3 / 4) r; let do_ := trapezoidDistOpp r
    HasDerivAt trapH11 (-(9 / 128) * r * (1 / ds ^ 5 - 1 / do_ ^ 5) -
        (27 / 64) * r * (1 / ds ^ 5 + 1 / do_ ^ 5) +
        (135 / 128) * r ^ 3 * (1 / ds ^ 7 + 1 / do_ ^ 7)) r ∧
      HasDerivAt trapH22 (-(9 / 128) * r * (1 / ds ^ 5 - 1 / do_ ^ 5) -
        (3 / 64) * r * (1 / ds ^ 5 + 1 / do_ ^ 5) +
        (15 / 128) * r ^ 3 * (1 / ds ^ 7 + 1 / do_ ^ 7)) r ∧
      HasDerivAt trapH12 ((9 / 128) * r * (1 / ds ^ 5 - 1 / do_ ^ 5) +
        (9 / 64) * r * (1 / ds ^ 5 - 1 / do_ ^ 5) -
        (45 / 128) * r ^ 3 * (1 / ds ^ 7 - 1 / do_ ^ 7)) r := by
  intro ds do_
  have hds_pos := trapezoidDistSame_pos_of_pos (ℓ₁ := 3 / 4) hr
  have hdo_pos := trapezoidDistOpp_pos r
  have hds_ne : r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4 ≠ 0 := by
    intro h; rw [trapezoidDistSame_def, h, Real.sqrt_zero] at hds_pos; exact lt_irrefl 0 hds_pos
  have hdo_ne : r ^ 2 + 1 / 4 ≠ 0 := by
    intro h; rw [trapezoidDistOpp_def, h, Real.sqrt_zero] at hdo_pos; exact lt_irrefl 0 hdo_pos
  have hrs : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4) (2 * r) r :=
    ((hasDerivAt_pow 2 r).add_const _).congr_deriv (by ring)
  have hro : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1 / 4) (2 * r) r :=
    ((hasDerivAt_pow 2 r).add_const _).congr_deriv (by ring)
  have hds_sqrt : 0 < Real.sqrt (r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4) := by
    rwa [← trapezoidDistSame_def]
  have hdo_sqrt : 0 < Real.sqrt (r ^ 2 + 1 / 4) := by
    rwa [← trapezoidDistOpp_def]
  have hs3 : HasDerivAt (fun t ↦ 1 / (trapezoidDistSame (3 / 4) t) ^ 3) (-3 * r / ds ^ 5) r := by
    have h0 : HasDerivAt (fun t ↦ 1 / (trapezoidDistSame (3 / 4) t) ^ 3)
        (-(3 * (Real.sqrt (r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4)) ^ 2 *
          (1 / (2 * Real.sqrt (r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4)) * (2 * r))) /
          ((Real.sqrt (r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4)) ^ 3) ^ 2) r :=
      ((((Real.hasDerivAt_sqrt hds_ne).comp r hrs).pow 3).inv
        (pow_ne_zero 3 hds_pos.ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            simp only [Pi.inv_apply, Pi.pow_apply, Function.comp_apply, trapezoidDistSame_def,
              one_div])
    refine h0.congr_deriv ?_
    rw [show ds = Real.sqrt (r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4) from
      trapezoidDistSame_def (3 / 4) r]
    field_simp [hds_sqrt.ne']
  have ho3 : HasDerivAt (fun t ↦ 1 / (trapezoidDistOpp t) ^ 3) (-3 * r / do_ ^ 5) r := by
    have h0 : HasDerivAt (fun t ↦ 1 / (trapezoidDistOpp t) ^ 3)
        (-(3 * (Real.sqrt (r ^ 2 + 1 / 4)) ^ 2 *
          (1 / (2 * Real.sqrt (r ^ 2 + 1 / 4)) * (2 * r))) /
          ((Real.sqrt (r ^ 2 + 1 / 4)) ^ 3) ^ 2) r :=
      ((((Real.hasDerivAt_sqrt hdo_ne).comp r hro).pow 3).inv
        (pow_ne_zero 3 hdo_pos.ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            simp only [Pi.inv_apply, Pi.pow_apply, Function.comp_apply, trapezoidDistOpp_def,
              one_div])
    refine h0.congr_deriv ?_
    rw [show do_ = Real.sqrt (r ^ 2 + 1 / 4) from trapezoidDistOpp_def r]
    field_simp [hdo_sqrt.ne']
  have hs5 : HasDerivAt (fun t ↦ 1 / (trapezoidDistSame (3 / 4) t) ^ 5) (-5 * r / ds ^ 7) r :=
    ((hasDerivAt_inv_sqrt_five hrs hds_sqrt).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [trapezoidDistSame_def])).congr_deriv (by
        rw [show ds = Real.sqrt (r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4) from
          trapezoidDistSame_def (3 / 4) r]; ring)
  have ho5 : HasDerivAt (fun t ↦ 1 / (trapezoidDistOpp t) ^ 5) (-5 * r / do_ ^ 7) r :=
    ((hasDerivAt_inv_sqrt_five hro hdo_sqrt).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [trapezoidDistOpp_def])).congr_deriv (by
        rw [show do_ = Real.sqrt (r ^ 2 + 1 / 4) from trapezoidDistOpp_def r]; ring)
  have hr2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r :=
    (hasDerivAt_pow 2 r).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [show trapH11 = _ from funext trapH11_def]
    refine (((hs3.fun_sub ho3).const_mul (3 / 128)).fun_sub
      ((hr2.const_mul (27 / 128)).fun_mul (hs5.fun_add ho5))).congr_deriv ?_
    dsimp [ds, do_]; ring
  · rw [show trapH22 = _ from funext trapH22_def]
    refine (((hs3.fun_sub ho3).const_mul (3 / 128)).fun_sub
      ((hr2.const_mul (3 / 128)).fun_mul (hs5.fun_add ho5))).congr_deriv ?_
    dsimp [ds, do_]; ring
  · rw [show trapH12 = _ from funext trapH12_def]
    refine (((hs3.fun_sub ho3).const_mul (-(3 / 128))).fun_add
      ((hr2.const_mul (9 / 128)).fun_mul (hs5.fun_sub ho5))).congr_deriv ?_
    dsimp [ds, do_]; ring

/-! ### 3. Third Directional Derivative `3 * l` at `(π / 2, π / 2)` for `ℓ₁ = 3 / 4` -/

/-- Exact symbolic evaluation of `deriv (deriv (deriv f)) 0 = 3 * l` for the reduced
equal-mass angular gradient along the null eigenvector `(P₁₁, P₁₂)` at `(π / 2, π / 2)`. -/
theorem trap_l_jet {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass) (hℓ₁ : S.ℓ₁ = 3 / 4)
    {rStar P₁₁ P₁₂ : ℝ} (hr : 0 < rStar) :
    let ds := trapezoidDistSame (3 / 4) rStar; let do_ := trapezoidDistOpp rStar
    let g1 := -((3 / 4 * P₁₁ - 1 / 4 * P₁₂) * rStar); let g2 := (3 / 32) * (P₁₁ - P₁₂) ^ 2
    let g3 := (3 / 4 * P₁₁ ^ 3 - 1 / 4 * P₁₂ ^ 3) * rStar
    let h1 := -((3 / 4 * P₁₁ + 1 / 4 * P₁₂) * rStar); let h2 := -(3 / 32) * (P₁₁ - P₁₂) ^ 2
    let h3 := (3 / 4 * P₁₁ ^ 3 + 1 / 4 * P₁₂ ^ 3) * rStar
    let q0 := 1 / ds ^ 3; let q1 := -(3 / 2) * g1 / ds ^ 5
    let q2 := -(3 / 2) * g2 / ds ^ 5 + (15 / 4) * g1 ^ 2 / ds ^ 7
    let q3 := -(3 / 2) * g3 / ds ^ 5 + (45 / 4) * g1 * g2 / ds ^ 7 - (105 / 8) * g1 ^ 3 / ds ^ 9
    let hq0 := 1 / do_ ^ 3; let hq1 := -(3 / 2) * h1 / do_ ^ 5
    let hq2 := -(3 / 2) * h2 / do_ ^ 5 + (15 / 4) * h1 ^ 2 / do_ ^ 7
    let hq3 := -(3 / 2) * h3 / do_ ^ 5 + (45 / 4) * h1 * h2 / do_ ^ 7 - (105 / 8) * h1 ^ 3 / do_ ^ 9
    let a1_3 := (-2 * rStar) * (q3 + hq3) + 3 * ((1 / 4) * (P₁₁ - P₁₂)) * (q2 - hq2) +
      3 * (2 * rStar * P₁₁ ^ 2) * (q1 + hq1) + (-(1 / 4) * (P₁₁ - P₁₂) ^ 3) * (q0 - hq0)
    let a2_3 := (-2 * rStar) * (hq3 - q3) + 3 * ((3 / 4) * (P₁₁ - P₁₂)) * (hq2 - q2) +
      3 * (2 * rStar * P₁₂ ^ 2) * (hq1 - q1) + (-(3 / 4) * (P₁₁ - P₁₂) ^ 3) * (hq0 - q0)
    deriv (deriv (deriv (fun s ↦ P₁₁ * (S.x₁₁ * S.x₁₂ * S.ℓ₁ * (S.x₂₁ * (S.x₂₂ * S.ℓ₂ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) -
          rStar * Real.sin (Real.pi / 2 + P₁₁ * s)) *
        (1 / (S.dist2DB 0 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 1 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3) +
        S.x₂₂ * (S.x₂₁ * S.ℓ₂ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) +
          rStar * Real.sin (Real.pi / 2 + P₁₁ * s)) *
        (1 / (S.dist2DB 1 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 0 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3))) +
      P₁₂ * (S.x₂₁ * S.x₂₂ * S.ℓ₂ * (S.x₁₁ * (S.x₁₂ * S.ℓ₁ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) -
          rStar * Real.sin (Real.pi / 2 + P₁₂ * s)) *
        (1 / (S.dist2DB 0 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 0 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3) +
        S.x₁₂ * (S.x₁₁ * S.ℓ₁ *
          Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) +
          rStar * Real.sin (Real.pi / 2 + P₁₂ * s)) *
        (1 / (S.dist2DB 1 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
         1 / (S.dist2DB 1 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3)))))) 0 =
      2 * ((3 / 64 * P₁₁) * a1_3 + (1 / 64 * P₁₂) * a2_3) := by
  intro ds do_ g1 g2 g3 h1 h2 h3 q0 q1 q2 q3 hq0 hq1 hq2 hq3 a1_3 a2_3
  have hℓ₂ : S.ℓ₂ = 1 / 4 := by linarith [S.hℓ_sum, hℓ₁]
  have hds_pos : 0 < ds := trapezoidDistSame_pos_of_pos (ℓ₁ := 3 / 4) hr
  have hdo_pos : 0 < do_ := trapezoidDistOpp_pos rStar
  let d00sq : ℝ → ℝ := fun s ↦ rStar ^ 2 - (3 / 4) * rStar * Real.sin (P₁₁ * s) +
    (1 / 4) * rStar * Real.sin (P₁₂ * s) - (3 / 32) * Real.cos ((P₁₁ - P₁₂) * s) + 5 / 32
  let d01sq : ℝ → ℝ := fun s ↦ rStar ^ 2 - (3 / 4) * rStar * Real.sin (P₁₁ * s) -
    (1 / 4) * rStar * Real.sin (P₁₂ * s) + (3 / 32) * Real.cos ((P₁₁ - P₁₂) * s) + 5 / 32
  have hd00_j : HasJet3 d00sq (ds ^ 2) g1 g2 g3 := by
    have hj := hasJet3_add (hasJet3_sub (hasJet3_add (hasJet3_sub (hasJet3_const (rStar ^ 2))
      (hasJet3_smul ((3 / 4) * rStar) (hasJet3_sin_mul P₁₁)))
      (hasJet3_smul ((1 / 4) * rStar) (hasJet3_sin_mul P₁₂)))
      (hasJet3_smul (3 / 32) (hasJet3_cos_mul (P₁₁ - P₁₂)))) (hasJet3_const (5 / 32))
    convert hj using 1
    · dsimp [ds]; rw [trapezoidDistSame_def, Real.sq_sqrt (by positivity :
        0 ≤ rStar ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4)]; ring
    · ring
    · ring
    · ring
  have hd01_j : HasJet3 d01sq (do_ ^ 2) h1 h2 h3 := by
    have hj := hasJet3_add (hasJet3_add (hasJet3_sub (hasJet3_sub (hasJet3_const (rStar ^ 2))
      (hasJet3_smul ((3 / 4) * rStar) (hasJet3_sin_mul P₁₁)))
      (hasJet3_smul ((1 / 4) * rStar) (hasJet3_sin_mul P₁₂)))
      (hasJet3_smul (3 / 32) (hasJet3_cos_mul (P₁₁ - P₁₂)))) (hasJet3_const (5 / 32))
    convert hj using 1
    · dsimp [do_]; rw [trapezoidDistOpp_def, Real.sq_sqrt (by positivity : 0 ≤ rStar ^ 2 + 1 / 4)]
      ring
    · ring
    · ring
    · ring
  have hi00_j : HasJet3 (fun s ↦ 1 / (Real.sqrt (d00sq s)) ^ 3) q0 q1 q2 q3 := by
    have hj := hasJet3_inv_sqrt_cube hd00_j hds_pos rfl
    convert hj using 1
    · simp [q0, inv_pow]
    · simp [q1, inv_pow, div_eq_mul_inv]
    · simp [q2, inv_pow, div_eq_mul_inv]
    · simp [q3, inv_pow, div_eq_mul_inv]
  have hi01_j : HasJet3 (fun s ↦ 1 / (Real.sqrt (d01sq s)) ^ 3) hq0 hq1 hq2 hq3 := by
    have hj := hasJet3_inv_sqrt_cube hd01_j hdo_pos rfl
    convert hj using 1
    · simp [hq0, inv_pow]
    · simp [hq1, inv_pow, div_eq_mul_inv]
    · simp [hq2, inv_pow, div_eq_mul_inv]
    · simp [hq3, inv_pow, div_eq_mul_inv]
  let c1f : ℝ → ℝ := fun s ↦ (1 / 4) * Real.sin ((P₁₁ - P₁₂) * s) - 2 * rStar * Real.cos (P₁₁ * s)
  let c2f : ℝ → ℝ := fun s ↦ (3 / 4) * Real.sin ((P₁₁ - P₁₂) * s) - 2 * rStar * Real.cos (P₁₂ * s)
  have hc1_j : HasJet3 c1f (-2 * rStar) ((1 / 4) * (P₁₁ - P₁₂)) (2 * rStar * P₁₁ ^ 2)
      (-(1 / 4) * (P₁₁ - P₁₂) ^ 3) := by
    have hj := hasJet3_sub (hasJet3_smul (1 / 4) (hasJet3_sin_mul (P₁₁ - P₁₂)))
      (hasJet3_smul (2 * rStar) (hasJet3_cos_mul P₁₁))
    convert hj using 1
    · ring
    · ring
    · ring
    · ring
  have hc2_j : HasJet3 c2f (-2 * rStar) ((3 / 4) * (P₁₁ - P₁₂)) (2 * rStar * P₁₂ ^ 2)
      (-(3 / 4) * (P₁₁ - P₁₂) ^ 3) := by
    have hj := hasJet3_sub (hasJet3_smul (3 / 4) (hasJet3_sin_mul (P₁₁ - P₁₂)))
      (hasJet3_smul (2 * rStar) (hasJet3_cos_mul P₁₂))
    convert hj using 1
    · ring
    · ring
    · ring
    · ring
  have hA1 := hasJet3_mul hc1_j (hasJet3_sub hi00_j (hasJet3_comp_neg hi01_j))
  have hA2 := hasJet3_mul hc2_j (hasJet3_sub hi01_j hi00_j)
  have hcomb := hasJet3_add
    (hasJet3_smul (3 / 64 * P₁₁) (hasJet3_sub hA1 (hasJet3_comp_neg hA1)))
    (hasJet3_smul (1 / 64 * P₁₂) (hasJet3_sub hA2 (hasJet3_comp_neg hA2)))
  simp only [neg_neg] at hcomb
  have hfn : (fun s ↦ P₁₁ * (S.x₁₁ * S.x₁₂ * S.ℓ₁ * (S.x₂₁ * (S.x₂₂ * S.ℓ₂ *
        Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) -
        rStar * Real.sin (Real.pi / 2 + P₁₁ * s)) *
      (1 / (S.dist2DB 0 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
       1 / (S.dist2DB 1 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3) +
      S.x₂₂ * (S.x₂₁ * S.ℓ₂ *
        Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) +
        rStar * Real.sin (Real.pi / 2 + P₁₁ * s)) *
      (1 / (S.dist2DB 1 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
       1 / (S.dist2DB 0 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3))) +
    P₁₂ * (S.x₂₁ * S.x₂₂ * S.ℓ₂ * (S.x₁₁ * (S.x₁₂ * S.ℓ₁ *
        Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) -
        rStar * Real.sin (Real.pi / 2 + P₁₂ * s)) *
      (1 / (S.dist2DB 0 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
       1 / (S.dist2DB 0 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3) +
      S.x₁₂ * (S.x₁₁ * S.ℓ₁ *
        Real.sin ((Real.pi / 2 + P₁₁ * s) - (Real.pi / 2 + P₁₂ * s)) +
        rStar * Real.sin (Real.pi / 2 + P₁₂ * s)) *
      (1 / (S.dist2DB 1 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3 -
       1 / (S.dist2DB 1 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s)) ^ 3)))) =
      fun s ↦ (3 / 64 * P₁₁) * ((c1f s * (1 / Real.sqrt (d00sq s) ^ 3 -
        1 / Real.sqrt (d01sq (-s)) ^ 3)) - (c1f (-s) * (1 / Real.sqrt (d00sq (-s)) ^ 3 -
        1 / Real.sqrt (d01sq s) ^ 3))) +
      (1 / 64 * P₁₂) * ((c2f s * (1 / Real.sqrt (d01sq s) ^ 3 -
        1 / Real.sqrt (d00sq s) ^ 3)) - (c2f (-s) * (1 / Real.sqrt (d01sq (-s)) ^ 3 -
        1 / Real.sqrt (d00sq (-s)) ^ 3))) := by
    ext s
    have hcos_p (t : ℝ) : Real.cos (Real.pi / 2 + t) = -Real.sin t := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsin_p (t : ℝ) : Real.sin (Real.pi / 2 + t) = Real.cos t := by
      rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hd00_eq : S.dist2DB 0 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s) =
        Real.sqrt (d00sq s) := by
      rw [TwoDumbbells.dist2DB_def]; congr 1
      simp only [TwoDumbbells.distSq2DB_00, hS.x₁₂_eq, hS.x₂₂_eq, hℓ₁, hℓ₂, hcos_p,
        show Real.pi / 2 + P₁₁ * s - (Real.pi / 2 + P₁₂ * s) = (P₁₁ - P₁₂) * s by ring]
      dsimp [d00sq]; ring
    have hd11_eq : S.dist2DB 1 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s) =
        Real.sqrt (d00sq (-s)) := by
      rw [TwoDumbbells.dist2DB_def]; congr 1
      simp only [TwoDumbbells.distSq2DB_11, hS.1, hS.2, hℓ₁, hℓ₂, hcos_p,
        show Real.pi / 2 + P₁₁ * s - (Real.pi / 2 + P₁₂ * s) = (P₁₁ - P₁₂) * s by ring]
      dsimp [d00sq]; simp only [mul_neg, Real.sin_neg, Real.cos_neg]; ring
    have hd01_eq : S.dist2DB 0 1 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s) =
        Real.sqrt (d01sq s) := by
      rw [TwoDumbbells.dist2DB_def]; congr 1
      simp only [TwoDumbbells.distSq2DB_01, hS.x₁₂_eq, hS.2, hℓ₁, hℓ₂, hcos_p,
        show Real.pi / 2 + P₁₁ * s - (Real.pi / 2 + P₁₂ * s) = (P₁₁ - P₁₂) * s by ring]
      dsimp [d01sq]; ring
    have hd10_eq : S.dist2DB 1 0 rStar (Real.pi / 2 + P₁₁ * s) (Real.pi / 2 + P₁₂ * s) =
        Real.sqrt (d01sq (-s)) := by
      rw [TwoDumbbells.dist2DB_def]; congr 1
      simp only [TwoDumbbells.distSq2DB_10, hS.1, hS.x₂₂_eq, hℓ₁, hℓ₂, hcos_p,
        show Real.pi / 2 + P₁₁ * s - (Real.pi / 2 + P₁₂ * s) = (P₁₁ - P₁₂) * s by ring]
      dsimp [d01sq]; simp only [mul_neg, Real.sin_neg, Real.cos_neg]; ring
    rw [hd00_eq, hd11_eq, hd01_eq, hd10_eq, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq, hℓ₁, hℓ₂]
    simp only [c1f, c2f,
      show Real.pi / 2 + P₁₁ * s - (Real.pi / 2 + P₁₂ * s) = (P₁₁ - P₁₂) * s by ring,
      hsin_p, mul_neg, Real.sin_neg, Real.cos_neg]
    ring
  rw [hfn]
  exact (hasJet3_deriv_three hcomb).trans (by dsimp [a1_3, a2_3]; ring)

end Papers.arxiv_2307_01935
