module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to Sobolev-type inequality with bounded potential in
   1D", arXiv:2311.00708, https://arxiv.org/abs/2311.00708. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineLocal
public import Papers.arxiv_2311_00708.Decomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# First Minimization Step and Characterization of `u_a`

Formalizes the first minimization problem `\eqref{Fa}`, Theorem `\label{th1}` (`\eqref{uaua}`,
`\eqref{p1}`–`\eqref{p3}`, `\eqref{ac}`), and the comparison principle for `u_a` of Vina Apriliani,
Masato Kimura, and Hiroshi Ohtsuka, *Two-step minimization approach to Sobolev-type inequality
with bounded potential in 1D* (`arXiv:2311.00708`).

## Main declarations

* **First-step minimizer (`\eqref{uaua}`)**:
  `Papers.arxiv_2311_00708.firstMinSol`,
  `Papers.arxiv_2311_00708.firstMinSol_mem_admissibleAt`,
  `Papers.arxiv_2311_00708.potentialEnergy_firstMinSol`,
  `Papers.arxiv_2311_00708.unique_firstMinSol`,
  `Papers.arxiv_2311_00708.potentialInner_firstMinSol_eq_zero`,
  `Papers.arxiv_2311_00708.firstMinSol_le_of_ae_le`.
* **Exponential profile, derivative bounds, punctured-line `W^{2,\infty}` regularity, and constant
  potential (`\eqref{p1}`–`\eqref{p3}`)**:
  `Papers.arxiv_2311_00708.exp_neg_sqrt_v₁_le_firstMinSol`,
  `Papers.arxiv_2311_00708.firstMinSol_le_exp_neg_sqrt_v₀`,
  `Papers.arxiv_2311_00708.firstMinSol_bounds`,
  `Papers.arxiv_2311_00708.hasDerivAt_firstMinSol_of_lt`,
  `Papers.arxiv_2311_00708.hasDerivAt_firstMinSol_of_gt`,
  `Papers.arxiv_2311_00708.deriv_firstMinSol_eq_integral_Iic`,
  `Papers.arxiv_2311_00708.deriv_firstMinSol_eq_neg_integral_Ici`,
  `Papers.arxiv_2311_00708.firstMinSol_deriv_bounds`,
  `Papers.arxiv_2311_00708.exists_wkp_top_two_punctured_firstMinSol`,
  `Papers.arxiv_2311_00708.memWkpLocReal_top_two_punctured_firstMinSol`,
  `Papers.arxiv_2311_00708.ae_deriv_deriv_firstMinSol_eq`,
  `Papers.arxiv_2311_00708.firstMinSol_const_eq_realLineExp`.

## Source correspondence

* `arXiv:2311.00708`, Section 3, L281–418 and L473–490:
  `\eqref{Fa}`, Theorem `\label{th1}` (`\eqref{uaua}`, `\eqref{p1}`–`\eqref{p3}`, `\eqref{ac}`),
  and Proposition (comparison principle of `u_a`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti TauCeti.W1p
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2311_00708

local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Lax–Milgram construction of `firstMinSol` and affine minimization on `L_a` -/

section LaxMilgram

private def zeroAtSubmodule (a : ℝ) : Submodule ℝ (W1p volume (⊤ : Opens ℝ) 2) :=
  LinearMap.ker (realLineEvalCLM a).toLinearMap

private instance isClosed_zeroAtSubmodule (a : ℝ) :
    IsClosed (zeroAtSubmodule a : Set (W1p volume (⊤ : Opens ℝ) 2)) :=
  (realLineEvalCLM a).isClosed_ker

private instance completeSpace_zeroAtSubmodule (a : ℝ) : CompleteSpace (zeroAtSubmodule a) :=
  (isClosed_zeroAtSubmodule a).completeSpace_coe

private lemma mem_zeroAtSubmodule_iff {a : ℝ} {v : W1p volume (⊤ : Opens ℝ) 2} :
    v ∈ zeroAtSubmodule a ↔ realLineEval v a = 0 := Iff.rfl

private def restrictedPotentialBilin (V : ℝ → ℝ) {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (a : ℝ) : zeroAtSubmodule a →L[ℝ] zeroAtSubmodule a →L[ℝ] ℝ :=
  ((potentialBilin V hV).comp (zeroAtSubmodule a).subtypeL).flip.comp
    (zeroAtSubmodule a).subtypeL |>.flip

private lemma restrictedPotentialBilin_apply (V : ℝ → ℝ) {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) (u v : zeroAtSubmodule a) :
    restrictedPotentialBilin V hV a u v = potentialInner V u.1 v.1 := by
  simp only [restrictedPotentialBilin, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [potentialBilin_apply]

private lemma isCoercive_restrictedPotentialBilin (V : ℝ → ℝ) {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    IsCoercive (restrictedPotentialBilin V hV a) :=
  ⟨min 1 v₀, lt_min zero_lt_one hV.v₀_pos, fun u ↦ by
    rw [restrictedPotentialBilin_apply, ← potentialEnergy_def, mul_assoc, ← sq]
    exact min_one_mul_norm_sq_le_potentialEnergy hV u.1⟩

private lemma exists_unique_ortho_at (V : ℝ → ℝ) {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (a : ℝ) :
    ∃! u : W1p volume (⊤ : Opens ℝ) 2,
      realLineEval u a = 1 ∧
        ∀ v : W1p volume (⊤ : Opens ℝ) 2, realLineEval v a = 0 → potentialInner V u v = 0 := by
  let e₀ : W1p volume (⊤ : Opens ℝ) 2 := realLineExp a 1 zero_lt_one
  have he₀_at : realLineEval e₀ a = 1 := by simp [e₀, realLineEval_realLineExp]
  let B := restrictedPotentialBilin V hV a
  have hB : IsCoercive B := isCoercive_restrictedPotentialBilin V hV a
  let rhs : StrongDual ℝ (zeroAtSubmodule a) :=
    (potentialBilin V hV e₀).comp (zeroAtSubmodule a).subtypeL
  let w₀ : zeroAtSubmodule a :=
    hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ (zeroAtSubmodule a)).symm rhs)
  let u : W1p volume (⊤ : Opens ℝ) 2 := e₀ - w₀.1
  have hu_at : realLineEval u a = 1 := by
    rw [realLineEval_sub, he₀_at, mem_zeroAtSubmodule_iff.mp w₀.2, sub_zero]
  have hu_ortho : ∀ v : W1p volume (⊤ : Opens ℝ) 2, realLineEval v a = 0 →
      potentialInner V u v = 0 := by
    intro v hv
    let v' : zeroAtSubmodule a := ⟨v, hv⟩
    have hbw : B w₀ v' = rhs v' := by
      rw [← hB.continuousLinearEquivOfBilin_apply]
      simp only [w₀, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
    change potentialInner V (e₀ - w₀.1) v = 0
    rw [sub_eq_add_neg, potentialInner_add_left hV, potentialInner_neg_left]
    have hbw' : potentialInner V w₀.1 v = potentialInner V e₀ v := by
      dsimp only [B, rhs] at hbw
      rw [restrictedPotentialBilin_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, potentialBilin_apply] at hbw
      exact hbw
    linarith
  refine ⟨u, ⟨hu_at, hu_ortho⟩, fun u' ⟨hu'_at, hu'_ortho⟩ ↦ ?_⟩
  have hdiff_at : realLineEval (u' - u) a = 0 := by
    rw [realLineEval_sub, hu'_at, hu_at, sub_self]
  have hdiff_energy : potentialEnergy V (u' - u) = 0 := by
    have h1 := hu'_ortho (u' - u) hdiff_at
    have h2 := hu_ortho (u' - u) hdiff_at
    rw [potentialEnergy_def]
    calc potentialInner V (u' - u) (u' - u)
        = potentialInner V (u' + -u) (u' - u) := by rw [sub_eq_add_neg]
      _ = potentialInner V u' (u' - u) - potentialInner V u (u' - u) := by
            rw [potentialInner_add_left hV, potentialInner_neg_left, ← sub_eq_add_neg]
      _ = 0 := by rw [h1, h2, sub_zero]
  exact sub_eq_zero.mp ((potentialEnergy_eq_zero_iff hV _).mp hdiff_energy)

/-- **First-step minimizer `u_a` (`\eqref{uaua}`)**: for a bounded positive potential `V`, the
unique element of `H¹(ℝ)` satisfying `u_a(a) = 1` and `(u_a, v)_V = 0` for all `v ∈ H¹(ℝ)` with
`v(a) = 0`; defaults to `0` if `V` does not satisfy `IsBoundedPotential` for any bounds. -/
def firstMinSol (V : ℝ → ℝ) (a : ℝ) : W1p volume (⊤ : Opens ℝ) 2 := by
  classical
  exact if h : ∃ v₀ v₁ : ℝ, IsBoundedPotential V v₀ v₁ then
    Classical.choose (exists_unique_ortho_at V h.choose_spec.choose_spec a).exists
  else 0

private lemma firstMinSol_spec {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    realLineEval (firstMinSol V a) a = 1 ∧
      ∀ v : W1p volume (⊤ : Opens ℝ) 2,
        realLineEval v a = 0 → potentialInner V (firstMinSol V a) v = 0 := by
  have hex : ∃ v₀ v₁ : ℝ, IsBoundedPotential V v₀ v₁ := ⟨v₀, v₁, hV⟩
  have hdef : firstMinSol V a =
      Classical.choose (exists_unique_ortho_at V hex.choose_spec.choose_spec a).exists := by
    classical
    unfold firstMinSol
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec (exists_unique_ortho_at V hex.choose_spec.choose_spec a).exists

/-- Point evaluation `u_a(a) = 1` at the peak `a`. -/
theorem realLineEval_firstMinSol_self {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    realLineEval (firstMinSol V a) a = 1 :=
  (firstMinSol_spec hV a).1

/-- Orthogonality condition `\eqref{ac}`: `(u_a, v)_V = 0` for every `v ∈ H¹(ℝ)` with `v(a) = 0`. -/
theorem potentialInner_firstMinSol_eq_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) {v : W1p volume (⊤ : Opens ℝ) 2}
    (hv : realLineEval v a = 0) :
    potentialInner V (firstMinSol V a) v = 0 :=
  (firstMinSol_spec hV a).2 v hv

/-- Uniqueness from the orthogonality characterization `\eqref{ac}` on `L_a`. -/
theorem eq_firstMinSol_of_ortho {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    {a : ℝ} {u : W1p volume (⊤ : Opens ℝ) 2} (hu_at : realLineEval u a = 1)
    (hu_ortho : ∀ v : W1p volume (⊤ : Opens ℝ) 2, realLineEval v a = 0 → potentialInner V u v = 0) :
    u = firstMinSol V a :=
  (exists_unique_ortho_at V hV a).unique ⟨hu_at, hu_ortho⟩ (firstMinSol_spec hV a)

/-- Pythagorean identity on the affine hyperplane `L_a := {w ∈ H¹(ℝ) | w(a) = 1}`:
`‖w‖_V^2 = ‖u_a‖_V^2 + ‖w - u_a‖_V^2`. -/
theorem potentialEnergy_eq_add_sub_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a : ℝ} {w : W1p volume (⊤ : Opens ℝ) 2}
    (hw : realLineEval w a = 1) :
    potentialEnergy V w =
      potentialEnergy V (firstMinSol V a) + potentialEnergy V (w - firstMinSol V a) := by
  let u := firstMinSol V a
  let d := w - u
  have hd_at : realLineEval d a = 0 := by
    rw [realLineEval_sub, hw, realLineEval_firstMinSol_self hV a, sub_self]
  have hw_eq : w = u + d := by simp [d]
  calc potentialEnergy V w = potentialInner V (u + d) (u + d) := by rw [hw_eq, potentialEnergy_def]
    _ = potentialInner V u u + potentialInner V u d +
          (potentialInner V d u + potentialInner V d d) := by
          rw [potentialInner_add_left hV, potentialInner_add_right hV, potentialInner_add_right hV]
    _ = potentialEnergy V u + potentialEnergy V d := by
          rw [potentialInner_firstMinSol_eq_zero hV a hd_at, potentialInner_comm V d u,
            potentialInner_firstMinSol_eq_zero hV a hd_at, ← potentialEnergy_def,
            ← potentialEnergy_def]
          ring

/-- Strict affine minimization on `L_a`: `‖u_a‖_V^2 ≤ ‖w‖_V^2` for every `w` with `w(a) = 1`. -/
theorem potentialEnergy_firstMinSol_le_of_eval_eq_one {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a : ℝ} {w : W1p volume (⊤ : Opens ℝ) 2}
    (hw : realLineEval w a = 1) :
    potentialEnergy V (firstMinSol V a) ≤ potentialEnergy V w := by
  rw [potentialEnergy_eq_add_sub_firstMinSol hV hw]
  linarith [potentialEnergy_nonneg hV (w - firstMinSol V a)]

private lemma eq_firstMinSol_of_eval_eq_one_of_potentialEnergy_le {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a : ℝ} {w : W1p volume (⊤ : Opens ℝ) 2}
    (hw : realLineEval w a = 1)
    (hle : potentialEnergy V w ≤ potentialEnergy V (firstMinSol V a)) :
    w = firstMinSol V a := by
  have hpyth := potentialEnergy_eq_add_sub_firstMinSol hV hw
  have h0 : potentialEnergy V (w - firstMinSol V a) = 0 :=
    le_antisymm (by linarith) (potentialEnergy_nonneg hV _)
  exact sub_eq_zero.mp ((potentialEnergy_eq_zero_iff hV _).mp h0)

end LaxMilgram

/-! ### Constant-potential identity, Stampacchia comparison, and `\eqref{uaua}`, `\eqref{p2}` -/

section ExponentialBounds

/-- Orthogonality identity `(realLineExp a √c, v)_c = 0` for every `v ∈ H¹(ℝ)` with `v(a) = 0`
and constant potential `c > 0`, proved via half-line integration by parts on `(-∞, a]` and
`[a, ∞)`. -/
theorem potentialInner_const_realLineExp_eq_zero {c : ℝ} (hc : 0 < c) (a : ℝ)
    {v : W1p volume (⊤ : Opens ℝ) 2} (hv : realLineEval v a = 0) :
    potentialInner (fun _ ↦ c) (realLineExp a (Real.sqrt c) (Real.sqrt_pos.mpr hc)) v = 0 := by
  let s := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc.le
  let e := realLineExp a s hs
  have hV : IsBoundedPotential (fun _ ↦ c) c c := IsBoundedPotential.const hc
  have hint := integrable_potentialInner hV e v
  rw [potentialInner_def, ← setIntegral_univ, ← Iic_union_Ioi (a := a),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn]
  have hibpL := integral_Iic_realLineEval_mul_h1DerivL e v a
  have hibpR := integral_Ici_realLineEval_mul_h1DerivL e v a
  rw [hv, mul_zero, zero_sub] at hibpL hibpR
  have hIio_eq_Iic : ∀ f : ℝ → ℝ, ∫ x in Iic a, f x = ∫ x in Iio a, f x :=
    fun _ ↦ integral_Iic_eq_integral_Iio
  have hIci_eq_Ioi : ∀ f : ℝ → ℝ, ∫ x in Ici a, f x = ∫ x in Ioi a, f x :=
    fun _ ↦ integral_Ici_eq_integral_Ioi
  have hderiv_ae := h1DerivL_realLineExp_ae a s hs
  have hL_deriv : ∫ x in Iic a, (h1DerivL e : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x =
      s * ∫ x in Iic a, realLineEval e x * (h1DerivL v : ℝ → ℝ) x := by
    rw [hIio_eq_Iic, hIio_eq_Iic, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hderiv_ae, ae_restrict_mem measurableSet_Iio] with x hx hmem
    simp only [e, hx, mem_Iio.mp hmem, ↓reduceIte, realLineEval_realLineExp]
    ring
  have hL_deriv2 : ∫ x in Iic a, (h1DerivL e : ℝ → ℝ) x * realLineEval v x =
      s * ∫ x in Iic a, realLineEval e x * realLineEval v x := by
    rw [hIio_eq_Iic, hIio_eq_Iic, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hderiv_ae, ae_restrict_mem measurableSet_Iio] with x hx hmem
    simp only [e, hx, mem_Iio.mp hmem, ↓reduceIte, realLineEval_realLineExp]
    ring
  have hL_val : ∫ x in Iic a, c * (h1ValueL e : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x =
      c * ∫ x in Iic a, realLineEval e x * realLineEval v x := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval e),
      ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval v)] with x he hvx
    rw [he, hvx]; ring
  have hL_zero : ∫ x in Iic a, ((h1DerivL e : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
      c * (h1ValueL e : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) = 0 := by
    rw [integral_add (integrable_h1DerivL_mul e v).integrableOn
      (integrable_potential_mul_h1ValueL hV e v).integrableOn, hL_deriv, hibpL, hL_deriv2, hL_val]
    calc s * -(s * ∫ x in Iic a, realLineEval e x * realLineEval v x) +
          c * ∫ x in Iic a, realLineEval e x * realLineEval v x
        = (c - s ^ 2) * ∫ x in Iic a, realLineEval e x * realLineEval v x := by ring
      _ = 0 := by rw [hs2, sub_self, zero_mul]
  have hR_deriv : ∫ x in Ioi a, (h1DerivL e : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x =
      -s * ∫ x in Ici a, realLineEval e x * (h1DerivL v : ℝ → ℝ) x := by
    rw [hIci_eq_Ioi, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hderiv_ae, ae_restrict_mem measurableSet_Ioi] with x hx hmem
    simp only [e, hx, not_lt_of_gt (mem_Ioi.mp hmem), ↓reduceIte, realLineEval_realLineExp]
    ring
  have hR_deriv2 : ∫ x in Ici a, (h1DerivL e : ℝ → ℝ) x * realLineEval v x =
      -s * ∫ x in Ioi a, realLineEval e x * realLineEval v x := by
    rw [hIci_eq_Ioi, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hderiv_ae, ae_restrict_mem measurableSet_Ioi] with x hx hmem
    simp only [e, hx, not_lt_of_gt (mem_Ioi.mp hmem), ↓reduceIte, realLineEval_realLineExp]
    ring
  have hR_val : ∫ x in Ioi a, c * (h1ValueL e : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x =
      c * ∫ x in Ioi a, realLineEval e x * realLineEval v x := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval e),
      ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval v)] with x he hvx
    rw [he, hvx]; ring
  have hR_zero : ∫ x in Ioi a, ((h1DerivL e : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
      c * (h1ValueL e : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) = 0 := by
    rw [integral_add (integrable_h1DerivL_mul e v).integrableOn
      (integrable_potential_mul_h1ValueL hV e v).integrableOn, hR_deriv, hibpR, hR_deriv2, hR_val]
    calc -s * -(-s * ∫ x in Ioi a, realLineEval e x * realLineEval v x) +
          c * ∫ x in Ioi a, realLineEval e x * realLineEval v x
        = (c - s ^ 2) * ∫ x in Ioi a, realLineEval e x * realLineEval v x := by ring
      _ = 0 := by rw [hs2, sub_self, zero_mul]
  rw [hL_zero, hR_zero, add_zero]

/-- **Constant-potential explicit formula**: when `V ≡ c` (`c > 0`),
`firstMinSol (fun _ ↦ c) a = realLineExp a √c`. -/
theorem firstMinSol_const_eq_realLineExp {c : ℝ} (hc : 0 < c) (a : ℝ) :
    firstMinSol (fun _ ↦ c) a = realLineExp a (Real.sqrt c) (Real.sqrt_pos.mpr hc) :=
  (eq_firstMinSol_of_ortho (IsBoundedPotential.const hc)
    (by simp [realLineEval_realLineExp])
    fun _ hv ↦ potentialInner_const_realLineExp_eq_zero hc a hv).symm

/-- Pointwise evaluation of `firstMinSol` for a positive constant potential `V ≡ c`:
`u_a(x) = exp(-√c * |x - a|)`. -/
theorem realLineEval_firstMinSol_const {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    realLineEval (firstMinSol (fun _ ↦ c) a) x = Real.exp (-Real.sqrt c * |x - a|) := by
  rw [firstMinSol_const_eq_realLineExp hc a, realLineEval_realLineExp]

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma h1DerivL_sup_ae (u₁ u₂ : W1p volume (⊤ : Opens ℝ) 2) :
    (h1DerivL (W1p.sup ENNReal.ofNat_ne_top u₁ u₂) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ {y : ℝ | realLineEval u₂ y < realLineEval u₁ y}.indicator (h1DerivL u₁ : ℝ → ℝ) x +
        {y : ℝ | realLineEval u₁ y ≤ realLineEval u₂ y}.indicator (h1DerivL u₂ : ℝ → ℝ) x := by
  have hg := (W1p.gradient_sup_ae ENNReal.ofNat_ne_top u₁ u₂).filter_mono
    (ae_mono restrict_top_volume_eq.ge)
  filter_upwards [hg, value_ae_eq_realLineEval u₁, value_ae_eq_realLineEval u₂] with x hx hv₁ hv₂
  rw [coeFn_h1DerivL, hx]
  by_cases hlt : realLineEval u₂ x < realLineEval u₁ x
  · rw [indicator_of_mem (by rw [Set.mem_ofPred_eq, hv₁, hv₂]; exact hlt),
      indicator_of_notMem (by rw [Set.mem_ofPred_eq, hv₁, hv₂]; exact not_le.mpr hlt),
      indicator_of_mem (by rw [Set.mem_ofPred_eq]; exact hlt),
      indicator_of_notMem (by rw [Set.mem_ofPred_eq]; exact not_le.mpr hlt),
      coeFn_h1DerivL]
  · have hle : realLineEval u₁ x ≤ realLineEval u₂ x := not_lt.mp hlt
    rw [indicator_of_notMem (by rw [Set.mem_ofPred_eq, hv₁, hv₂]; exact hlt),
      indicator_of_mem (by rw [Set.mem_ofPred_eq, hv₁, hv₂]; exact hle),
      indicator_of_notMem (by rw [Set.mem_ofPred_eq]; exact hlt),
      indicator_of_mem (by rw [Set.mem_ofPred_eq]; exact hle),
      coeFn_h1DerivL]

private lemma nonneg_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (a x : ℝ) : 0 ≤ realLineEval (firstMinSol V a) x := by
  let u := firstMinSol V a
  let w := W1p.abs ENNReal.ofNat_ne_top u
  have hw_at : realLineEval w a = 1 := by
    rw [realLineEval_abs, realLineEval_firstMinSol_self hV a, _root_.abs_one]
  have hw_energy : potentialEnergy V w = potentialEnergy V u := by
    rw [potentialEnergy_eq_add hV w, potentialEnergy_eq_add hV u]
    have hgrad_norm : ‖h1DerivL w‖ ^ 2 = ‖h1DerivL u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL w),
        ← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
      refine integral_congr_ae ?_
      have hg := (W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top u).filter_mono
        (ae_mono restrict_top_volume_eq.ge)
      filter_upwards [hg] with t ht
      rw [coeFn_h1DerivL, coeFn_h1DerivL]
      exact congrArg (· ^ 2) ht
    have hval_int : ∫ t : ℝ, V t * (h1ValueL w : ℝ → ℝ) t ^ 2 =
        ∫ t : ℝ, V t * (h1ValueL u : ℝ → ℝ) t ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h1ValueL_ae_eq_realLineEval w, h1ValueL_ae_eq_realLineEval u] with t hwt hut
      rw [hwt, hut, realLineEval_abs, sq_abs]
    rw [hgrad_norm, hval_int]
  have heq : w = u :=
    eq_firstMinSol_of_eval_eq_one_of_potentialEnergy_le hV hw_at hw_energy.le
  have hx := congrArg (fun z ↦ realLineEval z x) heq
  rw [realLineEval_abs] at hx
  exact hx ▸ abs_nonneg _

/-- **Comparison principle for `firstMinSol`**: for bounded positive potentials `V, Ṽ` with
`0 < v₀ ≤ V(x) ≤ Ṽ(x)` a.e. on `ℝ`, `ũ_a(x) ≤ u_a(x)` holds for all `a, x ∈ ℝ`. -/
theorem firstMinSol_le_of_ae_le {V V' : ℝ → ℝ} {v₀ v₁ w₀ w₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV' : IsBoundedPotential V' w₀ w₁)
    (hle : ∀ᵐ x ∂(volume : Measure ℝ), V x ≤ V' x) (a x : ℝ) :
    realLineEval (firstMinSol V' a) x ≤ realLineEval (firstMinSol V a) x := by
  let u := firstMinSol V a
  let u' := firstMinSol V' a
  let w := W1p.sup ENNReal.ofNat_ne_top u u'
  let v := u - w
  have hw_at : realLineEval w a = 1 := by
    rw [realLineEval_sup, realLineEval_firstMinSol_self hV a,
      realLineEval_firstMinSol_self hV' a, max_self]
  have hv_at : realLineEval v a = 0 := by
    rw [realLineEval_sub, realLineEval_firstMinSol_self hV a, hw_at, sub_self]
  have hu_ortho : potentialInner V u v = 0 := potentialInner_firstMinSol_eq_zero hV a hv_at
  have hu'_ortho : potentialInner V' u' v = 0 := potentialInner_firstMinSol_eq_zero hV' a hv_at
  have hdiff_energy : potentialEnergy V u - potentialEnergy V w = potentialInner V w v := by
    have h1 : potentialEnergy V u = potentialInner V u w + potentialInner V u v := by
      have heq : u = w + v := by simp [v]
      calc potentialEnergy V u = potentialInner V u (w + v) := by
            rw [potentialEnergy_def]; congr 1
        _ = potentialInner V u w + potentialInner V u v := potentialInner_add_right hV u w v
    have h2 : potentialInner V w u = potentialEnergy V w + potentialInner V w v := by
      have heq : u = w + v := by simp [v]
      calc potentialInner V w u = potentialInner V w (w + v) := by congr 1
        _ = potentialEnergy V w + potentialInner V w v := by
            rw [potentialInner_add_right hV, ← potentialEnergy_def]
    rw [h1, hu_ortho, potentialInner_comm V u w, h2]
    ring
  have hwv_eq : potentialInner V w v =
      ∫ t : ℝ, (V t - V' t) * realLineEval u' t * realLineEval v t := by
    have hrem : potentialInner V w v = potentialInner V w v - potentialInner V' u' v := by
      rw [hu'_ortho, sub_zero]
    rw [hrem, potentialInner_def, potentialInner_def,
      ← integral_sub (integrable_potentialInner hV w v) (integrable_potentialInner hV' u' v)]
    refine integral_congr_ae ?_
    have hv_deriv : (h1DerivL v : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ (h1DerivL u : ℝ → ℝ) t - (h1DerivL w : ℝ → ℝ) t := by
      dsimp only [v]; rw [map_sub]; exact Lp.coeFn_sub (h1DerivL u) (h1DerivL w)
    filter_upwards [h1DerivL_sup_ae u u', hv_deriv, h1ValueL_ae_eq_realLineEval u,
      h1ValueL_ae_eq_realLineEval u', h1ValueL_ae_eq_realLineEval w,
      h1ValueL_ae_eq_realLineEval v] with t hwsup hvd huv hu'v hwv hvv
    have hw_eval : realLineEval w t = max (realLineEval u t) (realLineEval u' t) :=
      realLineEval_sup u u' t
    have hv_eval : realLineEval v t = realLineEval u t - realLineEval w t :=
      realLineEval_sub u w t
    by_cases hlt : realLineEval u' t < realLineEval u t
    · have hw_on : realLineEval w t = realLineEval u t := by rw [hw_eval, max_eq_left hlt.le]
      have hv_on : realLineEval v t = 0 := by rw [hv_eval, hw_on, sub_self]
      have hwd_on : (h1DerivL w : ℝ → ℝ) t = (h1DerivL u : ℝ → ℝ) t := by
        rw [hwsup, indicator_of_mem hlt, indicator_of_notMem (not_le.mpr hlt), add_zero]
      have hvd_on : (h1DerivL v : ℝ → ℝ) t = 0 := by rw [hvd, hwd_on, sub_self]
      rw [hwv, hvv, hu'v, hvd_on, hv_on]
      ring
    · have hge : realLineEval u t ≤ realLineEval u' t := not_lt.mp hlt
      have hw_on : realLineEval w t = realLineEval u' t := by rw [hw_eval, max_eq_right hge]
      have hwd_on : (h1DerivL w : ℝ → ℝ) t = (h1DerivL u' : ℝ → ℝ) t := by
        rw [hwsup, indicator_of_notMem hlt, indicator_of_mem hge, zero_add]
      rw [hwv, hvv, hu'v, hwd_on, hw_on]
      ring
  have hnonneg : 0 ≤ potentialEnergy V u - potentialEnergy V w := by
    rw [hdiff_energy, hwv_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hle] with t ht
    have hv_le : realLineEval v t ≤ 0 := by
      rw [realLineEval_sub, sub_nonpos]
      change realLineEval u t ≤ realLineEval (W1p.sup ENNReal.ofNat_ne_top u u') t
      rw [realLineEval_sup]
      exact le_max_left _ _
    have hu'_nn : 0 ≤ realLineEval u' t := nonneg_firstMinSol hV' a t
    have hV_le : V t - V' t ≤ 0 := sub_nonpos.mpr ht
    have hprod1 : (V t - V' t) * realLineEval u' t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hV_le hu'_nn
    exact mul_nonneg_of_nonpos_of_nonpos hprod1 hv_le
  have hw_eq_u : w = u :=
    eq_firstMinSol_of_eval_eq_one_of_potentialEnergy_le hV hw_at (by linarith)
  have hx := congrArg (fun z ↦ realLineEval z x) hw_eq_u
  rw [realLineEval_sup] at hx
  exact (le_max_right (realLineEval u x) (realLineEval u' x)).trans_eq hx

/-- Lower exponential profile bound `\eqref{p2}`: `exp(-√v₁ |x - a|) ≤ u_a(x)` on `ℝ`. -/
theorem exp_neg_sqrt_v₁_le_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a x : ℝ) :
    Real.exp (-Real.sqrt v₁ * |x - a|) ≤ realLineEval (firstMinSol V a) x := by
  rw [← realLineEval_firstMinSol_const hV.v₁_pos a x]
  exact firstMinSol_le_of_ae_le hV (IsBoundedPotential.const hV.v₁_pos) hV.ae_le_v₁ a x

/-- Upper exponential profile bound `\eqref{p2}`: `u_a(x) ≤ exp(-√v₀ |x - a|)` on `ℝ`. -/
theorem firstMinSol_le_exp_neg_sqrt_v₀ {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a x : ℝ) :
    realLineEval (firstMinSol V a) x ≤ Real.exp (-Real.sqrt v₀ * |x - a|) := by
  rw [← realLineEval_firstMinSol_const hV.v₀_pos a x]
  exact firstMinSol_le_of_ae_le (IsBoundedPotential.const hV.v₀_pos) hV hV.ae_v₀_le a x

/-- Two-sided exponential profile bounds `\eqref{p2}` for `firstMinSol V a`. -/
theorem firstMinSol_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a x : ℝ) :
    Real.exp (-Real.sqrt v₁ * |x - a|) ≤ realLineEval (firstMinSol V a) x ∧
      realLineEval (firstMinSol V a) x ≤ Real.exp (-Real.sqrt v₀ * |x - a|) :=
  ⟨exp_neg_sqrt_v₁_le_firstMinSol hV a x, firstMinSol_le_exp_neg_sqrt_v₀ hV a x⟩

/-- Strict positivity `0 < u_a(x)` everywhere on `ℝ`. -/
theorem firstMinSol_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a x : ℝ) :
    0 < realLineEval (firstMinSol V a) x :=
  (Real.exp_pos _).trans_le (exp_neg_sqrt_v₁_le_firstMinSol hV a x)

/-- Uniform supremum norm `‖u_a‖_∞ = 1`. -/
theorem realLineSupNorm_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    realLineSupNorm (firstMinSol V a) = 1 := by
  refine le_antisymm ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_) ?_
  · rw [abs_of_pos (firstMinSol_pos hV a x)]
    refine (firstMinSol_le_exp_neg_sqrt_v₀ hV a x).trans ?_
    rw [Real.exp_le_one_iff]
    nlinarith [Real.sqrt_pos.mpr hV.v₀_pos, abs_nonneg (x - a)]
  · simpa [realLineEval_firstMinSol_self hV a] using
      abs_realLineEval_le_realLineSupNorm (firstMinSol V a) a

/-- **Admissibility of `firstMinSol` (`u_a ∈ K_a`)**: `u_a(a) = 1` and `‖u_a‖_∞ = 1`. -/
theorem firstMinSol_mem_admissibleAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    firstMinSol V a ∈ admissibleAt a :=
  (mem_admissibleAt_iff a _).mpr
    ⟨realLineEval_firstMinSol_self hV a, realLineSupNorm_firstMinSol hV a⟩

/-- **Attainment of the first minimum value (`\eqref{uaua}`)**: `F(a) = ‖u_a‖_V^2`. -/
theorem potentialEnergy_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    potentialEnergy V (firstMinSol V a) = firstMinValue V a := by
  refine le_antisymm ?_ (firstMinValue_le_potentialEnergy hV (firstMinSol_mem_admissibleAt hV a))
  rw [firstMinValue_def]
  refine le_csInf ((admissibleAt_nonempty a).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact potentialEnergy_firstMinSol_le_of_eval_eq_one hV ((mem_admissibleAt_iff a w).mp hw).1

/-- **Unique characterization of `firstMinSol` on `K_a` (`\eqref{uaua}`)**: `w ∈ K_a` achieves
`‖w‖_V^2 = F(a)` if and only if `w = firstMinSol V a`. -/
theorem unique_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) (w : W1p volume (⊤ : Opens ℝ) 2) :
    (w ∈ admissibleAt a ∧ potentialEnergy V w = firstMinValue V a) ↔ w = firstMinSol V a := by
  refine ⟨fun ⟨hw, he⟩ ↦ eq_firstMinSol_of_eval_eq_one_of_potentialEnergy_le hV
    ((mem_admissibleAt_iff a w).mp hw).1 (by rw [he, potentialEnergy_firstMinSol hV a]),
    fun h ↦ ?_⟩
  subst h
  exact ⟨firstMinSol_mem_admissibleAt hV a, potentialEnergy_firstMinSol hV a⟩

end ExponentialBounds

/-! ### Punctured-line `W^{2,\infty}` regularity `\eqref{p1}` and derivative bounds `\eqref{p3}` -/

section RegularityAndDerivatives

private lemma realLineEval_ofTestFunction_top (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    realLineEval (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x = φ x :=
  realLineEval_eq_of_continuous_ae_eq _ φ.contDiff.continuous
    (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ) x

private lemma h1DerivL_ofTestFunction_top_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) := by
  have hg := W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
  filter_upwards [hg] with x hx
  rw [coeFn_h1DerivL, hx, gradient_eq_deriv']

private lemma integrable_exp_neg_mul_abs (c a : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x - a|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := a), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have h1 : IntegrableOn (fun x ↦ Real.exp (-c * a) * Real.exp (c * x)) (Iic a) volume :=
      (integrableOn_exp_mul_Iic hc a).const_mul (Real.exp (-c * a))
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hx)), ← Real.exp_add]; ring_nf
  · have h2 : IntegrableOn (fun x ↦ Real.exp (c * a) * Real.exp (-c * x)) (Ioi a) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) a).const_mul (Real.exp (c * a))
    refine h2.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos (sub_pos.mpr (mem_Ioi.mp hx)), ← Real.exp_add]; ring_nf

private lemma integrable_potential_mul_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    Integrable (fun x : ℝ ↦ V x * realLineEval (firstMinSol V a) x) volume := by
  have hu_int : Integrable (realLineEval (firstMinSol V a)) volume := by
    refine (integrable_exp_neg_mul_abs (Real.sqrt v₀) a (Real.sqrt_pos.mpr hV.v₀_pos)).mono'
      (continuous_realLineEval (firstMinSol V a)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (firstMinSol_pos hV a x).le]
    exact firstMinSol_le_exp_neg_sqrt_v₀ hV a x
  refine hu_int.bdd_mul hV.aestronglyMeasurable (c := v₁) ?_
  filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
  rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
  exact hx₁

/-- Weak second-derivative equation `(h1DerivL u_a)' = V * u_a` on any open set `Ω` avoiding `a`. -/
theorem hasWeakLineDerivOn_h1DerivL_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) (Ω : Opens ℝ) (ha : a ∉ (Ω : Set ℝ)) :
    HasWeakLineDerivOn volume Ω (h1DerivL (firstMinSol V a) : ℝ → ℝ)
      (fun x ↦ V x * realLineEval (firstMinSol V a) x) 1 := by
  let u := firstMinSol V a
  have hu'_loc : LocallyIntegrableOn (h1DerivL u : ℝ → ℝ) Ω volume :=
    ((Lp.memLp (h1DerivL u)).locallyIntegrable Fact.out).locallyIntegrableOn _
  have hVu_int : Integrable (fun x : ℝ ↦ V x * realLineEval u x) volume :=
    integrable_potential_mul_firstMinSol hV a
  refine hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, hu'_loc, hVu_int.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  let φ_top : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ _ ↦ trivial⟩
  let v : W1p volume (⊤ : Opens ℝ) 2 := W1p.ofTestFunctionₗ volume ⊤ 2 φ_top
  have hv_at : realLineEval v a = 0 := by
    rw [realLineEval_ofTestFunction_top]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ ha (φ.tsupport_subset hmem)
  have hortho := potentialInner_firstMinSol_eq_zero hV a hv_at
  rw [potentialInner_eq_add hV u v] at hortho
  have h1 : ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (h1DerivL u : ℝ → ℝ) x =
      ∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [h1DerivL_ofTestFunction_top_ae φ_top] with x hx
    change lineDeriv ℝ (φ : ℝ → ℝ) x 1 * (h1DerivL u : ℝ → ℝ) x = _
    rw [TauCeti.lineDeriv_one, hx]
    change deriv (φ : ℝ → ℝ) x * (h1DerivL u : ℝ → ℝ) x =
      (h1DerivL u : ℝ → ℝ) x * deriv (φ : ℝ → ℝ) x
    ring
  have h2 : ∫ x : ℝ, (φ : ℝ → ℝ) x • (V x * realLineEval u x) =
      ∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [h1ValueL_ae_eq_realLineEval u, h1ValueL_ae_eq_realLineEval v] with x hu_ae hv_ae
    rw [hu_ae, hv_ae, realLineEval_ofTestFunction_top]
    change (φ : ℝ → ℝ) x * (V x * realLineEval u x) =
      V x * realLineEval u x * (φ : ℝ → ℝ) x
    ring
  rw [h1, h2]
  linarith

private lemma setIntegral_Iic_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (∫ t in Iic y, f t) - ∫ t in Iic x, f t = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q → (∫ t in Iic q, f t) - ∫ t in Iic p, f t = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [← Iic_union_Ioc_eq_Iic hpq, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn, intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma neg_setIntegral_Ici_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (-(∫ t in Ici y, f t)) - (-(∫ t in Ici x, f t)) = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q →
      (-(∫ t in Ici q, f t)) - (-(∫ t in Ici p, f t)) = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
      have hunion : Ioc p q ∪ Ioi q = Ioi p := Ioc_union_Ioi_eq_Ioi hpq
      have hdisj : Disjoint (Ioc p q) (Ioi q) :=
        Set.disjoint_iff.mpr fun _ ⟨ht1, ht2⟩ ↦ not_lt_of_ge ht1.2 ht2
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma continuous_setIntegral_Iic {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ ∫ t in Iic x, f t) := by
  have heq : (fun x : ℝ ↦ ∫ t in Iic x, f t) =
      fun x : ℝ ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [setIntegral_Iic_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma continuous_neg_setIntegral_Ici {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ -(∫ t in Ici x, f t)) := by
  have heq : (fun x : ℝ ↦ -(∫ t in Ici x, f t)) =
      fun x : ℝ ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [neg_setIntegral_Ici_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma integral_Iic_exp_neg_mul_abs {c a x : ℝ} (hc : 0 < c) (hxa : x ≤ a) :
    ∫ t in Iic x, Real.exp (-c * |t - a|) = c⁻¹ * Real.exp (-c * |x - a|) := by
  have heq : ∫ t in Iic x, Real.exp (-c * |t - a|) =
      ∫ t in Iic x, Real.exp (-c * a) * Real.exp (c * t) := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
    rw [abs_of_nonpos (sub_nonpos.mpr ((mem_Iic.mp ht).trans hxa)), ← Real.exp_add]; ring_nf
  rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Iic hc x,
    abs_of_nonpos (sub_nonpos.mpr hxa)]
  calc Real.exp (-c * a) * (Real.exp (c * x) / c)
      = c⁻¹ * (Real.exp (-c * a) * Real.exp (c * x)) := by ring
    _ = c⁻¹ * Real.exp (-c * a + c * x) := by rw [← Real.exp_add]
    _ = c⁻¹ * Real.exp (-c * -(x - a)) := by congr 2; ring

private lemma integral_Ici_exp_neg_mul_abs {c a x : ℝ} (hc : 0 < c) (hax : a ≤ x) :
    ∫ t in Ici x, Real.exp (-c * |t - a|) = c⁻¹ * Real.exp (-c * |x - a|) := by
  rw [integral_Ici_eq_integral_Ioi]
  have heq : ∫ t in Ioi x, Real.exp (-c * |t - a|) =
      ∫ t in Ioi x, Real.exp (c * a) * Real.exp (-c * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [abs_of_pos (sub_pos.mpr (hax.trans_lt (mem_Ioi.mp ht))), ← Real.exp_add]; ring_nf
  rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) x,
    abs_of_nonneg (sub_nonneg.mpr hax)]
  calc Real.exp (c * a) * (-Real.exp (-c * x) / -c)
      = c⁻¹ * (Real.exp (c * a) * Real.exp (-c * x)) := by field_simp [hc.ne']
    _ = c⁻¹ * Real.exp (-c * (x - a)) := by rw [← Real.exp_add]; congr 2; ring

private lemma setIntegral_Iic_potential_mul_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a x : ℝ} (hxa : x ≤ a) :
    (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤
        ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t ∧
      ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t ≤
        (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) := by
  have hf_int := (integrable_potential_mul_firstMinSol hV a).integrableOn (s := Iic x)
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hs₁ : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hV.v₁_pos
  have hlow_int : IntegrableOn (fun t ↦ v₀ * Real.exp (-Real.sqrt v₁ * |t - a|)) (Iic x) volume :=
    ((integrable_exp_neg_mul_abs (Real.sqrt v₁) a hs₁).const_mul v₀).integrableOn
  have hhigh_int : IntegrableOn (fun t ↦ v₁ * Real.exp (-Real.sqrt v₀ * |t - a|)) (Iic x) volume :=
    ((integrable_exp_neg_mul_abs (Real.sqrt v₀) a hs₀).const_mul v₁).integrableOn
  constructor
  · calc (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|)
        = v₀ * ∫ t in Iic x, Real.exp (-Real.sqrt v₁ * |t - a|) := by
          rw [integral_Iic_exp_neg_mul_abs hs₁ hxa]; ring
      _ = ∫ t in Iic x, v₀ * Real.exp (-Real.sqrt v₁ * |t - a|) :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t := by
          refine integral_mono_ae hlow_int hf_int ?_
          filter_upwards [ae_restrict_of_ae hV.ae_v₀_le] with t ht
          exact mul_le_mul ht (exp_neg_sqrt_v₁_le_firstMinSol hV a t) (Real.exp_nonneg _)
            (hV.v₀_pos.le.trans ht)
  · calc ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t
        ≤ ∫ t in Iic x, v₁ * Real.exp (-Real.sqrt v₀ * |t - a|) := by
          refine integral_mono_ae hf_int hhigh_int ?_
          filter_upwards [ae_restrict_of_ae hV.ae_le] with t ⟨ht₀, ht₁⟩
          exact mul_le_mul ht₁ (firstMinSol_le_exp_neg_sqrt_v₀ hV a t)
            (firstMinSol_pos hV a t).le (hV.v₀_pos.le.trans ht₀ |>.trans ht₁)
      _ = v₁ * ∫ t in Iic x, Real.exp (-Real.sqrt v₀ * |t - a|) :=
          MeasureTheory.integral_const_mul _ _
      _ = (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) := by
          rw [integral_Iic_exp_neg_mul_abs hs₀ hxa]; ring

private lemma setIntegral_Ici_potential_mul_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a x : ℝ} (hax : a ≤ x) :
    (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤
        ∫ t in Ici x, V t * realLineEval (firstMinSol V a) t ∧
      ∫ t in Ici x, V t * realLineEval (firstMinSol V a) t ≤
        (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) := by
  have hf_int := (integrable_potential_mul_firstMinSol hV a).integrableOn (s := Ici x)
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hs₁ : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hV.v₁_pos
  have hlow_int : IntegrableOn (fun t ↦ v₀ * Real.exp (-Real.sqrt v₁ * |t - a|)) (Ici x) volume :=
    ((integrable_exp_neg_mul_abs (Real.sqrt v₁) a hs₁).const_mul v₀).integrableOn
  have hhigh_int : IntegrableOn (fun t ↦ v₁ * Real.exp (-Real.sqrt v₀ * |t - a|)) (Ici x) volume :=
    ((integrable_exp_neg_mul_abs (Real.sqrt v₀) a hs₀).const_mul v₁).integrableOn
  constructor
  · calc (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|)
        = v₀ * ∫ t in Ici x, Real.exp (-Real.sqrt v₁ * |t - a|) := by
          rw [integral_Ici_exp_neg_mul_abs hs₁ hax]; ring
      _ = ∫ t in Ici x, v₀ * Real.exp (-Real.sqrt v₁ * |t - a|) :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ t in Ici x, V t * realLineEval (firstMinSol V a) t := by
          refine integral_mono_ae hlow_int hf_int ?_
          filter_upwards [ae_restrict_of_ae hV.ae_v₀_le] with t ht
          exact mul_le_mul ht (exp_neg_sqrt_v₁_le_firstMinSol hV a t) (Real.exp_nonneg _)
            (hV.v₀_pos.le.trans ht)
  · calc ∫ t in Ici x, V t * realLineEval (firstMinSol V a) t
        ≤ ∫ t in Ici x, v₁ * Real.exp (-Real.sqrt v₀ * |t - a|) := by
          refine integral_mono_ae hf_int hhigh_int ?_
          filter_upwards [ae_restrict_of_ae hV.ae_le] with t ⟨ht₀, ht₁⟩
          exact mul_le_mul ht₁ (firstMinSol_le_exp_neg_sqrt_v₀ hV a t)
            (firstMinSol_pos hV a t).le (hV.v₀_pos.le.trans ht₀ |>.trans ht₁)
      _ = v₁ * ∫ t in Ici x, Real.exp (-Real.sqrt v₀ * |t - a|) :=
          MeasureTheory.integral_const_mul _ _
      _ = (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) := by
          rw [integral_Ici_exp_neg_mul_abs hs₀ hax]; ring

private lemma h1DerivL_firstMinSol_ae_Iio {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    (h1DerivL (firstMinSol V a) : ℝ → ℝ) =ᵐ[volume.restrict (Iio a)]
      fun x ↦ ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t := by
  let u := firstMinSol V a
  let f : ℝ → ℝ := fun t ↦ V t * realLineEval u t
  have hf_int : Integrable f volume := integrable_potential_mul_firstMinSol hV a
  let gL : ℝ → ℝ := fun x ↦ ∫ t in Iic x, f t
  let J : ℕ → Set ℝ := fun n ↦ Ioo (a - (n + 2 : ℝ)) a
  have ht₀_mem : ∀ n : ℕ, a - 1 ∈ J n := fun n ↦
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
  have hex : ∀ n : ℕ, ∃ c, (h1DerivL u : ℝ → ℝ) =ᵐ[volume.restrict (J n)]
      fun x ↦ c + ∫ t in (a - 1)..x, f t := fun n ↦
    (hasWeakLineDerivOn_h1DerivL_firstMinSol hV a ⟨J n, isOpen_Ioo⟩
      (by simp [J])).exists_ae_eq_add_intervalIntegral (ht₀_mem n)
  choose c hc using hex
  have hc0 : ∀ n : ℕ, c n = c 0 := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsub : J 0 ⊆ J n := by
      dsimp only [J]
      rw [Nat.cast_zero, zero_add]
      exact Ioo_subset_Ioo (by linarith) le_rfl
    have : (ae (volume.restrict (J 0))).NeBot := ae_restrict_neBot.2 (by simp [J])
    obtain ⟨t, htn, ht0⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub (hc n)).and (hc 0)).exists
    exact add_right_cancel (htn.symm.trans ht0)
  have hU : (⋃ n : ℕ, J n) = Iio a := by
    ext x
    simp only [mem_iUnion, J, mem_Ioo, mem_Iio]
    refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (a - x)
    exact ⟨n, by linarith, hx⟩
  have hae_const : (h1DerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Iio a)]
      fun x ↦ (c 0 - gL (a - 1)) + gL x := by
    change ∀ᵐ x ∂volume.restrict (Iio a), (h1DerivL u : ℝ → ℝ) x = (c 0 - gL (a - 1)) + gL x
    rw [← hU, ae_restrict_iUnion_iff]
    intro n
    filter_upwards [hc n] with x hx
    rw [hc0 n] at hx
    have hsub := setIntegral_Iic_sub hf_int (a - 1) x
    dsimp only [gL] at hsub ⊢
    linarith
  let C : ℝ := c 0 - gL (a - 1)
  have hC0 : C = 0 := by
    by_contra hne
    have hgL_lp : MemLp gL 2 (volume.restrict (Iio a)) := by
      have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
      have hdom : MemLp (fun x ↦ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)) 2
          (volume.restrict (Iio a)) := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        have hInt : IntegrableOn
            (fun x ↦ ((v₁ / Real.sqrt v₀) ^ 2 * Real.exp (-2 * Real.sqrt v₀ * a)) *
              Real.exp (2 * Real.sqrt v₀ * x)) (Iic a) volume :=
          (integrableOn_exp_mul_Iic (by linarith : 0 < 2 * Real.sqrt v₀) a).const_mul _
        refine (hInt.mono_set Iio_subset_Iic_self).congr_fun (fun x hx ↦ ?_) measurableSet_Iio
        dsimp only
        rw [abs_of_neg (sub_neg.mpr (mem_Iio.mp hx)), mul_pow, sq (Real.exp _), ← Real.exp_add,
          mul_assoc, ← Real.exp_add]
        ring_nf
      refine hdom.mono' (continuous_setIntegral_Iic hf_int).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      have hb := setIntegral_Iic_potential_mul_bounds hV (mem_Iio.mp hx).le
      have hpos_low : 0 ≤ (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) :=
        mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
      rw [Real.norm_of_nonneg (hpos_low.trans hb.1)]
      exact hb.2
    have hconst_lp : MemLp (fun _ : ℝ ↦ C) 2 (volume.restrict (Iio a)) := by
      have hsum_lp : MemLp (fun x ↦ C + gL x) 2 (volume.restrict (Iio a)) :=
        ((Lp.memLp (h1DerivL u)).mono_measure Measure.restrict_le_self).ae_eq hae_const
      refine (hsum_lp.sub hgL_lp).ae_eq (Eventually.of_forall fun x ↦ ?_)
      simp
    have hint_const : IntegrableOn (fun _ : ℝ ↦ C ^ 2) (Iio a) volume :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mp hconst_lp
    have hlt := ((integrable_const_iff.mp hint_const).resolve_left
      (pow_ne_zero 2 hne)).measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt
    exact hlt.ne (by simp)
  filter_upwards [hae_const] with x hx
  change (h1DerivL u : ℝ → ℝ) x = gL x
  have hx' : (h1DerivL u : ℝ → ℝ) x = C + gL x := hx
  rw [hx', hC0, zero_add]

private lemma h1DerivL_firstMinSol_ae_Ioi {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    (h1DerivL (firstMinSol V a) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)]
      fun x ↦ -(∫ t in Ici x, V t * realLineEval (firstMinSol V a) t) := by
  let u := firstMinSol V a
  let f : ℝ → ℝ := fun t ↦ V t * realLineEval u t
  have hf_int : Integrable f volume := integrable_potential_mul_firstMinSol hV a
  let gR : ℝ → ℝ := fun x ↦ -(∫ t in Ici x, f t)
  let J : ℕ → Set ℝ := fun n ↦ Ioo a (a + (n + 2 : ℝ))
  have ht₀_mem : ∀ n : ℕ, a + 1 ∈ J n := fun n ↦
    ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hex : ∀ n : ℕ, ∃ c, (h1DerivL u : ℝ → ℝ) =ᵐ[volume.restrict (J n)]
      fun x ↦ c + ∫ t in (a + 1)..x, f t := fun n ↦
    (hasWeakLineDerivOn_h1DerivL_firstMinSol hV a ⟨J n, isOpen_Ioo⟩
      (by simp [J])).exists_ae_eq_add_intervalIntegral (ht₀_mem n)
  choose c hc using hex
  have hc0 : ∀ n : ℕ, c n = c 0 := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsub : J 0 ⊆ J n := by
      dsimp only [J]
      rw [Nat.cast_zero, zero_add]
      exact Ioo_subset_Ioo le_rfl (by linarith)
    have : (ae (volume.restrict (J 0))).NeBot := ae_restrict_neBot.2 (by simp [J])
    obtain ⟨t, htn, ht0⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub (hc n)).and (hc 0)).exists
    exact add_right_cancel (htn.symm.trans ht0)
  have hU : (⋃ n : ℕ, J n) = Ioi a := by
    ext x
    simp only [mem_iUnion, J, mem_Ioo, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
    exact ⟨n, hx, by linarith⟩
  have hae_const : (h1DerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)]
      fun x ↦ (c 0 - gR (a + 1)) + gR x := by
    change ∀ᵐ x ∂volume.restrict (Ioi a), (h1DerivL u : ℝ → ℝ) x = (c 0 - gR (a + 1)) + gR x
    rw [← hU, ae_restrict_iUnion_iff]
    intro n
    filter_upwards [hc n] with x hx
    rw [hc0 n] at hx
    have hsub := neg_setIntegral_Ici_sub hf_int (a + 1) x
    dsimp only [gR] at hsub ⊢
    linarith
  let C : ℝ := c 0 - gR (a + 1)
  have hC0 : C = 0 := by
    by_contra hne
    have hgR_lp : MemLp gR 2 (volume.restrict (Ioi a)) := by
      have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
      have hdom : MemLp (fun x ↦ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)) 2
          (volume.restrict (Ioi a)) := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        have hInt : IntegrableOn
            (fun x ↦ ((v₁ / Real.sqrt v₀) ^ 2 * Real.exp (2 * Real.sqrt v₀ * a)) *
              Real.exp (-2 * Real.sqrt v₀ * x)) (Ioi a) volume :=
          (integrableOn_exp_mul_Ioi (by linarith : -2 * Real.sqrt v₀ < 0) a).const_mul _
        refine hInt.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [abs_of_pos (sub_pos.mpr (mem_Ioi.mp hx)), mul_pow, sq (Real.exp _), ← Real.exp_add,
          mul_assoc, ← Real.exp_add]
        ring_nf
      refine hdom.mono' (continuous_neg_setIntegral_Ici hf_int).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hb := setIntegral_Ici_potential_mul_bounds hV (mem_Ioi.mp hx).le
      have hpos_low : 0 ≤ (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) :=
        mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
      have hnonpos : gR x ≤ 0 := by
        dsimp only [gR]
        linarith [hpos_low, hb.1]
      rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
      dsimp only [gR]
      linarith [hb.2]
    have hconst_lp : MemLp (fun _ : ℝ ↦ C) 2 (volume.restrict (Ioi a)) := by
      have hsum_lp : MemLp (fun x ↦ C + gR x) 2 (volume.restrict (Ioi a)) :=
        ((Lp.memLp (h1DerivL u)).mono_measure Measure.restrict_le_self).ae_eq hae_const
      refine (hsum_lp.sub hgR_lp).ae_eq (Eventually.of_forall fun x ↦ ?_)
      simp
    have hint_const : IntegrableOn (fun _ : ℝ ↦ C ^ 2) (Ioi a) volume :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mp hconst_lp
    have hlt := ((integrable_const_iff.mp hint_const).resolve_left
      (pow_ne_zero 2 hne)).measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt
    exact hlt.ne (by simp)
  filter_upwards [hae_const] with x hx
  change (h1DerivL u : ℝ → ℝ) x = gR x
  have hx' : (h1DerivL u : ℝ → ℝ) x = C + gR x := hx
  rw [hx', hC0, zero_add]

/-- Classical differentiability and left-tail integral representation on `(-∞, a)`:
for `x < a`, `HasDerivAt (realLineEval (firstMinSol V a)) (∫ t in Iic x, V t * u_a(t)) x`. -/
theorem hasDerivAt_firstMinSol_of_lt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a x : ℝ} (hxa : x < a) :
    HasDerivAt (realLineEval (firstMinSol V a))
      (∫ t in Iic x, V t * realLineEval (firstMinSol V a) t) x := by
  let u := firstMinSol V a
  let gL : ℝ → ℝ := fun y ↦ ∫ t in Iic y, V t * realLineEval u t
  have hgL_cont : Continuous gL :=
    continuous_setIntegral_Iic (integrable_potential_mul_firstMinSol hV a)
  have hftc : ∀ y ∈ Iio a, realLineEval u y = realLineEval u x + ∫ s in x..y, gL s := by
    intro y hy
    rw [← sub_eq_iff_eq_add', realLineEval_sub_eq_integral_h1DerivL u x y]
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc x y ⊆ Iio a := fun s hs ↦
      (uIoc_subset_uIcc hs).2.trans_lt (max_lt hxa hy)
    filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp (h1DerivL_firstMinSol_ae_Iio hV a)]
      with s hs hsmem
    exact hs (hsub hsmem)
  have hprim : HasDerivAt (fun y ↦ realLineEval u x + ∫ s in x..y, gL s) (gL x) x :=
    (hgL_cont.integral_hasStrictDerivAt x x).hasDerivAt.const_add (realLineEval u x)
  exact hprim.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Iio_mem_nhds hxa) fun y hy ↦ hftc y hy)

/-- Classical differentiability and right-tail integral representation on `(a, ∞)`:
for `a < x`, `HasDerivAt (realLineEval (firstMinSol V a)) (-∫ t in Ici x, V t * u_a(t)) x`. -/
theorem hasDerivAt_firstMinSol_of_gt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a x : ℝ} (hax : a < x) :
    HasDerivAt (realLineEval (firstMinSol V a))
      (-(∫ t in Ici x, V t * realLineEval (firstMinSol V a) t)) x := by
  let u := firstMinSol V a
  let gR : ℝ → ℝ := fun y ↦ -(∫ t in Ici y, V t * realLineEval u t)
  have hgR_cont : Continuous gR :=
    continuous_neg_setIntegral_Ici (integrable_potential_mul_firstMinSol hV a)
  have hftc : ∀ y ∈ Ioi a, realLineEval u y = realLineEval u x + ∫ s in x..y, gR s := by
    intro y hy
    rw [← sub_eq_iff_eq_add', realLineEval_sub_eq_integral_h1DerivL u x y]
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc x y ⊆ Ioi a := fun s hs ↦
      (lt_min hax hy).trans_le (uIoc_subset_uIcc hs).1
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (h1DerivL_firstMinSol_ae_Ioi hV a)]
      with s hs hsmem
    exact hs (hsub hsmem)
  have hprim : HasDerivAt (fun y ↦ realLineEval u x + ∫ s in x..y, gR s) (gR x) x :=
    (hgR_cont.integral_hasStrictDerivAt x x).hasDerivAt.const_add (realLineEval u x)
  exact hprim.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hax) fun y hy ↦ hftc y hy)

/-- Left-tail integral formula for `deriv (realLineEval (firstMinSol V a))` on `(-∞, a)`. -/
theorem deriv_firstMinSol_eq_integral_Iic {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a x : ℝ} (hxa : x < a) :
    deriv (realLineEval (firstMinSol V a)) x =
      ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t :=
  (hasDerivAt_firstMinSol_of_lt hV hxa).deriv

/-- Right-tail integral formula for `deriv (realLineEval (firstMinSol V a))` on `(a, ∞)`. -/
theorem deriv_firstMinSol_eq_neg_integral_Ici {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a x : ℝ} (hax : a < x) :
    deriv (realLineEval (firstMinSol V a)) x =
      -(∫ t in Ici x, V t * realLineEval (firstMinSol V a) t) :=
  (hasDerivAt_firstMinSol_of_gt hV hax).deriv

/-- **Two-sided derivative bounds `\eqref{p3}`** on `ℝ \ {a}` (using `TauCeti.realSign (a - x)`):
`(v₀ / √v₁) exp(-√v₁ |x - a|) ≤ sgn(a - x) u_a'(x) ≤ (v₁ / √v₀) exp(-√v₀ |x - a|)`. -/
theorem firstMinSol_deriv_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a x : ℝ} (hne : x ≠ a) :
    (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤
        realSign (a - x) * deriv (realLineEval (firstMinSol V a)) x ∧
      realSign (a - x) * deriv (realLineEval (firstMinSol V a)) x ≤
        (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) := by
  rcases lt_or_gt_of_ne hne with hxa | hax
  · rw [realSign_of_pos (sub_pos.mpr hxa), one_mul, deriv_firstMinSol_eq_integral_Iic hV hxa]
    exact setIntegral_Iic_potential_mul_bounds hV hxa.le
  · rw [realSign_of_neg (sub_neg.mpr hax), deriv_firstMinSol_eq_neg_integral_Ici hV hax,
      neg_one_mul, neg_neg]
    exact setIntegral_Ici_potential_mul_bounds hV hax.le

/-- Almost-everywhere agreement `h1DerivL u_a =ᵐ deriv (realLineEval u_a)` on `ℝ`. -/
theorem h1DerivL_firstMinSol_ae_eq_deriv {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    (h1DerivL (firstMinSol V a) : ℝ → ℝ) =ᵐ[volume] deriv (realLineEval (firstMinSol V a)) := by
  have hmeas : (volume : Measure ℝ) = volume.restrict (Iio a) + volume.restrict (Ioi a) := by
    have hvol : (volume : Measure ℝ) = volume.restrict (Iio a ∪ Ioi a) := by
      have hcongr : (volume : Measure ℝ).restrict univ =
          (volume : Measure ℝ).restrict (Iio a ∪ Ioi a) := by
        refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
        · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton a)
          simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, not_or, not_lt,
            true_and] at hx
          exact mem_singleton_iff.mpr (le_antisymm hx.2 hx.1)
        · simp
      rwa [Measure.restrict_univ] at hcongr
    rwa [Measure.restrict_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h2.le h1)
      measurableSet_Ioi] at hvol
  refine ((ae_add_measure_iff (μ := volume.restrict (Iio a))
    (ν := volume.restrict (Ioi a))).mpr ⟨?_, ?_⟩).filter_mono (ae_mono hmeas.le)
  · filter_upwards [h1DerivL_firstMinSol_ae_Iio hV a, ae_restrict_mem measurableSet_Iio]
      with x hx hmem
    rw [hx, deriv_firstMinSol_eq_integral_Iic hV hmem]
  · filter_upwards [h1DerivL_firstMinSol_ae_Ioi hV a, ae_restrict_mem measurableSet_Ioi]
      with x hx hmem
    rw [hx, deriv_firstMinSol_eq_neg_integral_Ici hV hmem]

/-- **Punctured-line `W^{2,\infty}(ℝ \ {a})` membership and weak ODE `\eqref{p1}`**:
there exists `w ∈ Wkp volume ⟨{x | x ≠ a}, isOpen_ne⟩ ⊤ 2` whose value, first weak derivative,
and second weak derivative agree a.e. on `ℝ \ {a}` with `u_a`, `u_a'`, and `V * u_a`. -/
theorem exists_wkp_top_two_punctured_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    ∃ w : Wkp volume ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩ ⊤ 2,
      Wkp.value 2 w =ᵐ[volume.restrict {x : ℝ | x ≠ a}] realLineEval (firstMinSol V a) ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict {x : ℝ | x ≠ a}]
        deriv (realLineEval (firstMinSol V a)) ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict {x : ℝ | x ≠ a}]
        fun x ↦ V x * realLineEval (firstMinSol V a) x := by
  let Ω : Opens ℝ := ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩
  let u := firstMinSol V a
  have hu_lp : MemLp (realLineEval u) ⊤ (volume.restrict (Ω : Set ℝ)) := by
    refine memLp_top_of_bound (continuous_realLineEval u).aestronglyMeasurable.restrict 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, ← realLineSupNorm_firstMinSol hV a]
    exact abs_realLineEval_le_realLineSupNorm u x
  have hu'_lp : MemLp (deriv (realLineEval u)) ⊤ (volume.restrict (Ω : Set ℝ)) := by
    have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
        ‖deriv (realLineEval u) x‖ ≤ v₁ / Real.sqrt v₀ := by
      filter_upwards [ae_restrict_mem isOpen_ne.measurableSet] with x (hx : x ≠ a)
      have hb := firstMinSol_deriv_bounds hV hx
      have hsgn : |realSign (a - x) * deriv (realLineEval u) x| = |deriv (realLineEval u) x| := by
        rw [abs_mul]
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · rw [realSign_of_pos (sub_pos.mpr hlt), _root_.abs_one, one_mul]
        · rw [realSign_of_neg (sub_neg.mpr hgt), _root_.abs_neg, _root_.abs_one, one_mul]
      have hpos : 0 ≤ realSign (a - x) * deriv (realLineEval u) x :=
        (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _))
          (Real.exp_nonneg _)).trans hb.1
      rw [Real.norm_eq_abs, ← hsgn, abs_of_nonneg hpos]
      refine hb.2.trans ?_
      have hexp_le : Real.exp (-Real.sqrt v₀ * |x - a|) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [Real.sqrt_pos.mpr hV.v₀_pos, abs_nonneg (x - a)]
      calc (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)
          ≤ (v₁ / Real.sqrt v₀) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le
              (div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _))
        _ = v₁ / Real.sqrt v₀ := mul_one _
    exact (memLp_top_of_bound
      ((Lp.memLp (h1DerivL u)).aestronglyMeasurable.restrict.congr
        (ae_restrict_of_ae (h1DerivL_firstMinSol_ae_eq_deriv hV a)))
      (v₁ / Real.sqrt v₀) hbd)
  have hu''_lp : MemLp (fun x ↦ V x * realLineEval u x) ⊤ (volume.restrict (Ω : Set ℝ)) := by
    refine memLp_top_of_bound
      (hV.aestronglyMeasurable.restrict.mul
        (continuous_realLineEval u).aestronglyMeasurable.restrict)
      v₁ ?_
    filter_upwards [ae_restrict_of_ae hV.ae_le] with x ⟨hx₀, hx₁⟩
    have hu_le : |realLineEval u x| ≤ 1 := by
      rw [← realLineSupNorm_firstMinSol hV a]
      exact abs_realLineEval_le_realLineSupNorm u x
    change ‖V x * realLineEval u x‖ ≤ v₁
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV.v₀_pos.le.trans hx₀)]
    nlinarith [abs_nonneg (realLineEval u x), hV.v₁_pos]
  have hd₁ : HasWeakLineDerivOn volume Ω (realLineEval u) (deriv (realLineEval u)) 1 := by
    have hF := (W1p.hasWeakFDerivOn u).mono (Ω' := Ω) le_top
    have hline : HasWeakLineDerivOn volume Ω (W1p.value u : ℝ → ℝ) (W1p.gradient u : ℝ → ℝ) 1 :=
      (hasWeakFDerivOn_iff.mp hF 1).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)
    have hval_ae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] realLineEval u :=
      (value_ae_eq_realLineEval u).filter_mono (ae_mono Measure.restrict_le_self)
    have hgrad_ae : (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)]
        deriv (realLineEval u) := by
      filter_upwards [ae_restrict_of_ae (h1DerivL_firstMinSol_ae_eq_deriv hV a)] with x hx
      rwa [← coeFn_h1DerivL]
    exact (hline.congr_ae hval_ae).congr_ae_deriv hgrad_ae
  have hd₂ : HasWeakLineDerivOn volume Ω (deriv (realLineEval u))
      (fun x ↦ V x * realLineEval u x) 1 :=
    (hasWeakLineDerivOn_h1DerivL_firstMinSol hV a Ω (by simp [Ω])).congr_ae
      (ae_restrict_of_ae (h1DerivL_firstMinSol_ae_eq_deriv hV a))
  exact Wkp.exists_two_of_hasWeakLineDerivOn_opens Ω hu_lp hu'_lp hu''_lp hd₁ hd₂

/-- Local `W^{2,\infty}_{loc}(ℝ \ {a})` membership of `realLineEval (firstMinSol V a)`. -/
theorem memWkpLocReal_top_two_punctured_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    MemWkpLocReal ⊤ {x : ℝ | x ≠ a} 2 (realLineEval (firstMinSol V a)) := by
  obtain ⟨w, hw_val, hw_d1, _⟩ := exists_wkp_top_two_punctured_firstMinSol hV a
  let Ω : Opens ℝ := ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩
  have h1 : HasWeakLineDerivOn volume Ω (realLineEval (firstMinSol V a))
      (deriv (realLineEval (firstMinSol V a))) 1 := by
    have hF := (W1p.hasWeakFDerivOn (firstMinSol V a)).mono (Ω' := Ω) le_top
    have hline : HasWeakLineDerivOn volume Ω (W1p.value (firstMinSol V a) : ℝ → ℝ)
        (W1p.gradient (firstMinSol V a) : ℝ → ℝ) 1 :=
      (hasWeakFDerivOn_iff.mp hF 1).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)
    exact (hline.congr_ae
      ((value_ae_eq_realLineEval (firstMinSol V a)).filter_mono
        (ae_mono Measure.restrict_le_self))).congr_ae_deriv
      ((ae_restrict_of_ae (h1DerivL_firstMinSol_ae_eq_deriv hV a)).mono fun x hx ↦ by
        rwa [← coeFn_h1DerivL])
  have h2 : HasWeakLineDerivOn volume Ω (deriv (realLineEval (firstMinSol V a)))
      (fun x ↦ V x * realLineEval (firstMinSol V a) x) 1 :=
    (hasWeakLineDerivOn_h1DerivL_firstMinSol hV a Ω (by simp [Ω])).congr_ae
      (ae_restrict_of_ae (h1DerivL_firstMinSol_ae_eq_deriv hV a))
  have hu_loc : MemLpLocReal ⊤ (Ω : Set ℝ) (realLineEval (firstMinSol V a)) :=
    ((Lp.memLp (Wkp.value 2 w)).ae_eq hw_val).memLpLocReal
  have hd1_loc : MemLpLocReal ⊤ (Ω : Set ℝ) (deriv (realLineEval (firstMinSol V a))) :=
    ((Lp.memLp (W1p.gradient (Wkp.lowerOrder 1 w))).ae_eq hw_d1).memLpLocReal
  have hd2_loc : MemLpLocReal ⊤ (Ω : Set ℝ)
      (fun x ↦ V x * realLineEval (firstMinSol V a) x) := by
    refine (memLp_top_of_bound
      (hV.aestronglyMeasurable.restrict.mul
        (continuous_realLineEval (firstMinSol V a)).aestronglyMeasurable.restrict)
      v₁ ?_).memLpLocReal
    filter_upwards [ae_restrict_of_ae hV.ae_le] with x ⟨hx₀, hx₁⟩
    have hu_le : |realLineEval (firstMinSol V a) x| ≤ 1 := by
      rw [← realLineSupNorm_firstMinSol hV a]
      exact abs_realLineEval_le_realLineSupNorm (firstMinSol V a) x
    change ‖V x * realLineEval (firstMinSol V a) x‖ ≤ v₁
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV.v₀_pos.le.trans hx₀)]
    nlinarith [abs_nonneg (realLineEval (firstMinSol V a) x), hV.v₁_pos]
  change MemWkpLocReal ⊤ (Ω : Set ℝ) 2 (realLineEval (firstMinSol V a))
  rw [memWkpLocReal_succ_iff_of_isOpen]
  refine ⟨hu_loc, deriv (realLineEval (firstMinSol V a)), h1, ?_⟩
  rw [memWkpLocReal_succ_iff_of_isOpen]
  exact ⟨hd1_loc, _, h2, memWkpLocReal_zero_iff.mpr hd2_loc⟩

/-- Pointwise a.e. classical second-derivative identity `u_a''(x) = V(x) u_a(x)` on `ℝ \ {a}`
(`\eqref{p1}`). -/
theorem ae_deriv_deriv_firstMinSol_eq {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    ∀ᵐ x ∂volume.restrict {x : ℝ | x ≠ a},
      HasDerivAt (deriv (realLineEval (firstMinSol V a)))
        (V x * realLineEval (firstMinSol V a) x) x ∧
      deriv (deriv (realLineEval (firstMinSol V a))) x =
        V x * realLineEval (firstMinSol V a) x := by
  let u := firstMinSol V a
  let f : ℝ → ℝ := fun t ↦ V t * realLineEval u t
  have hf_int : Integrable f volume := integrable_potential_mul_firstMinSol hV a
  have hf_loc : MemLpLocReal 1 univ f :=
    (memLpLocReal_one_iff_locallyIntegrableOn isOpen_univ.isLocallyClosed).mpr
      (hf_int.locallyIntegrable.locallyIntegrableOn _)
  let gL : ℝ → ℝ := fun x ↦ ∫ t in Iic x, f t
  let gR : ℝ → ℝ := fun x ↦ -(∫ t in Ici x, f t)
  have htop : Opens.interior (univ : Set ℝ) = ⊤ := SetLike.coe_injective (by simp)
  have hgL_ae : ∀ᵐ x ∂volume, HasDerivAt gL (f x) x := by
    have hweak : HasWeakLineDerivOn volume ⊤ gL f 1 := by
      refine hasWeakLineDerivOn_iff_locally.mpr fun x _ ↦ ?_
      refine ⟨⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, ?_⟩
      refine (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
        (hf_int.locallyIntegrable.locallyIntegrableOn _) ⟨by linarith, by linarith⟩).mpr
        ⟨gL x, Eventually.of_forall fun t ↦ ?_⟩
      dsimp only [gL]
      linarith [setIntegral_Iic_sub hf_int x t]
    have hw : MemWkpLocReal 1 univ 1 gL :=
      ⟨(continuous_setIntegral_Iic hf_int).continuousOn.memLpLocReal, f,
        by rwa [htop], hf_loc⟩
    exact hw.ae_hasDerivAt_of_continuous (continuous_setIntegral_Iic hf_int) hweak
  have hgR_ae : ∀ᵐ x ∂volume, HasDerivAt gR (f x) x := by
    have hweak : HasWeakLineDerivOn volume ⊤ gR f 1 := by
      refine hasWeakLineDerivOn_iff_locally.mpr fun x _ ↦ ?_
      refine ⟨⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, ?_⟩
      refine (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
        (hf_int.locallyIntegrable.locallyIntegrableOn _) ⟨by linarith, by linarith⟩).mpr
        ⟨gR x, Eventually.of_forall fun t ↦ ?_⟩
      dsimp only [gR]
      linarith [neg_setIntegral_Ici_sub hf_int x t]
    have hw : MemWkpLocReal 1 univ 1 gR :=
      ⟨(continuous_neg_setIntegral_Ici hf_int).continuousOn.memLpLocReal, f,
        by rwa [htop], hf_loc⟩
    exact hw.ae_hasDerivAt_of_continuous (continuous_neg_setIntegral_Ici hf_int) hweak
  filter_upwards [ae_restrict_of_ae hgL_ae, ae_restrict_of_ae hgR_ae,
    ae_restrict_mem isOpen_ne.measurableSet] with x hxL hxR (hne : x ≠ a)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hhd : HasDerivAt (deriv (realLineEval u)) (f x) x :=
      hxL.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦
        deriv_firstMinSol_eq_integral_Iic hV hy)
    exact ⟨hhd, hhd.deriv⟩
  · have hhd : HasDerivAt (deriv (realLineEval u)) (f x) x :=
      hxR.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦
        deriv_firstMinSol_eq_neg_integral_Ici hV hy)
    exact ⟨hhd, hhd.deriv⟩

end RegularityAndDerivatives

end Papers.arxiv_2311_00708
