module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Faria Martins, Frank W Nijhoff, Daniel
   Riccombeni, "The Darboux-KP system as an integrable Chern-Simons multiform theory in infinite
   dimensional space", arXiv:2305.03182 (v1), https://arxiv.org/abs/2305.03182. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_03182.MatrixForms
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Higher-Dimensional Chern-Simons Forms, Transgression, and Action Variations

This module completes Section 2 ("Higher-dimensional Chern-Simons theories") of Joao Faria Martins,
Frank W Nijhoff, and Daniel Riccombeni, *The Darboux-KP system as an integrable Chern-Simons
multiform theory in infinite dimensional space* (`arXiv:2305.03182v1`), building on
`Papers.arxiv_2305_03182.MatrixForms`.

## Main declarations

* `chernSimonsForm`, `chernSimonsForm_zero`, `chernSimonsForm_one`, `chernSimonsForm_two`,
  `IsSmoothMatrixForm.contDiff_chernSimonsForm`: higher Chern-Simons `(2n + 1)`-form, explicit
  degrees `1, 3, 5`, and `C^\infty` smoothness on arbitrary real normed spaces.
* `extDeriv_chernSimonsForm`, `extDeriv_chernSimonsForm_one`, `extDeriv_chernSimonsForm_two`,
  `variation_extDeriv_chernSimonsForm`, `variation_extDeriv_chernSimonsForm_eq_zero`: general
  transgression theorem, low-degree specializations, and first variation of `\mathrm{d}CS_{2n+1}`.
* `chernSimonsAction`, `variation_chernSimonsForm_one`, `variation_chernSimonsAction_one`,
  `variation_chernSimonsIntegration_one_of_cycle`: Chern-Simons action over smooth singular chains
  and pointwise, chain-level, and closed-`3`-cycle first variations of `CS_3`.

## Source correspondence

* Equations `\eqref{de:CS3}`, `\eqref{de:CS5}`, `\eqref{eq:CSs}`, `\eqref{eq:CS3}`,
  `\eqref{eq:CS5}` (lines 334–345): `chernSimonsForm_one`, `chernSimonsForm_two`,
  `extDeriv_chernSimonsForm_one`, `extDeriv_chernSimonsForm_two`.
* Equation `\eqref{eq:hi-CS}` (lines 350–352), Footnote 2 (line 354), Equation (2.4) (line 355),
  and lines 358–359: `chernSimonsForm`, `chernSimonsForm_zero`, `extDeriv_chernSimonsForm`,
  `variation_extDeriv_chernSimonsForm`, `variation_extDeriv_chernSimonsForm_eq_zero`.
* Equation `\eqref{eq:CSaction}` (line 369) and `3`-dimensional variational principle:
  `chernSimonsAction`, `variation_chernSimonsForm_one`, `variation_chernSimonsAction_one`,
  `variation_chernSimonsIntegration_one_of_cycle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03182

open ContinuousAlternatingMap
open scoped ContDiff Manifold

section ChernSimonsForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The higher-dimensional Chern-Simons `(2n + 1)`-form
`CS_{2n+1}(\boldsymbol{A}) = (n + 1)\int_0^1`
`\mathrm{Tr}(\boldsymbol{A}\wedge\boldsymbol{F}_\lambda^{\wedge n})\,\mathrm{d}\lambda`
for a matrix-valued connection `1`-form `\boldsymbol{A}`. -/
noncomputable def chernSimonsForm (n : ℕ) (A : MatrixDiffForm E m 1) :
    E → E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
  fun x ↦ ((n + 1 : ℝ)) • ∫ lam in (0 : ℝ)..1,
    castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) x

theorem chernSimonsForm_def (n : ℕ) (A : MatrixDiffForm E m 1) :
    chernSimonsForm n A = fun x ↦ ((n + 1 : ℝ)) • ∫ lam in (0 : ℝ)..1,
      castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) x := by rfl

/-- Closed-form evaluation in dimension `1` (`n = 0`):
`CS_1(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{A})`. -/
theorem chernSimonsForm_zero (A : MatrixDiffForm E m 1) :
    chernSimonsForm 0 A = trForm A := by
  ext x v; simp [chernSimonsForm_def]

/-- Closed-form evaluation in dimension `3` (`n = 1`):
`CS_3(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{A} \wedge \mathrm{d}\boldsymbol{A} +`
`\tfrac{2}{3} \boldsymbol{A} \wedge \boldsymbol{A} \wedge \boldsymbol{A})`. -/
theorem chernSimonsForm_one (A : MatrixDiffForm E m 1) :
    chernSimonsForm 1 A =
      trForm (wedgeMat A (dMat A) + ((2 : ℝ) / 3) • wedgeMat A (wedgeMat A A)) := by
  ext x
  have hfun : (fun lam : ℝ ↦ trForm (wedgeMat A (deformedCurvature A lam)) x) = fun lam : ℝ ↦
      lam • trForm (wedgeMat A (dMat A)) x + (lam ^ 2) • trForm (wedgeMat A (wedgeMat A A)) x := by
    ext lam; simp only [deformedCurvature_def, wedgeMat_add_right, wedgeMat_smul_right,
      trForm_add, trForm_smul, Pi.add_apply, Pi.smul_apply]
  have hcs : chernSimonsForm 1 A x =
      ((2 : ℝ)) • ∫ lam in (0 : ℝ)..1, trForm (wedgeMat A (deformedCurvature A lam)) x := by
    simp only [chernSimonsForm_def, castDiffForm_rfl, wedgePowMat_one]; norm_num
  rw [hcs, hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    (by simp : (∫ lam in (0 : ℝ)..1, lam) = (1 : ℝ) / 2),
    (by simp; norm_num : (∫ lam in (0 : ℝ)..1, lam ^ 2) = (1 : ℝ) / 3)]
  simp only [trForm_add, trForm_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]; norm_num

/-- Closed-form evaluation in dimension `5` (`n = 2`):
`CS_5(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{A} \wedge \mathrm{d}\boldsymbol{A} \wedge`
`\mathrm{d}\boldsymbol{A} + \tfrac{3}{2} \boldsymbol{A} \wedge \boldsymbol{A} \wedge`
`\boldsymbol{A} \wedge \mathrm{d}\boldsymbol{A} + \tfrac{3}{5} \boldsymbol{A}^{\wedge 5})`. -/
theorem chernSimonsForm_two (A : MatrixDiffForm E m 1) :
    chernSimonsForm 2 A =
      trForm (wedgeMat A (wedgeMat (dMat A) (dMat A)) +
        ((3 : ℝ) / 2) • wedgeMat A (wedgeMat (wedgeMat A A) (dMat A)) +
        ((3 : ℝ) / 5) • wedgeMat A (wedgeMat (wedgeMat A A) (wedgeMat A A))) := by
  ext x
  have hsym : ∀ v : Fin (1 + 2 * 2) → E,
      trForm (wedgeMat A (wedgeMat (dMat A) (wedgeMat A A))) x v =
        trForm (wedgeMat A (wedgeMat (wedgeMat A A) (dMat A))) x v := fun v ↦ by
    have ha1 : wedgeMat A (wedgeMat (dMat A) (wedgeMat A A)) =
        wedgeMat (wedgeMat A (dMat A)) (wedgeMat A A) := by rw [wedgeMat_assoc, castMatrixForm_rfl]
    have ha2 : wedgeMat (wedgeMat A A) (wedgeMat A (dMat A)) =
        wedgeMat A (wedgeMat (wedgeMat A A) (dMat A)) := by
      rw [wedgeMat_assoc A A (wedgeMat A (dMat A)), wedgeMat_assoc A A (dMat A),
        castMatrixForm_rfl, castMatrixForm_rfl]
    rw [ha1, trForm_wedgeMat_comm (wedgeMat A (dMat A)) (wedgeMat A A) x v,
      (by norm_num : (-1 : ℝ) ^ ((1 + (1 + 1)) * (1 + 1)) = 1), one_smul, ha2]; congr 1
  have hfun : (fun lam : ℝ ↦ trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) 2)) x) =
      fun lam : ℝ ↦ ((lam ^ 2) • trForm (wedgeMat A (wedgeMat (dMat A) (dMat A))) x +
        ((2 : ℝ) * lam ^ 3) • trForm (wedgeMat A (wedgeMat (wedgeMat A A) (dMat A))) x) +
        (lam ^ 4) • trForm (wedgeMat A (wedgeMat (wedgeMat A A) (wedgeMat A A))) x := by
    ext lam v; rw [wedgePowMat_succ, wedgePowMat_one]
    simp only [deformedCurvature_def, wedgeMat_add_left, wedgeMat_add_right, wedgeMat_smul_left,
      wedgeMat_smul_right, trForm_add, trForm_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hsym v]
    ring
  have hcs : chernSimonsForm 2 A x = ((3 : ℝ)) • ∫ lam in (0 : ℝ)..1,
      trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) 2)) x := by
    simp only [chernSimonsForm_def, castDiffForm_rfl]; norm_num
  have hp : ∀ k : ℕ, (∫ lam in (0 : ℝ)..1, lam ^ k) = 1 / ((k : ℝ) + 1) := fun k ↦ by simp
  rw [hcs, hfun,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, hp 2, hp 3, hp 4]
  simp only [trForm_add, trForm_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]; norm_num

/-! ### Smoothness, Transgression, and First Variation -/

private theorem extDeriv_finset_sum {ι : Type*} {k : ℕ} (s : Finset ι)
    (φ : ι → E → E [⋀^Fin k]→L[ℝ] ℝ) (hφ : ∀ i ∈ s, Differentiable ℝ (φ i)) (x : E) :
    extDeriv (fun y ↦ ∑ i ∈ s, φ i y) x = ∑ i ∈ s, extDeriv (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, φ i y) = φ a + (fun y ↦ ∑ i ∈ s, φ i y) :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, extDeriv_add (hφ a (Finset.mem_insert_self a s) x)
      (DifferentiableAt.fun_sum fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi) x),
      Finset.sum_insert ha, ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_finset_sum {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → ℝ → F) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simpa only [Finset.sum_empty] using continuous_const.intervalIntegrable a b, by simp⟩
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun _ ↦ Finset.sum_insert hi
    exact ⟨hfn ▸ hfi.add hs_int, by
      simp only [Finset.sum_insert hi]; rw [intervalIntegral.integral_add hfi hs_int, hs_eq]⟩

private lemma chernSimonsIntegrand_decomp {A : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ → ℝ)
      (formFam : ι → E → E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ),
      (∀ s, Continuous (c s)) ∧ (∀ s, ContDiff ℝ ∞ (formFam s)) ∧
      (∀ (lam : ℝ) (y : E), castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) y =
        ∑ s, c s lam • formFam s y) ∧
      ((fun y ↦ ∫ lam in (0 : ℝ)..1, castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) y) =
        fun y ↦ ∑ s, (∫ lam in (0 : ℝ)..1, c s lam) • formFam s y) := by
  have hexp : ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ → ℝ)
      (M : ι → MatrixDiffForm E m (2 * k)), (∀ s, Continuous (c s)) ∧
      (∀ s, IsSmoothMatrixForm (M s)) ∧
      (∀ lam : ℝ, wedgePowMat (deformedCurvature A lam) k = ∑ s, c s lam • M s) := fun k ↦ by
    induction k with
    | zero => exact ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ oneMat,
        fun _ ↦ continuous_const, fun _ ↦ IsSmoothMatrixForm.oneMat, fun _ ↦ by simp⟩
    | succ k ih =>
      rcases ih with ⟨ι, instFin, c, M, hc, hM, heq⟩; let _ := instFin
      refine ⟨ι ⊕ ι, inferInstance,
        Sum.elim (fun s lam ↦ lam * c s lam) (fun s lam ↦ lam ^ 2 * c s lam),
        Sum.elim (fun s ↦ wedgeMat (M s) (dMat A)) (fun s ↦ wedgeMat (M s) (wedgeMat A A)),
        by rintro (s | s); exacts [continuous_id.mul (hc s), (continuous_pow 2).mul (hc s)],
        by rintro (s | s); exacts [(hM s).wedgeMat hA.dMat, (hM s).wedgeMat (hA.wedgeMat hA)],
        fun lam ↦ ?_⟩
      rw [wedgePowMat_succ, heq lam, deformedCurvature_def, Fintype.sum_sum_type,
        wedgeMat_add_right, wedgeMat_smul_right, wedgeMat_smul_right,
        wedgeMat_sum_left, wedgeMat_sum_left, Finset.smul_sum, Finset.smul_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_smul]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;> rw [wedgeMat_smul_left, smul_comm]
  rcases hexp n with ⟨ι, instFin, c, M, hc, hM, heq⟩; let _ := instFin
  let formFam : ι → E → E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
    fun s ↦ castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega) (trForm (wedgeMat A (M s)))
  have hdecomp (lam : ℝ) (y : E) : castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) y =
      ∑ s, c s lam • formFam s y := by
    rw [heq lam]; ext v; simp only [formFam, castDiffForm_apply, wedgeMat_sum_right,
      wedgeMat_smul_right, trForm_sum, trForm_smul, Pi.smul_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  refine ⟨ι, instFin, c, formFam, hc, fun s ↦ ?_, hdecomp, ?_⟩
  · dsimp only [formFam]; rw [castDiffForm_trForm]
    exact ((hA.wedgeMat (hM s)).cast _).contDiff_trForm
  · funext y; simp_rw [hdecomp _ y]
    rw [(intervalIntegral_finset_sum Finset.univ (fun s lam ↦ c s lam • formFam s y) 0 1
      fun s _ ↦ ((hc s).smul continuous_const).intervalIntegrable 0 1).2]
    exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_smul_const (c s) (formFam s y)

/-- For every smooth matrix connection `1`-form `\boldsymbol{A}`, the higher Chern-Simons
`(2n + 1)`-form `CS_{2n+1}(\boldsymbol{A})` is `C^\infty` on `E`. -/
theorem IsSmoothMatrixForm.contDiff_chernSimonsForm {A : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (n : ℕ) : ContDiff ℝ ∞ (chernSimonsForm n A) := by
  rcases chernSimonsIntegrand_decomp hA n with ⟨ι, instFin, c, formFam, _, hform, _, hint⟩
  let _ := instFin
  have hfun : chernSimonsForm n A =
      fun y ↦ ((n + 1 : ℝ)) • ∑ s, (∫ lam in (0 : ℝ)..1, c s lam) • formFam s y :=
    funext fun y ↦ (congrFun (chernSimonsForm_def n A) y).trans
      (congrArg (((n + 1 : ℝ)) • ·) (congrFun hint y))
  rw [hfun]; exact (ContDiff.sum fun s _ ↦ (hform s).const_smul _).const_smul _

private theorem extDeriv_trForm_integrand {A : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (lam : ℝ) (n : ℕ) :
    extDeriv (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)))) =
    castDiffForm (show 1 + 1 + 2 * n = 2 * n + 1 + 1 by omega)
      (trForm (wedgeMat (dMat A + (2 * lam) • wedgeMat A A)
        (wedgePowMat (deformedCurvature A lam) n))) := by
  ext x v
  have hsmooth := (hA.wedgeMat ((hA.deformedCurvature lam).wedgePowMat n)).cast
    (show 1 + 2 * n = 2 * n + 1 by omega)
  rw [castDiffForm_trForm, extDeriv_trForm hsmooth, dMat_castMatrixForm, ← castDiffForm_trForm,
    castDiffForm_apply, castDiffForm_apply,
    dMat_wedgeMat hA ((hA.deformedCurvature lam).wedgePowMat n),
    dMat_wedgePowMat_deformedCurvature hA lam n]
  simp only [pow_one, wedgeMat_smul_right, wedgeMat_sub_right, castMatrixForm_smul,
    castMatrixForm_sub, wedgeMat_add_left, wedgeMat_smul_left, trForm_add, trForm_smul, trForm_sub,
    ← castDiffForm_trForm, castDiffForm_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  let w : Fin (1 + 1 + 2 * n) → E := v ∘ Fin.cast (show 1 + 1 + 2 * n = 2 * n + 1 + 1 by omega)
  let u₂ : Fin (1 + (2 * n + 1)) → E :=
    (v ∘ Fin.cast (show 1 + 2 * n + 1 = 2 * n + 1 + 1 by omega)) ∘
      Fin.cast (show 1 + (2 * n + 1) = 1 + 2 * n + 1 by omega)
  have ht1 : trForm (wedgeMat (dMat A) (wedgePowMat (deformedCurvature A lam) n)) x
      ((v ∘ Fin.cast (show 1 + 2 * n + 1 = 2 * n + 1 + 1 by omega)) ∘
        Fin.cast (show (1 + 1) + 2 * n = 1 + 2 * n + 1 by omega)) =
      trForm (wedgeMat (dMat A) (wedgePowMat (deformedCurvature A lam) n)) x w := rfl
  have hcyc : trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) n) A)) x u₂ =
      -(trForm (wedgeMat (wedgeMat A A) (wedgePowMat (deformedCurvature A lam) n)) x w) := by
    rw [trForm_wedgeMat_comm A (wedgeMat (wedgePowMat (deformedCurvature A lam) n) A) x _,
      (by rw [one_mul, Odd.neg_pow ⟨n, rfl⟩ (1 : ℝ), one_pow] : (-1 : ℝ) ^ (1 * (2 * n + 1)) = -1),
      neg_one_smul, neg_inj, trForm_wedgeMat_assoc,
      trForm_wedgeMat_comm (wedgePowMat (deformedCurvature A lam) n) (wedgeMat A A) x _,
      (by rw [Even.neg_pow ⟨n * 2, by ring⟩ (1 : ℝ), one_pow] : (-1 : ℝ) ^ (2 * n * 2) = 1),
      one_smul]; congr 1
  have hcastA : trForm (wedgeMat A (castMatrixForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)))) x u₂ =
      trForm (wedgeMat (wedgeMat A A) (wedgePowMat (deformedCurvature A lam) n)) x w := by
    have ha : wedgeMat A (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)) =
        castMatrixForm (by omega)
          (wedgeMat (wedgeMat A A) (wedgePowMat (deformedCurvature A lam) n)) := by
      rw [wedgeMat_assoc, castMatrixForm_trans, castMatrixForm_rfl]
    rw [wedgeMat_castMatrixForm_right, ha, castMatrixForm_trans, ← castDiffForm_trForm,
      castDiffForm_apply]; congr 1
  rw [ht1, hcyc, hcastA]; ring

private theorem extDeriv_chernSimonsForm_commute_integral {A : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (n : ℕ) (x : E) :
    (extDeriv (fun y ↦ ∫ lam in (0 : ℝ)..1, castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) y) x =
      ∫ lam in (0 : ℝ)..1, extDeriv (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)))) x) ∧
    IntervalIntegrable (fun lam : ℝ ↦ extDeriv (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)))) x)
      MeasureTheory.volume 0 1 := by
  rcases chernSimonsIntegrand_decomp hA n with ⟨ι, instFin, c, formFam, hc, hform, hdecomp, hint⟩
  let _ := instFin
  have hdiff : ∀ s, Differentiable ℝ (formFam s) := fun s ↦ (hform s).differentiable (by simp)
  have hfun_ed : (fun lam : ℝ ↦ extDeriv (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)))) x) =
      fun lam : ℝ ↦ ∑ s, c s lam • extDeriv (formFam s) x := funext fun lam ↦ by
    have hlam : castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) =
        fun y ↦ ∑ s, (c s lam • formFam s) y := funext fun y ↦ by simp [Pi.smul_apply, hdecomp]
    rw [hlam, extDeriv_finset_sum Finset.univ _ fun s _ ↦ (hdiff s).const_smul (c s lam)]
    exact Finset.sum_congr rfl fun s _ ↦ extDeriv_smul (c s lam) (formFam s)
  obtain ⟨hint_ed, hsum_ed⟩ := intervalIntegral_finset_sum Finset.univ
    (fun s lam ↦ c s lam • extDeriv (formFam s) x) 0 1
    fun s _ ↦ ((hc s).smul continuous_const).intervalIntegrable 0 1
  refine ⟨?_, by rwa [hfun_ed]⟩
  have hint' : (fun y ↦ ∑ s, (∫ lam in (0 : ℝ)..1, c s lam) • formFam s y) =
      fun y ↦ ∑ s, ((∫ lam in (0 : ℝ)..1, c s lam) • formFam s) y := rfl
  rw [hint, hint', hfun_ed, hsum_ed, extDeriv_finset_sum Finset.univ _ fun s _ ↦
    (hdiff s).const_smul (∫ lam in (0 : ℝ)..1, c s lam)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [extDeriv_smul, intervalIntegral.integral_smul_const]

private lemma hasDerivAt_castDiffForm {k₁ k₂ : ℕ} (h : k₁ = k₂)
    {f : ℝ → E → E [⋀^Fin k₁]→L[ℝ] ℝ} {d : E [⋀^Fin k₁]→L[ℝ] ℝ} {t : ℝ} {x : E}
    (hf : HasDerivAt (fun s ↦ f s x) d t) :
    HasDerivAt (fun s ↦ castDiffForm h (f s) x) (castDiffForm h (fun _ ↦ d) x) t := by
  subst h; simpa using hf

private lemma hasDerivAt_wedgeMat_curve {k l : ℕ}
    (A : ℝ → MatrixDiffForm E m k) (B : ℝ → MatrixDiffForm E m l)
    (A' : MatrixDiffForm E m k) (B' : MatrixDiffForm E m l) (t : ℝ) (x : E)
    (hA : ∀ i r, HasDerivAt (fun s ↦ A s i r x) (A' i r x) t)
    (hB : ∀ r j, HasDerivAt (fun s ↦ B s r j x) (B' r j x) t) (i j : Fin m) :
    HasDerivAt (fun s ↦ wedgeMat (A s) (B s) i j x)
      ((wedgeMat A' (B t) + wedgeMat (A t) B') i j x) t := by
  simp only [wedgeMat_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun r _ ↦ ?_
  let W := ContinuousAlternatingMap.pairedWedgeCLM (E := E) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
    (k := k) (l := l) (ContinuousLinearMap.mul ℝ ℝ)
  simpa only [W, Function.comp_def, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedgeCLM_apply] using
    (W.hasFDerivAt.comp_hasDerivAt t (hA i r)).clm_apply (hB r j)

private lemma hasDerivAt_trForm_wedgeMat_left {k l : ℕ}
    (A : ℝ → MatrixDiffForm E m k) (B : MatrixDiffForm E m l)
    (A' : MatrixDiffForm E m k) (t : ℝ) (x : E)
    (hA : ∀ i r, HasDerivAt (fun s ↦ A s i r x) (A' i r x) t) :
    HasDerivAt (fun s ↦ trForm (wedgeMat (A s) B) x) (trForm (wedgeMat A' B) x) t := by
  simpa only [trForm_apply, wedgeMat_zero_right, add_zero] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_wedgeMat_curve A (fun _ ↦ B) A' 0 t x hA (fun _ _ ↦ hasDerivAt_const t _) i i

private lemma hasDerivAt_trForm_wedgeMat_right {k l : ℕ}
    (A : MatrixDiffForm E m k) (B : ℝ → MatrixDiffForm E m l)
    (B' : MatrixDiffForm E m l) (t : ℝ) (x : E)
    (hB : ∀ r i, HasDerivAt (fun s ↦ B s r i x) (B' r i x) t) :
    HasDerivAt (fun s ↦ trForm (wedgeMat A (B s)) x) (trForm (wedgeMat A B') x) t := by
  simpa only [trForm_apply, wedgeMat_zero_left, zero_add] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_wedgeMat_curve (fun _ ↦ A) B 0 B' t x (fun _ _ ↦ hasDerivAt_const t _) hB i i

private lemma hasDerivAt_trForm_wedgeMat_split {k l : ℕ}
    (A : ℝ → MatrixDiffForm E m k) (B : ℝ → MatrixDiffForm E m l)
    (D₁ D₂ : E [⋀^Fin (k + l)]→L[ℝ] ℝ) (t : ℝ) (x : E)
    (hA : ∃ A' : MatrixDiffForm E m k, ∀ i r, HasDerivAt (fun s ↦ A s i r x) (A' i r x) t)
    (hB : ∃ B' : MatrixDiffForm E m l, ∀ r i, HasDerivAt (fun s ↦ B s r i x) (B' r i x) t)
    (hd1 : HasDerivAt (fun s ↦ trForm (wedgeMat (A s) (B t)) x) D₁ t)
    (hd2 : HasDerivAt (fun s ↦ trForm (wedgeMat (A t) (B s)) x) D₂ t) :
    HasDerivAt (fun s ↦ trForm (wedgeMat (A s) (B s)) x) (D₁ + D₂) t := by
  rcases hA with ⟨A', hA'⟩; rcases hB with ⟨B', hB'⟩
  have hAB : HasDerivAt (fun s ↦ trForm (wedgeMat (A s) (B s)) x)
      (trForm (wedgeMat A' (B t)) x + trForm (wedgeMat (A t) B') x) t := by
    simpa only [trForm_apply, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        hasDerivAt_wedgeMat_curve A B A' B' t x hA' hB' i i
  rwa [(hasDerivAt_trForm_wedgeMat_left A (B t) A' t x hA').unique hd1,
    (hasDerivAt_trForm_wedgeMat_right (A t) B B' t x hB').unique hd2] at hAB

private theorem hasDerivAt_trForm_wedgePowCurve (G₀ G₁ G₂ : MatrixDiffForm E m 2)
    (t : ℝ) (x : E) (n : ℕ) :
    let G : ℝ → MatrixDiffForm E m 2 := fun s ↦ G₀ + s • G₁ + (s ^ 2) • G₂
    let G' : ℝ → MatrixDiffForm E m 2 := fun s ↦ G₁ + (2 * s) • G₂
    HasDerivAt (fun s : ℝ ↦ trForm (wedgePowMat (G s) (n + 1)) x)
      (castDiffForm (show 2 + 2 * n = 2 * (n + 1) by omega)
        (((n + 1 : ℝ)) • trForm (wedgeMat (G' t) (wedgePowMat (G t) n))) x) t := by
  intro G G'
  have hG (i j : Fin m) : HasDerivAt (fun s ↦ G s i j x) (G' t i j x) t := by
    convert (((hasDerivAt_const t (G₀ i j x)).add
      ((hasDerivAt_id t).smul_const (G₁ i j x))).add
      ((hasDerivAt_pow 2 t).smul_const (G₂ i j x))) using 1 <;> [ (ext s; simp [G]); simp [G'] ]
  have hGl (p : ℕ) (r i : Fin m) :
      HasDerivAt (fun s ↦ wedgeMat (G s) (wedgePowMat (G t) p) r i x)
        (wedgeMat (G' t) (wedgePowMat (G t) p) r i x) t := by
    simpa only [wedgeMat_zero_right, add_zero] using hasDerivAt_wedgeMat_curve G
      (fun _ ↦ wedgePowMat (G t) p) (G' t) 0 t x hG (fun _ _ ↦ hasDerivAt_const t _) r i
  have hpow (k : ℕ) : ∃ D : MatrixDiffForm E m (2 * k),
      ∀ i j, HasDerivAt (fun s ↦ wedgePowMat (G s) k i j x) (D i j x) t := by
    induction k with
    | zero => exact ⟨0, fun _ _ ↦ by
        simp only [wedgePowMat_zero, Matrix.zero_apply, Pi.zero_apply]; exact hasDerivAt_const t _⟩
    | succ k ih =>
      rcases ih with ⟨D, hD⟩
      exact ⟨wedgeMat D (G t) + wedgeMat (wedgePowMat (G t) k) (G' t), fun i j ↦ by
        simp only [wedgePowMat_succ]; exact hasDerivAt_wedgeMat_curve _ _ D (G' t) t x hD hG i j⟩
  have haux (k p : ℕ) : HasDerivAt
      (fun s : ℝ ↦ trForm (wedgeMat (wedgePowMat (G s) (k + 1)) (wedgePowMat (G t) p)) x)
      (castDiffForm (show 2 + 2 * (p + k) = 2 * (k + 1) + 2 * p by omega)
        (((k + 1 : ℝ)) • trForm (wedgeMat (G' t) (wedgePowMat (G t) (p + k)))) x) t := by
    induction k generalizing p with
    | zero =>
      change HasDerivAt (fun s ↦ trForm (wedgeMat (wedgePowMat (G s) 1) (wedgePowMat (G t) p)) x)
        (castDiffForm rfl ((((0 : ℕ) : ℝ) + 1) •
          trForm (wedgeMat (G' t) (wedgePowMat (G t) p))) x) t
      simpa only [wedgePowMat_one, Nat.cast_zero, zero_add, Pi.smul_apply, one_smul,
        castDiffForm_rfl] using
          hasDerivAt_trForm_wedgeMat_left G (wedgePowMat (G t) p) (G' t) t x hG
    | succ k ih =>
      have hrew :
          (fun s : ℝ ↦ trForm (wedgeMat (wedgePowMat (G s) (k + 2)) (wedgePowMat (G t) p)) x) =
          fun s : ℝ ↦ castDiffForm (Nat.add_assoc (2 * (k + 1)) 2 (2 * p)).symm
            (trForm (wedgeMat (wedgePowMat (G s) (k + 1))
              (wedgeMat (G s) (wedgePowMat (G t) p)))) x := by
        funext s; rw [wedgePowMat_succ, wedgeMat_assoc, ← castDiffForm_trForm]
      rw [hrew]
      have hd1 : HasDerivAt (fun s ↦ trForm (wedgeMat (wedgePowMat (G s) (k + 1))
          (wedgeMat (G t) (wedgePowMat (G t) p))) x)
          (castDiffForm (show 2 + 2 * (p + 1 + k) = 2 * (k + 1) + (2 + 2 * p) by omega)
            (((k + 1 : ℝ)) • trForm (wedgeMat (G' t) (wedgePowMat (G t) (p + 1 + k)))) x) t := by
        have hB : wedgeMat (G t) (wedgePowMat (G t) p) =
            castMatrixForm (by omega) (wedgePowMat (G t) (p + 1)) := by
          rw [wedgePowMat_succ_left (G t) p, castMatrixForm_trans, castMatrixForm_rfl]
        have hfn1 : (fun s ↦ trForm (wedgeMat (wedgePowMat (G s) (k + 1))
              (wedgeMat (G t) (wedgePowMat (G t) p))) x) = fun s ↦ castDiffForm
              (show 2 * (k + 1) + 2 * (p + 1) = 2 * (k + 1) + (2 + 2 * p) by omega)
              (trForm (wedgeMat (wedgePowMat (G s) (k + 1)) (wedgePowMat (G t) (p + 1)))) x := by
          funext s; rw [hB, wedgeMat_castMatrixForm_right, ← castDiffForm_trForm]
        rw [hfn1]
        convert hasDerivAt_castDiffForm
          (show 2 * (k + 1) + 2 * (p + 1) = 2 * (k + 1) + (2 + 2 * p) by omega) (ih (p + 1)) using 1
        ext v; simp only [castDiffForm_apply, ContinuousAlternatingMap.smul_apply, Pi.smul_apply]
        congr 2
      have hd2 := hasDerivAt_trForm_wedgeMat_right (wedgePowMat (G t) (k + 1)) _ _ t x (hGl p)
      convert hasDerivAt_castDiffForm (Nat.add_assoc (2 * (k + 1)) 2 (2 * p)).symm
        (hasDerivAt_trForm_wedgeMat_split _ _ _ _ t x (hpow (k + 1))
          ⟨wedgeMat (G' t) (wedgePowMat (G t) p), hGl p⟩ hd1 hd2) using 1
      ext v
      simp only [castDiffForm_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, Pi.smul_apply]
      have hcyc : trForm (wedgeMat (wedgePowMat (G t) (k + 1))
          (wedgeMat (G' t) (wedgePowMat (G t) p))) x (v ∘ Fin.cast (by omega)) =
          trForm (wedgeMat (G' t) (wedgePowMat (G t) (p + (k + 1)))) x
            (v ∘ Fin.cast (by omega)) := by
        rw [trForm_wedgeMat_comm (wedgePowMat (G t) (k + 1)) _ x _,
          (by rw [Even.neg_pow ⟨(k + 1) * (2 + 2 * p), by ring⟩ (1 : ℝ), one_pow] :
            (-1 : ℝ) ^ (2 * (k + 1) * (2 + 2 * p)) = 1),
          one_smul, trForm_wedgeMat_assoc, wedgeMat_wedgePowMat (G t) (k + 1) p,
          wedgePowMat_cast (G t) (show k + 1 + p = p + (k + 1) by omega),
          castMatrixForm_trans, wedgeMat_castMatrixForm_right, ← castDiffForm_trForm,
          castDiffForm_apply]; congr 1
      have hc1 (w : Fin (2 + 2 * (p + 1 + k)) → E) :
          trForm (wedgeMat (G' t) (wedgePowMat (G t) (p + 1 + k))) x w =
          trForm (wedgeMat (G' t) (wedgePowMat (G t) (p + (k + 1)))) x
            (w ∘ Fin.cast (by omega)) := by
        rw [wedgePowMat_cast (G t) (show p + 1 + k = p + (k + 1) by omega),
          wedgeMat_castMatrixForm_right, ← castDiffForm_trForm, castDiffForm_apply]
      rw [hc1, hcyc]
      have hcomp : (((v ∘ Fin.cast (Nat.add_assoc (2 * (k + 1)) 2 (2 * p)).symm) ∘
          Fin.cast (show 2 + 2 * (p + 1 + k) = 2 * (k + 1) + (2 + 2 * p) by omega)) ∘
            Fin.cast (show 2 + 2 * (p + (k + 1)) = 2 + 2 * (p + 1 + k) by omega)) =
          v ∘ Fin.cast (show 2 + 2 * (p + (k + 1)) = 2 * (k + 1 + 1) + 2 * p by omega) := rfl
      rw [hcomp]; push_cast; ring
  have h0 := haux n 0; simp only [wedgePowMat_zero, wedgeMat_oneMat] at h0
  convert h0 using 1; ext v
  simp only [castDiffForm_apply, ContinuousAlternatingMap.smul_apply, Pi.smul_apply]
  rw [wedgePowMat_cast (G t) (show 0 + n = n by omega), wedgeMat_castMatrixForm_right,
    ← castDiffForm_trForm, castDiffForm_apply]; congr 2

/-- General higher-dimensional Chern-Simons transgression theorem (Equation (2.4)):
`\mathrm{d}CS_{2n+1}(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{F}(\boldsymbol{A})^{\wedge (n+1)})`
for every smooth connection `1`-form `\boldsymbol{A}` and every `n \ge 0`. -/
theorem extDeriv_chernSimonsForm {A : MatrixDiffForm E m 1} (hA : IsSmoothMatrixForm A) (n : ℕ) :
    extDeriv (chernSimonsForm n A) = trForm (wedgePowMat (curvatureForm A) (n + 1)) := by
  ext x
  obtain ⟨hcomm, hint_ed⟩ := extDeriv_chernSimonsForm_commute_integral hA n x
  have hsmul : extDeriv (chernSimonsForm n A) x = ((n + 1 : ℝ)) • extDeriv
      (fun y ↦ ∫ lam in (0 : ℝ)..1, castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) y) x := by
    rw [chernSimonsForm_def]; exact extDeriv_smul ((n + 1 : ℝ)) _
  rw [hsmul, hcomm]
  have hfun_eq : (fun lam : ℝ ↦ extDeriv (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)))) x) =
      fun lam : ℝ ↦ castDiffForm (show 1 + 1 + 2 * n = 2 * n + 1 + 1 by omega)
        (trForm (wedgeMat (dMat A + (2 * lam) • wedgeMat A A)
          (wedgePowMat (deformedCurvature A lam) n))) x :=
    funext fun lam ↦ by rw [extDeriv_trForm_integrand hA lam n]
  rw [hfun_eq] at hint_ed ⊢; rw [← intervalIntegral.integral_smul]
  have hderiv : ∀ lam ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ trForm (wedgePowMat (deformedCurvature A s) (n + 1)) x)
        (((n + 1 : ℝ)) • castDiffForm (show 1 + 1 + 2 * n = 2 * n + 1 + 1 by omega)
          (trForm (wedgeMat (dMat A + (2 * lam) • wedgeMat A A)
            (wedgePowMat (deformedCurvature A lam) n))) x) lam := fun lam _ ↦ by
    have hd := hasDerivAt_trForm_wedgePowCurve 0 (dMat A) (wedgeMat A A) lam x n; dsimp only at hd
    have hcurve : (fun s : ℝ ↦ trForm (wedgePowMat (deformedCurvature A s) (n + 1)) x) =
        fun s : ℝ ↦ trForm (wedgePowMat (0 + s • dMat A + (s ^ 2) • wedgeMat A A) (n + 1)) x := by
      ext s; simp [deformedCurvature_def]
    rw [hcurve]; convert hd using 1; ext v
    rw [(by simp [deformedCurvature_def] :
      0 + lam • dMat A + (lam ^ 2) • wedgeMat A A = deformedCurvature A lam)]
    simp only [castDiffForm_apply, ContinuousAlternatingMap.smul_apply, Pi.smul_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_ed.smul ((n + 1 : ℝ)))]
  simp only [deformedCurvature_one, deformedCurvature_zero, wedgePowMat_succ,
    wedgeMat_zero_right, trForm_zero, Pi.zero_apply, sub_zero]

/-- Corollary in dimension `3` (`\eqref{eq:CS3}`):
`\mathrm{d}CS_3(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{F}(\boldsymbol{A})^{\wedge 2})`. -/
theorem extDeriv_chernSimonsForm_one {A : MatrixDiffForm E m 1} (hA : IsSmoothMatrixForm A) :
    extDeriv (chernSimonsForm 1 A) = trForm (wedgeMat (curvatureForm A) (curvatureForm A)) := by
  rw [extDeriv_chernSimonsForm hA 1, wedgePowMat_succ, wedgePowMat_one]

/-- Corollary in dimension `5` (`\eqref{eq:CS5}`):
`\mathrm{d}CS_5(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{F}(\boldsymbol{A})^{\wedge 3})`. -/
theorem extDeriv_chernSimonsForm_two {A : MatrixDiffForm E m 1} (hA : IsSmoothMatrixForm A) :
    extDeriv (chernSimonsForm 2 A) =
      trForm (wedgeMat (wedgeMat (curvatureForm A) (curvatureForm A)) (curvatureForm A)) := by
  rw [extDeriv_chernSimonsForm hA 2, wedgePowMat_succ, wedgePowMat_succ, wedgePowMat_one]

/-- First variation of `\mathrm{d}CS_{2n+1}(\boldsymbol{A})` along `\boldsymbol{A} + t\delta
\boldsymbol{A}`: `\delta\mathrm{d}CS_{2n+1} = (n + 1)\mathrm{Tr}(\boldsymbol{F}^{\wedge n} \wedge
\delta\boldsymbol{F})`. -/
theorem variation_extDeriv_chernSimonsForm {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (n : ℕ) (x : E) :
    HasDerivAt (fun t : ℝ ↦ extDeriv (chernSimonsForm n (A + t • δA)) x)
      (castDiffForm (show 2 * n + 2 = 2 * n + 1 + 1 by omega) (((n + 1 : ℝ)) •
        trForm (wedgeMat (wedgePowMat (curvatureForm A) n) (variationCurvature A δA))) x) 0 := by
  have hfun : (fun t : ℝ ↦ extDeriv (chernSimonsForm n (A + t • δA)) x) = fun t : ℝ ↦
      trForm (wedgePowMat (curvatureForm A + t • variationCurvature A δA +
        (t ^ 2) • wedgeMat δA δA) (n + 1)) x := by
    ext t; rw [extDeriv_chernSimonsForm (hA.add (hδA.smul t)) n, curvatureForm_add_smul hA hδA]
  rw [hfun]
  have hd := hasDerivAt_trForm_wedgePowCurve
    (curvatureForm A) (variationCurvature A δA) (wedgeMat δA δA) 0 x n
  simp only [zero_smul, zero_pow two_ne_zero, add_zero, mul_zero] at hd
  convert hd using 1; ext v
  simp only [castDiffForm_apply, ContinuousAlternatingMap.smul_apply, Pi.smul_apply]
  rw [trForm_wedgeMat_comm (variationCurvature A δA) (wedgePowMat (curvatureForm A) n) x _,
    (by rw [Even.neg_pow ⟨2 * n, by ring⟩ (1 : ℝ), one_pow] : (-1 : ℝ) ^ (2 * (2 * n)) = 1),
    one_smul]; congr 2

/-- For `n \ge 1`, the first variation of `\mathrm{d}CS_{2n+1}(\boldsymbol{A})` vanishes whenever
the curvature `\boldsymbol{F}(\boldsymbol{A})` vanishes. -/
theorem variation_extDeriv_chernSimonsForm_eq_zero {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (hF : curvatureForm A = 0)
    (n : ℕ) (hn : 1 ≤ n) (x : E) :
    HasDerivAt (fun t : ℝ ↦ extDeriv (chernSimonsForm n (A + t • δA)) x) 0 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  simpa [hF] using variation_extDeriv_chernSimonsForm hA hδA (k + 1) x

end ChernSimonsForms

section ActionAndVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The higher-dimensional Chern-Simons action (`\eqref{eq:CSaction}`,
`\mathcal{A}^{CS}_{2n+1} = \int_c CS_{2n+1}(\boldsymbol{A})`) evaluated over a smooth singular
`(2n + 1)`-chain `c` in `E`. -/
noncomputable def chernSimonsAction (n : ℕ) (A : MatrixDiffForm E m 1)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, E) E (2 * n + 1) →₀ ℝ) : ℝ :=
  TauCeti.chainIntegral c (chernSimonsForm n A)

theorem chernSimonsAction_def (n : ℕ) (A : MatrixDiffForm E m 1)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, E) E (2 * n + 1) →₀ ℝ) :
    chernSimonsAction n A c = TauCeti.chainIntegral c (chernSimonsForm n A) := by rfl

@[simp] theorem chernSimonsAction_zero_chain (n : ℕ) (A : MatrixDiffForm E m 1) :
    chernSimonsAction n A 0 = 0 := TauCeti.chainIntegral_zero (I := 𝓘(ℝ, E)) (chernSimonsForm n A)

@[simp] theorem chernSimonsAction_add_chain (n : ℕ) (A : MatrixDiffForm E m 1)
    (c₁ c₂ : TauCeti.SmoothSimplex 𝓘(ℝ, E) E (2 * n + 1) →₀ ℝ) :
    chernSimonsAction n A (c₁ + c₂) = chernSimonsAction n A c₁ + chernSimonsAction n A c₂ :=
  TauCeti.chainIntegral_add (I := 𝓘(ℝ, E)) c₁ c₂ (chernSimonsForm n A)

@[simp] theorem chernSimonsAction_smul_chain (n : ℕ) (A : MatrixDiffForm E m 1)
    (r : ℝ) (c : TauCeti.SmoothSimplex 𝓘(ℝ, E) E (2 * n + 1) →₀ ℝ) :
    chernSimonsAction n A (r • c) = r • chernSimonsAction n A c :=
  TauCeti.chainIntegral_smul (I := 𝓘(ℝ, E)) r c (chernSimonsForm n A)

private lemma chernSimonsForm_one_add_smul {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (t : ℝ) :
    chernSimonsForm 1 (A + t • δA) = chernSimonsForm 1 A +
      t • (((2 : ℝ)) • trForm (wedgeMat δA (curvatureForm A)) - extDeriv (trForm (wedgeMat A δA))) +
      (t ^ 2) • trForm (wedgeMat δA (dMat δA) + ((2 : ℝ) / 3) •
        (wedgeMat A (wedgeMat δA δA) + wedgeMat δA (wedgeMat A δA) + wedgeMat δA (wedgeMat δA A))) +
      (t ^ 3) • (((2 : ℝ) / 3) • trForm (wedgeMat δA (wedgeMat δA δA))) := by
  have hlin : trForm (wedgeMat A (dMat δA) + wedgeMat δA (dMat A) + ((2 : ℝ) / 3) •
      (wedgeMat A (wedgeMat A δA) + wedgeMat A (wedgeMat δA A) + wedgeMat δA (wedgeMat A A))) =
      ((2 : ℝ)) • trForm (wedgeMat δA (curvatureForm A)) - extDeriv (trForm (wedgeMat A δA)) := by
    rw [extDeriv_trForm (hA.wedgeMat hδA), dMat_wedgeMat hA hδA]; ext x v
    have hc1 : trForm (wedgeMat (dMat A) δA) x v = trForm (wedgeMat δA (dMat A)) x v := by
      rw [trForm_wedgeMat_comm (dMat A) δA x v]; norm_num
    have hc2 : trForm (wedgeMat A (wedgeMat δA A)) x v =
        trForm (wedgeMat δA (wedgeMat A A)) x v := by
      rw [trForm_wedgeMat_comm A (wedgeMat δA A) x v, trForm_wedgeMat_assoc δA A A]; norm_num
    have hc3 : trForm (wedgeMat A (wedgeMat A δA)) x v =
        trForm (wedgeMat δA (wedgeMat A A)) x v :=
      (trForm_wedgeMat_assoc A A δA x v).symm.trans
        (by rw [trForm_wedgeMat_comm (wedgeMat A A) δA x v]; norm_num)
    simp only [castMatrixForm_rfl, pow_one, neg_one_smul, ← sub_eq_add_neg, curvatureForm_def,
      wedgeMat_add_right, trForm_add, trForm_sub, trForm_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, hc1, hc2, hc3]; ring
  rw [chernSimonsForm_one (A + t • δA), chernSimonsForm_one A, ← hlin,
    dMat_add hA (hδA.smul t), dMat_smul]; ext x v
  simp only [wedgeMat_add_left, wedgeMat_add_right, wedgeMat_smul_left, wedgeMat_smul_right,
    trForm_add, trForm_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

private lemma hasDerivAt_cubic_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v₀ v₁ v₂ v₃ : V) :
    HasDerivAt (fun t : ℝ ↦ v₀ + t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃) v₁ 0 := by
  convert (((hasDerivAt_const (0 : ℝ) v₀).add ((hasDerivAt_id (0 : ℝ)).smul_const v₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const v₂)).add
    ((hasDerivAt_pow 3 (0 : ℝ)).smul_const v₃) using 1 <;> [ (ext t; simp); simp ]

/-- Pointwise first variation of the `3`-dimensional Chern-Simons form `CS_3`:
`\delta CS_3(\boldsymbol{A}) = 2\,\mathrm{Tr}(\delta\boldsymbol{A} \wedge \boldsymbol{F}) -`
`\mathrm{d}\,\mathrm{Tr}(\boldsymbol{A} \wedge \delta\boldsymbol{A})`. -/
theorem variation_chernSimonsForm_one {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (x : E) :
    HasDerivAt (fun t : ℝ ↦ chernSimonsForm 1 (A + t • δA) x)
      (((2 : ℝ)) • trForm (wedgeMat δA (curvatureForm A)) x -
        extDeriv (trForm (wedgeMat A δA)) x) 0 := by
  have hfun : (fun t : ℝ ↦ chernSimonsForm 1 (A + t • δA) x) = fun t : ℝ ↦
      chernSimonsForm 1 A x + t • (((2 : ℝ)) • trForm (wedgeMat δA (curvatureForm A)) x -
        extDeriv (trForm (wedgeMat A δA)) x) + (t ^ 2) • trForm (wedgeMat δA (dMat δA) +
          ((2 : ℝ) / 3) • (wedgeMat A (wedgeMat δA δA) + wedgeMat δA (wedgeMat A δA) +
            wedgeMat δA (wedgeMat δA A))) x +
        (t ^ 3) • (((2 : ℝ) / 3) • trForm (wedgeMat δA (wedgeMat δA δA))) x :=
    funext fun t ↦ by rw [chernSimonsForm_one_add_smul hA hδA t]; rfl
  rw [hfun]; exact hasDerivAt_cubic_zero _ _ _ _

/-- First variation of the `3`-dimensional Chern-Simons action `\mathcal{A}^{CS}_3` over an
arbitrary smooth singular `3`-chain `c` in `E`. -/
theorem variation_chernSimonsAction_one {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, E) E 3 →₀ ℝ) :
    HasDerivAt (fun t : ℝ ↦ chernSimonsAction 1 (A + t • δA) c)
      (2 * TauCeti.chainIntegral c (trForm (wedgeMat δA (curvatureForm A))) -
        TauCeti.chainIntegral c (extDeriv (trForm (wedgeMat A δA)))) 0 := by
  let φ₁a := trForm (wedgeMat δA (curvatureForm A))
  let φ₁b := extDeriv (trForm (wedgeMat A δA))
  let Φ₀ := chernSimonsForm 1 A; let Φ₁ := ((2 : ℝ)) • φ₁a - φ₁b
  let Φ₂ := trForm (wedgeMat δA (dMat δA) + ((2 : ℝ) / 3) •
    (wedgeMat A (wedgeMat δA δA) + wedgeMat δA (wedgeMat A δA) + wedgeMat δA (wedgeMat δA A)))
  let Φ₃ := ((2 : ℝ) / 3) • trForm (wedgeMat δA (wedgeMat δA δA))
  have hsm (ψ : E → E [⋀^Fin 3]→L[ℝ] ℝ) (hψ : ContDiff ℝ ∞ ψ) : TauCeti.IsSmoothForm 𝓘(ℝ, E) 0 ψ :=
    TauCeti.isSmoothForm_modelSpace_iff.mpr (hψ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ ∞))
  have hφ₁a : ContDiff ℝ ∞ φ₁a := (hδA.wedgeMat hA.curvatureForm).contDiff_trForm
  have hφ₁b : ContDiff ℝ ∞ φ₁b :=
    TauCeti.contDiff_extDeriv (hA.wedgeMat hδA).contDiff_trForm (by simp)
  have hΦ₀ : ContDiff ℝ ∞ Φ₀ := hA.contDiff_chernSimonsForm 1
  have hΦ₁ : ContDiff ℝ ∞ Φ₁ := (hφ₁a.const_smul (2 : ℝ)).sub hφ₁b
  have hΦ₂ : ContDiff ℝ ∞ Φ₂ := ((hδA.wedgeMat hδA.dMat).add
    ((((hA.wedgeMat (hδA.wedgeMat hδA)).add (hδA.wedgeMat (hA.wedgeMat hδA))).add
      (hδA.wedgeMat (hδA.wedgeMat hA))).smul ((2 : ℝ) / 3))).contDiff_trForm
  have hΦ₃ : ContDiff ℝ ∞ Φ₃ :=
    (hδA.wedgeMat (hδA.wedgeMat hδA)).contDiff_trForm.const_smul ((2 : ℝ) / 3)
  have hadd (α β : E → E [⋀^Fin 3]→L[ℝ] ℝ) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
      TauCeti.chainIntegral c (α + β : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ 3) =
        TauCeti.chainIntegral c α + TauCeti.chainIntegral c β :=
    TauCeti.chainIntegral_add_form c (hsm α hα) (hsm β hβ)
  have hsmul (r : ℝ) (α : E → E [⋀^Fin 3]→L[ℝ] ℝ) :
      TauCeti.chainIntegral c (r • α : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ 3) =
        r • TauCeti.chainIntegral c α := TauCeti.chainIntegral_smul_form c r α
  have hfun : (fun t : ℝ ↦ chernSimonsAction 1 (A + t • δA) c) = fun t : ℝ ↦
      TauCeti.chainIntegral c Φ₀ + t • TauCeti.chainIntegral c Φ₁ +
        (t ^ 2) • TauCeti.chainIntegral c Φ₂ + (t ^ 3) • TauCeti.chainIntegral c Φ₃ := by
    funext t; rw [chernSimonsAction_def, chernSimonsForm_one_add_smul hA hδA t]
    exact (hadd _ _ ((hΦ₀.add (hΦ₁.const_smul t)).add (hΦ₂.const_smul (t ^ 2)))
      (hΦ₃.const_smul (t ^ 3))).trans (congrArg₂ (· + ·)
        ((hadd _ _ (hΦ₀.add (hΦ₁.const_smul t)) (hΦ₂.const_smul (t ^ 2))).trans
          (congrArg₂ (· + ·) ((hadd _ _ hΦ₀ (hΦ₁.const_smul t)).trans
            (congrArg (TauCeti.chainIntegral c Φ₀ + ·) (hsmul t Φ₁))) (hsmul (t ^ 2) Φ₂)))
        (hsmul (t ^ 3) Φ₃))
  have hlin_int : TauCeti.chainIntegral c Φ₁ =
      2 * TauCeti.chainIntegral c φ₁a - TauCeti.chainIntegral c φ₁b := by
    simpa only [smul_eq_mul, neg_one_mul, ← sub_eq_add_neg] using
      (congrArg (TauCeti.chainIntegral c)
        (by simp [Φ₁, sub_eq_add_neg] : Φ₁ = ((2 : ℝ)) • φ₁a + (-1 : ℝ) • φ₁b)).trans
        ((hadd _ _ (hφ₁a.const_smul (2 : ℝ)) (hφ₁b.const_smul (-1 : ℝ))).trans
          (congrArg₂ (· + ·) (hsmul 2 φ₁a) (hsmul (-1) φ₁b)))
  rw [hfun, ← hlin_int]; exact hasDerivAt_cubic_zero _ _ _ _

end ActionAndVariation

/-- Over any closed smooth singular `3`-cycle `c'` (`\partial c' = 0`), Stokes' theorem kills the
exact boundary term `\mathrm{d}\,\mathrm{Tr}(\boldsymbol{A}\wedge\delta\boldsymbol{A})` in the first
variation of `CS_3`, leaving `2\int_{c'} \mathrm{Tr}(\delta\boldsymbol{A}\wedge\boldsymbol{F})`. -/
theorem variation_chernSimonsIntegration_one_of_cycle {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA)
    {c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 3}
    (hc' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d 3 2).hom c' = 0) :
    HasDerivAt
      (fun t : ℝ ↦ (TauCeti.integrationCochain (chernSimonsForm 1 (A + t • δA))).hom c')
      (2 * (TauCeti.integrationCochain (trForm (wedgeMat δA (curvatureForm A)))).hom c') 0 := by
  let c := (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).chainsLinearEquivFinsupp ℝ 3 c'
  have hcoch (φ : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ 3) :
      (TauCeti.integrationCochain φ).hom c' = TauCeti.chainIntegral c φ :=
    TauCeti.integrationCochain_apply φ c'
  let ψ : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ 2 := trForm (wedgeMat A δA)
  have hψ : TauCeti.IsSmoothForm 𝓘(ℝ, E) 1 ψ :=
    TauCeti.isSmoothForm_modelSpace_iff.mpr (((hA.wedgeMat hδA).contDiff_trForm).of_le (by simp))
  have hmext : (extDeriv (trForm (wedgeMat A δA)) : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ 3) =
      TauCeti.mextDeriv (I := 𝓘(ℝ, E)) ψ := funext fun x ↦ (TauCeti.mextDeriv_eq_extDeriv ψ x).symm
  have hstokes : TauCeti.chainIntegral c (extDeriv (trForm (wedgeMat A δA))) = 0 :=
    (hcoch (extDeriv (trForm (wedgeMat A δA)))).symm.trans ((congrArg
      (fun (η : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ 3) ↦ (TauCeti.integrationCochain η).hom c')
      hmext).trans (TauCeti.integrationCochain_mextDeriv_apply_eq_zero hψ hc'))
  have hfun : (fun t : ℝ ↦ (TauCeti.integrationCochain (chernSimonsForm 1 (A + t • δA))).hom c') =
      fun t : ℝ ↦ chernSimonsAction 1 (A + t • δA) c := funext fun t ↦
    (hcoch (chernSimonsForm 1 (A + t • δA))).trans (chernSimonsAction_def 1 (A + t • δA) c).symm
  have hder : 2 * TauCeti.chainIntegral c (trForm (wedgeMat δA (curvatureForm A))) -
      TauCeti.chainIntegral c (extDeriv (trForm (wedgeMat A δA))) =
      2 * (TauCeti.integrationCochain (trForm (wedgeMat δA (curvatureForm A)))).hom c' := by
    rw [hstokes, sub_zero]
    exact congrArg (2 * ·) (hcoch (trForm (wedgeMat δA (curvatureForm A)))).symm
  exact hfun ▸ hder ▸ variation_chernSimonsAction_one hA hδA c

end Papers.arxiv_2305_03182
