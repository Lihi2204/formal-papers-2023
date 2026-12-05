module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, Alessandro Borghi,
   "Match-based solution of general parametric eigenvalue problems", arXiv:2308.05335,
   https://arxiv.org/abs/2308.05335, DOI: https://doi.org/10.1016/j.jcp.2024.113384. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05335.EigenvalueMatching
public import Papers.arxiv_2308_05335.MigrationAndGrid
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Bifurcation Handling, Implicit Polynomial Proxies, and Bifurcation Flagging

Formalization of Section 4 from Davide Pradovera and Alessandro Borghi,
*"Match-based solution of general parametric eigenvalue problems"*
(`arXiv:2308.05335`, `ex_article.tex`).

All definitions and theorems are established in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Regular crossings vs. defective bifurcations**:
  `Papers.arxiv_2308_05335.regularCrossingMatrix`,
  `Papers.arxiv_2308_05335.regularCrossingMatrix_det`,
  `Papers.arxiv_2308_05335.regularCrossing_smooth_eigenvalues`,
  `Papers.arxiv_2308_05335.smallBifurcationMatrix`,
  `Papers.arxiv_2308_05335.smallBifurcationMatrix_det`,
  `Papers.arxiv_2308_05335.smallBifurcationMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2308_05335.smallBifurcationMatrix_eigenvectors_linearDependent`,
  `Papers.arxiv_2308_05335.no_differentiable_sqrt_branch`,
  `Papers.arxiv_2308_05335.smallBifurcationMatrix_no_differentiable_branch`.
- **Implicit polynomial representations**:
  `Papers.arxiv_2308_05335.rootMonicPoly`,
  `Papers.arxiv_2308_05335.implicitBifurcationPoly`,
  `Papers.arxiv_2308_05335.implicitBifurcationPoly_exact_smallBifurcation`,
  `Papers.arxiv_2308_05335.globalImplicitPoly`.
- **Bifurcation criterion, asymptotic star proposition, and Algorithm 1**:
  `Papers.arxiv_2308_05335.minPairLoss`,
  `Papers.arxiv_2308_05335.secondBestPairLoss`,
  `Papers.arxiv_2308_05335.passesBifurcationCriterion`,
  `Papers.arxiv_2308_05335.passesBifurcationCriterion_two_le`,
  `Papers.arxiv_2308_05335.star_bifurcation_passes_criterion`,
  `Papers.arxiv_2308_05335.smallBifurcation_passes_criterion`,
  `Papers.arxiv_2308_05335.prohibitEntry`,
  `Papers.arxiv_2308_05335.extendedPairLoss`,
  `Papers.arxiv_2308_05335.prohibitedMatchLoss`,
  `Papers.arxiv_2308_05335.IsOptimalProhibitedMatch`,
  `Papers.arxiv_2308_05335.algoBifurcationFlaggedPairs`,
  `Papers.arxiv_2308_05335.exists_flagged_pair_of_passesBifurcationCriterion`,
  `Papers.arxiv_2308_05335.passesBifurcationCriterion_of_flagged_nonempty`,
  `Papers.arxiv_2308_05335.algoBifurcationFlaggedPairs_nonempty_iff`,
  `Papers.arxiv_2308_05335.prohibitUnbalancedEntry`,
  `Papers.arxiv_2308_05335.extendedUnbalancedPairLoss`,
  `Papers.arxiv_2308_05335.IsOptimalProhibitedUnbalancedMatch`,
  `Papers.arxiv_2308_05335.unbalancedAlgoFlaggedPairs`,
  `Papers.arxiv_2308_05335.unbalancedAlgoFlaggedPairs_eq_algoBifurcationFlaggedPairs`,
  `Papers.arxiv_2308_05335.unmatched_left_notMem_unbalancedAlgoFlaggedPairs`,
  `Papers.arxiv_2308_05335.unmatched_right_notMem_unbalancedAlgoFlaggedPairs`.

## Source correspondence

Corresponds to `ex_article.tex` (`\label{sec:3}`, lines 255–372):
- `\label{sec:3}`, `\label{eq:smallpnep}`: `regularCrossingMatrix`, `regularCrossingMatrix_det`,
  `regularCrossing_smooth_eigenvalues`, `smallBifurcationMatrix`, `smallBifurcationMatrix_det`,
  `smallBifurcationMatrix_mulVec_eq_zero_iff`,
  `smallBifurcationMatrix_eigenvectors_linearDependent`,
  `no_differentiable_sqrt_branch`, `smallBifurcationMatrix_no_differentiable_branch`.
- `\label{sec:3:0}`, `\label{rem:fullimplicit}`: `rootMonicPoly`,
  `implicitBifurcationPoly`, `implicitBifurcationPoly_exact_smallBifurcation`, `globalImplicitPoly`.
- `\label{sec:3:1}`, Proposition (`ex_article.tex:335-343`), and
  `\label{rem:unbalancedbifurcation}`:
  `minPairLoss`, `secondBestPairLoss`, `passesBifurcationCriterion`,
  `passesBifurcationCriterion_two_le`, `star_bifurcation_passes_criterion`,
  `smallBifurcation_passes_criterion`, `prohibitEntry`, `extendedPairLoss`,
  `prohibitedMatchLoss`, `IsOptimalProhibitedMatch`, `algoBifurcationFlaggedPairs`,
  `exists_flagged_pair_of_passesBifurcationCriterion`,
  `passesBifurcationCriterion_of_flagged_nonempty`, `algoBifurcationFlaggedPairs_nonempty_iff`,
  `prohibitUnbalancedEntry`, `extendedUnbalancedPairLoss`,
  `IsOptimalProhibitedUnbalancedMatch`, `unbalancedAlgoFlaggedPairs`,
  `unbalancedAlgoFlaggedPairs_eq_algoBifurcationFlaggedPairs`,
  `unmatched_left_notMem_unbalancedAlgoFlaggedPairs`,
  `unmatched_right_notMem_unbalancedAlgoFlaggedPairs`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05335

open scoped Matrix

/-! ### Regular crossings vs. defective bifurcations -/

/-- The `2 × 2` parametric matrix pencil `diag(lam, lam - p)` exhibiting a regular eigenvalue
crossing at `p = 0`. -/
def regularCrossingMatrix (lam : ℂ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then lam
    else if i = 1 ∧ j = 1 then lam - (p : ℂ)
    else 0

lemma regularCrossingMatrix_def (lam : ℂ) (p : ℝ) :
    regularCrossingMatrix lam p = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then lam
      else if i = 1 ∧ j = 1 then lam - (p : ℂ)
      else 0 := rfl

@[simp, grind =]
lemma regularCrossingMatrix_apply (lam : ℂ) (p : ℝ) (i j : Fin 2) :
    regularCrossingMatrix lam p i j =
      if i = 0 ∧ j = 0 then lam
      else if i = 1 ∧ j = 1 then lam - (p : ℂ)
      else 0 := rfl

/-- The characteristic polynomial of `regularCrossingMatrix lam p` is `lam * (lam - p)`. -/
theorem regularCrossingMatrix_det (lam : ℂ) (p : ℝ) :
    (regularCrossingMatrix lam p).det = lam * (lam - (p : ℂ)) := by
  simp [Matrix.det_fin_two]

/-- The eigenvalues of `regularCrossingMatrix` are parameterized globally by the smooth curves
`p ↦ 0` and `p ↦ (p : ℂ)` through the crossing at `p = 0`. -/
theorem regularCrossing_smooth_eigenvalues :
    (∀ p : ℝ, (regularCrossingMatrix 0 p).det = 0 ∧
      (regularCrossingMatrix (p : ℂ) p).det = 0) ∧
      ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℂ)) ∧
      ContDiff ℝ ⊤ (fun p : ℝ ↦ (p : ℂ)) := by
  refine ⟨fun p ↦ by simp [regularCrossingMatrix_det], contDiff_const, ?_⟩
  exact Complex.ofRealCLM.contDiff

/-- The `2 × 2` parametric matrix pencil `[[lam, p], [1, lam]]` exhibiting an order-2 bifurcation
at `p = 0`. -/
def smallBifurcationMatrix (lam : ℂ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then lam else (p : ℂ))
    else (if j = 0 then 1 else lam)

lemma smallBifurcationMatrix_def (lam : ℂ) (p : ℝ) :
    smallBifurcationMatrix lam p = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then lam else (p : ℂ))
      else (if j = 0 then 1 else lam) := rfl

@[simp, grind =]
lemma smallBifurcationMatrix_apply (lam : ℂ) (p : ℝ) (i j : Fin 2) :
    smallBifurcationMatrix lam p i j =
      if i = 0 then (if j = 0 then lam else (p : ℂ))
      else (if j = 0 then 1 else lam) := rfl

/-- The characteristic polynomial of `smallBifurcationMatrix lam p` is `lam ^ 2 - p`. -/
theorem smallBifurcationMatrix_det (lam : ℂ) (p : ℝ) :
    (smallBifurcationMatrix lam p).det = lam ^ 2 - (p : ℂ) := by
  simp [Matrix.det_fin_two]; ring

/-- At `p = 0`, the unique eigenvalue `lam = 0` of `smallBifurcationMatrix` is defective:
the nullspace consists solely of vectors with `x 0 = 0`. -/
theorem smallBifurcationMatrix_mulVec_eq_zero_iff (x : Fin 2 → ℂ) :
    smallBifurcationMatrix 0 0 *ᵥ x = 0 ↔ x 0 = 0 := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smallBifurcationMatrix_apply, Pi.zero_apply, Fin.forall_fin_two]
  simp

/-- Any two eigenvectors of `smallBifurcationMatrix 0 0` are linearly dependent. -/
theorem smallBifurcationMatrix_eigenvectors_linearDependent {x y : Fin 2 → ℂ}
    (hx : smallBifurcationMatrix 0 0 *ᵥ x = 0) (hy : smallBifurcationMatrix 0 0 *ᵥ y = 0) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0 := by
  rw [smallBifurcationMatrix_mulVec_eq_zero_iff] at hx hy
  by_cases h : y 1 ≠ 0 ∨ x 1 ≠ 0
  · refine ⟨y 1, -x 1, by simp [h], funext fun i ↦ ?_⟩
    fin_cases i
    · simp [hx, hy]
    · simp; ring
  · push Not at h
    refine ⟨1, 0, Or.inl one_ne_zero, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hx, h.2]

/-- There is no complex-valued function `f : ℝ → ℂ` satisfying `(f p) ^ 2 = (p : ℂ)` for all
`p : ℝ` that is differentiable at `p = 0`. -/
theorem no_differentiable_sqrt_branch :
    ¬ ∃ f : ℝ → ℂ, (∀ p : ℝ, (f p) ^ 2 = (p : ℂ)) ∧ DifferentiableAt ℝ f 0 := by
  rintro ⟨f, hsq, hf⟩
  have hf0 : f 0 = 0 := by
    have h0 := hsq 0
    simp only [Complex.ofReal_zero, sq_eq_zero_iff] at h0
    exact h0
  have hd1 : HasDerivAt (fun p : ℝ ↦ (f p) ^ 2) 0 0 := by
    have hm := hf.hasDerivAt.mul hf.hasDerivAt
    simp only [Pi.mul_def, hf0, mul_zero, zero_mul, add_zero] at hm
    simpa [sq] using hm
  have hd2 : HasDerivAt (fun p : ℝ ↦ (f p) ^ 2) 1 0 := by
    have heq : (fun p : ℝ ↦ (f p) ^ 2) = fun p : ℝ ↦ (p : ℂ) := funext hsq
    rw [heq]
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  exact zero_ne_one (hd1.unique hd2)

/-- No eigenvalue branch of `smallBifurcationMatrix` can be differentiable at `p = 0`. -/
theorem smallBifurcationMatrix_no_differentiable_branch :
    ¬ ∃ f : ℝ → ℂ, (∀ p : ℝ, (smallBifurcationMatrix (f p) p).det = 0) ∧
      DifferentiableAt ℝ f 0 := by
  refine fun ⟨f, hdet, hf⟩ ↦ no_differentiable_sqrt_branch ⟨f, fun p ↦ ?_, hf⟩
  have h := hdet p
  rwa [smallBifurcationMatrix_det, sub_eq_zero] at h

/-! ### Implicit polynomial representation of bifurcating eigenvalues -/

/-- Monic polynomial `∏ i : Fin M, (X - C (lam i))` whose roots are the eigenvalues `lam`. -/
def rootMonicPoly {M : ℕ} (lam : Fin M → ℂ) : Polynomial ℂ :=
  ∏ i : Fin M, (Polynomial.X - Polynomial.C (lam i))

lemma rootMonicPoly_def {M : ℕ} (lam : Fin M → ℂ) :
    rootMonicPoly lam = ∏ i : Fin M, (Polynomial.X - Polynomial.C (lam i)) := rfl

@[simp, grind =]
lemma rootMonicPoly_apply {M : ℕ} (lam : Fin M → ℂ) :
    rootMonicPoly lam = ∏ i : Fin M, (Polynomial.X - Polynomial.C (lam i)) := rfl

/-- Evaluation of `rootMonicPoly lam` at `z : ℂ`. -/
theorem rootMonicPoly_eval {M : ℕ} (lam : Fin M → ℂ) (z : ℂ) :
    (rootMonicPoly lam).eval z = ∏ i : Fin M, (z - lam i) := by
  simp [rootMonicPoly_apply, Polynomial.eval_prod]

/-- `rootMonicPoly lam` is monic for every `M` and `lam`. -/
theorem rootMonicPoly_monic {M : ℕ} (lam : Fin M → ℂ) : (rootMonicPoly lam).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (lam i)

/-- `rootMonicPoly lam` has `natDegree = M`. -/
theorem rootMonicPoly_natDegree {M : ℕ} (lam : Fin M → ℂ) : (rootMonicPoly lam).natDegree = M := by
  rw [rootMonicPoly_apply,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (lam i)]
  simp

/-- `rootMonicPoly` is invariant under permuting the tuple of roots. -/
theorem rootMonicPoly_perm {M : ℕ} (lam : Fin M → ℂ) (σ : Equiv.Perm (Fin M)) :
    rootMonicPoly (lam ∘ σ) = rootMonicPoly lam := by
  simp only [rootMonicPoly_apply, Function.comp_apply]
  exact Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (lam i)

private lemma linearComb_monic_of_sum_eq_one {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (P : ι → Polynomial ℂ) (M : ℕ) (hw : ∑ j ∈ s, w j = 1)
    (hmon : ∀ j ∈ s, (P j).Monic) (hdeg : ∀ j ∈ s, (P j).natDegree = M) :
    (∑ j ∈ s, Polynomial.C (w j) * P j).Monic ∧
      (∑ j ∈ s, Polynomial.C (w j) * P j).natDegree = M := by
  let Q := ∑ j ∈ s, Polynomial.C (w j) * P j
  have hcoeffM : Q.coeff M = 1 := by
    have hsum := map_sum (Polynomial.lcoeff ℂ M) (fun j ↦ Polynomial.C (w j) * P j) s
    change Q.coeff M = ∑ j ∈ s, (Polynomial.C (w j) * P j).coeff M at hsum
    rw [hsum]
    have hterm : ∀ j ∈ s, (Polynomial.C (w j) * P j).coeff M = w j := fun j hj ↦ by
      rw [Polynomial.coeff_C_mul, ← hdeg j hj, (hmon j hj).coeff_natDegree, mul_one]
    rw [Finset.sum_congr rfl hterm, hw]
  have hcoeffGt : ∀ k > M, Q.coeff k = 0 := fun k hk ↦ by
    have hsum := map_sum (Polynomial.lcoeff ℂ k) (fun j ↦ Polynomial.C (w j) * P j) s
    change Q.coeff k = ∑ j ∈ s, (Polynomial.C (w j) * P j).coeff k at hsum
    rw [hsum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg j hj ▸ hk), mul_zero]
  have hdegQ : Q.natDegree = M :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeffGt) (by simp [hcoeffM])
  refine ⟨?_, hdegQ⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegQ, hcoeffM]

/-- Linear polynomial interpolation between `rootMonicPoly lam₁` at `p₁` and
`rootMonicPoly lam₂` at `p₂`. -/
def implicitBifurcationPoly {M : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin M → ℂ) (p : ℝ) : Polynomial ℂ :=
  Polynomial.C (((p - p₂) / (p₁ - p₂) : ℝ) : ℂ) * rootMonicPoly lam₁ +
    Polynomial.C (((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * rootMonicPoly lam₂

lemma implicitBifurcationPoly_def {M : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin M → ℂ) (p : ℝ) :
    implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p =
      Polynomial.C (((p - p₂) / (p₁ - p₂) : ℝ) : ℂ) * rootMonicPoly lam₁ +
        Polynomial.C (((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * rootMonicPoly lam₂ := rfl

@[simp, grind =]
lemma implicitBifurcationPoly_apply {M : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin M → ℂ) (p : ℝ) :
    implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p =
      Polynomial.C (((p - p₂) / (p₁ - p₂) : ℝ) : ℂ) * rootMonicPoly lam₁ +
        Polynomial.C (((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * rootMonicPoly lam₂ := rfl

/-- At `p = p₁` (with `p₁ ≠ p₂`), `implicitBifurcationPoly` recovers `rootMonicPoly lam₁`. -/
theorem implicitBifurcationPoly_at_left {M : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin M → ℂ) :
    implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p₁ = rootMonicPoly lam₁ := by
  simp [implicitBifurcationPoly_apply, div_self (sub_ne_zero.mpr hp)]

/-- At `p = p₂` (with `p₁ ≠ p₂`), `implicitBifurcationPoly` recovers `rootMonicPoly lam₂`. -/
theorem implicitBifurcationPoly_at_right {M : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin M → ℂ) :
    implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p₂ = rootMonicPoly lam₂ := by
  simp [implicitBifurcationPoly_apply, div_self (sub_ne_zero.mpr hp.symm)]

/-- For every `p : ℝ` and `p₁ ≠ p₂`, `implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p` is monic of
degree `M`. -/
theorem implicitBifurcationPoly_monic_and_natDegree {M : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin M → ℂ) (p : ℝ) :
    (implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p).Monic ∧
      (implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p).natDegree = M := by
  let w : Fin 2 → ℂ := ![((p - p₂) / (p₁ - p₂) : ℝ), ((p - p₁) / (p₂ - p₁) : ℝ)]
  let P : Fin 2 → Polynomial ℂ := ![rootMonicPoly lam₁, rootMonicPoly lam₂]
  have hw : ∑ j : Fin 2, w j = 1 := by
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : (p₁ : ℂ) - (p₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp)
    have hne' : (p₂ : ℂ) - (p₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.symm)
    push_cast; field_simp [hne, hne']; ring
  have hsum : implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p =
      ∑ j : Fin 2, Polynomial.C (w j) * P j := by
    simp [implicitBifurcationPoly_apply, Fin.sum_univ_two, w, P]
  rw [hsum]
  refine linearComb_monic_of_sum_eq_one Finset.univ w P M hw ?_ ?_
  · intro j _; fin_cases j <;> exact rootMonicPoly_monic _
  · intro j _; fin_cases j <;> exact rootMonicPoly_natDegree _

theorem implicitBifurcationPoly_monic {M : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin M → ℂ) (p : ℝ) :
    (implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p).Monic :=
  (implicitBifurcationPoly_monic_and_natDegree hp lam₁ lam₂ p).1

theorem implicitBifurcationPoly_natDegree {M : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin M → ℂ) (p : ℝ) :
    (implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p).natDegree = M :=
  (implicitBifurcationPoly_monic_and_natDegree hp lam₁ lam₂ p).2

/-- Since `ℂ` is algebraically closed, `implicitBifurcationPoly` splits over `ℂ` and has
`M` roots counted with multiplicity for every `p : ℝ`. -/
theorem implicitBifurcationPoly_roots_card {M : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin M → ℂ) (p : ℝ) :
    (implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p).roots.card = M := by
  have hsp : Polynomial.Splits (implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p) := IsAlgClosed.splits _
  rw [← hsp.natDegree_eq_card_roots, implicitBifurcationPoly_natDegree hp]

/-- Exactness on `\label{eq:smallpnep}`: when `lam₁` and `lam₂` are the eigenvalue pairs
`±√p₁` and `±√p₂` of `smallBifurcationMatrix` at distinct parameters `p₁ ≠ p₂`,
`implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p` equals the exact characteristic polynomial
`X ^ 2 - C (p : ℂ)` for every `p : ℝ`. -/
theorem implicitBifurcationPoly_exact_smallBifurcation {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin 2 → ℂ)
    (h₁0 : (lam₁ 0) ^ 2 = (p₁ : ℂ)) (h₁1 : lam₁ 1 = -lam₁ 0)
    (h₂0 : (lam₂ 0) ^ 2 = (p₂ : ℂ)) (h₂1 : lam₂ 1 = -lam₂ 0) (p : ℝ) :
    implicitBifurcationPoly p₁ p₂ lam₁ lam₂ p = Polynomial.X ^ 2 - Polynomial.C (p : ℂ) := by
  have hp1 : rootMonicPoly lam₁ = Polynomial.X ^ 2 - Polynomial.C (p₁ : ℂ) := by
    simp only [rootMonicPoly_apply, Fin.prod_univ_two, h₁1, map_neg, sub_neg_eq_add]
    have hC : Polynomial.C (lam₁ 0) ^ 2 = Polynomial.C (p₁ : ℂ) := by
      rw [← map_pow, h₁0]
    calc (Polynomial.X - Polynomial.C (lam₁ 0)) * (Polynomial.X + Polynomial.C (lam₁ 0))
        = Polynomial.X ^ 2 - Polynomial.C (lam₁ 0) ^ 2 := by ring
      _ = Polynomial.X ^ 2 - Polynomial.C (p₁ : ℂ) := by rw [hC]
  have hp2 : rootMonicPoly lam₂ = Polynomial.X ^ 2 - Polynomial.C (p₂ : ℂ) := by
    simp only [rootMonicPoly_apply, Fin.prod_univ_two, h₂1, map_neg, sub_neg_eq_add]
    have hC : Polynomial.C (lam₂ 0) ^ 2 = Polynomial.C (p₂ : ℂ) := by
      rw [← map_pow, h₂0]
    calc (Polynomial.X - Polynomial.C (lam₂ 0)) * (Polynomial.X + Polynomial.C (lam₂ 0))
        = Polynomial.X ^ 2 - Polynomial.C (lam₂ 0) ^ 2 := by ring
      _ = Polynomial.X ^ 2 - Polynomial.C (p₂ : ℂ) := by rw [hC]
  have hne : (p₁ : ℂ) - (p₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp)
  have hne' : (p₂ : ℂ) - (p₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.symm)
  simp only [implicitBifurcationPoly_apply, hp1, hp2]
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_C]
  split_ifs <;> push_cast <;> field_simp [hne, hne'] <;> ring

/-- Global Lagrange-interpolated implicit polynomial representation across `S` collocation
nodes. -/
def globalImplicitPoly {S N : ℕ} (grid : Fin S → ℝ) (lam : Fin S → Fin N → ℂ) (p : ℝ) :
    Polynomial ℂ :=
  ∑ j : Fin S, Polynomial.C (((Lagrange.basis Finset.univ grid j).eval p : ℝ) : ℂ) *
    rootMonicPoly (lam j)

lemma globalImplicitPoly_def {S N : ℕ} (grid : Fin S → ℝ) (lam : Fin S → Fin N → ℂ) (p : ℝ) :
    globalImplicitPoly grid lam p =
      ∑ j : Fin S, Polynomial.C (((Lagrange.basis Finset.univ grid j).eval p : ℝ) : ℂ) *
        rootMonicPoly (lam j) := rfl

@[simp, grind =]
lemma globalImplicitPoly_apply {S N : ℕ} (grid : Fin S → ℝ) (lam : Fin S → Fin N → ℂ) (p : ℝ) :
    globalImplicitPoly grid lam p =
      ∑ j : Fin S, Polynomial.C (((Lagrange.basis Finset.univ grid j).eval p : ℝ) : ℂ) *
        rootMonicPoly (lam j) := rfl

/-- At each strictly monotone collocation node `grid k`, `globalImplicitPoly` equals
`rootMonicPoly (lam k)`. -/
theorem globalImplicitPoly_at_node {S N : ℕ} {grid : Fin S → ℝ} (hgrid : StrictMono grid)
    (lam : Fin S → Fin N → ℂ) (k : Fin S) :
    globalImplicitPoly grid lam (grid k) = rootMonicPoly (lam k) := by
  simp only [globalImplicitPoly_apply]
  rw [Finset.sum_eq_single k]
  · simp [Lagrange.eval_basis_self hgrid.injective.injOn (Finset.mem_univ k)]
  · intro j _ hjk
    simp [Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- For a nonempty strictly monotone grid (`0 < S`), `globalImplicitPoly` is monic of degree `N`
at every `p : ℝ`. -/
theorem globalImplicitPoly_monic_and_natDegree {S N : ℕ} (hS : 0 < S) {grid : Fin S → ℝ}
    (hgrid : StrictMono grid) (lam : Fin S → Fin N → ℂ) (p : ℝ) :
    (globalImplicitPoly grid lam p).Monic ∧
      (globalImplicitPoly grid lam p).natDegree = N := by
  have hne : (Finset.univ : Finset (Fin S)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS)
  have hsum_real : ∑ j : Fin S, (Lagrange.basis Finset.univ grid j).eval p = 1 := by
    have h1 := congrArg (Polynomial.eval p)
      (Lagrange.sum_basis hgrid.injective.injOn hne)
    simpa [Polynomial.eval_finsetSum] using h1
  have hsum : ∑ j : Fin S, (((Lagrange.basis Finset.univ grid j).eval p : ℝ) : ℂ) = 1 := by
    exact_mod_cast hsum_real
  exact linearComb_monic_of_sum_eq_one Finset.univ
    (fun j : Fin S ↦ (((Lagrange.basis Finset.univ grid j).eval p : ℝ) : ℂ))
    (fun j : Fin S ↦ rootMonicPoly (lam j)) N hsum
    (fun j _ ↦ rootMonicPoly_monic (lam j))
    (fun j _ ↦ rootMonicPoly_natDegree (lam j))

theorem globalImplicitPoly_monic {S N : ℕ} (hS : 0 < S) {grid : Fin S → ℝ}
    (hgrid : StrictMono grid) (lam : Fin S → Fin N → ℂ) (p : ℝ) :
    (globalImplicitPoly grid lam p).Monic :=
  (globalImplicitPoly_monic_and_natDegree hS hgrid lam p).1

theorem globalImplicitPoly_natDegree {S N : ℕ} (hS : 0 < S) {grid : Fin S → ℝ}
    (hgrid : StrictMono grid) (lam : Fin S → Fin N → ℂ) (p : ℝ) :
    (globalImplicitPoly grid lam p).natDegree = N :=
  (globalImplicitPoly_monic_and_natDegree hS hgrid lam p).2

/-! ### Bifurcation criterion and asymptotic interleaved-star proposition -/

/-- Minimum pair matching loss over all permutations for a real `N × N` cost matrix `C`. -/
def minPairLoss {N : ℕ} (C : Fin N → Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun τ : Equiv.Perm (Fin N) ↦ matrixPairLoss C 1 τ)

lemma minPairLoss_def {N : ℕ} (C : Fin N → Fin N → ℝ) :
    minPairLoss C = Finset.univ.inf' Finset.univ_nonempty
      (fun τ : Equiv.Perm (Fin N) ↦ matrixPairLoss C 1 τ) := rfl

lemma minPairLoss_le {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ : Equiv.Perm (Fin N)) :
    minPairLoss C ≤ matrixPairLoss C σ τ := by
  have hrew : matrixPairLoss C σ τ = matrixPairLoss C 1 (σ.symm.trans τ) := by
    simpa [Equiv.Perm.mul_def] using (matrixPairLoss_mul_right C σ τ σ⁻¹).symm
  rw [minPairLoss_def, hrew]
  exact Finset.inf'_le _ (Finset.mem_univ _)

theorem exists_isOptimalPairMatch_eq_minPairLoss {N : ℕ} (C : Fin N → Fin N → ℝ) :
    ∃ τ : Equiv.Perm (Fin N), IsOptimalPairMatch C 1 τ ∧
      matrixPairLoss C 1 τ = minPairLoss C := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin N) ↦ matrixPairLoss C 1 τ)
  exact ⟨τ, fun σ' τ' ↦ hτ.symm.trans_le (minPairLoss_le C σ' τ'), hτ.symm⟩

theorem isOptimalPairMatch_iff_eq_minPairLoss {N : ℕ} (C : Fin N → Fin N → ℝ)
    (σ τ : Equiv.Perm (Fin N)) :
    IsOptimalPairMatch C σ τ ↔ matrixPairLoss C σ τ = minPairLoss C := by
  refine ⟨fun h ↦ le_antisymm ?_ (minPairLoss_le C σ τ), fun h σ' τ' ↦ ?_⟩
  · obtain ⟨τ₀, _, h₀⟩ := exists_isOptimalPairMatch_eq_minPairLoss C
    simpa [← h₀] using h 1 τ₀
  · rw [h]; exact minPairLoss_le C σ' τ'

private lemma secondBestPairSet_nonempty {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦ p.1 ≠ p.2)).Nonempty := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨(1, Equiv.swap i₀ i₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro heq
  have := DFunLike.congr_fun heq i₀
  simp [h01] at this

/-- Second-best pair matching loss: for `2 ≤ N`, the infimum over distinct permutations `τ₁ ≠ τ₂`
of `max (matrixPairLoss C 1 τ₁) (matrixPairLoss C 1 τ₂)` in `WithTop ℝ`, and `⊤` when
`N < 2`. -/
def secondBestPairLoss {N : ℕ} (C : Fin N → Fin N → ℝ) : WithTop ℝ :=
  if h : 2 ≤ N then
    let S := (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦ p.1 ≠ p.2)
    have hS : S.Nonempty := by
      let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
      refine ⟨(1, Equiv.swap i₀ i₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩⟩
      have := DFunLike.congr_fun heq i₀; simp [i₀, i₁, Fin.ext_iff] at this
    ((S.inf' hS (fun p ↦ max (matrixPairLoss C 1 p.1) (matrixPairLoss C 1 p.2)) : ℝ) :
      WithTop ℝ)
  else
    ⊤

lemma secondBestPairLoss_le_max {N : ℕ} (C : Fin N → Fin N → ℝ)
    {τ₁ τ₂ : Equiv.Perm (Fin N)} (hne : τ₁ ≠ τ₂) :
    secondBestPairLoss C ≤
      (max (matrixPairLoss C 1 τ₁) (matrixPairLoss C 1 τ₂) : WithTop ℝ) := by
  have hN : 2 ≤ N := by
    by_contra hlt
    have : Subsingleton (Fin N) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact hne (Subsingleton.elim τ₁ τ₂)
  rw [secondBestPairLoss, dite_eq_left hN, ← WithTop.coe_max, WithTop.coe_le_coe]
  exact Finset.inf'_le (fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦
    max (matrixPairLoss C 1 p.1) (matrixPairLoss C 1 p.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (τ₁, τ₂), hne⟩)

theorem exists_secondBestPairLoss {N : ℕ} (hN : 2 ≤ N) (C : Fin N → Fin N → ℝ) :
    ∃ τ₁ τ₂ : Equiv.Perm (Fin N), τ₁ ≠ τ₂ ∧
      (max (matrixPairLoss C 1 τ₁) (matrixPairLoss C 1 τ₂) : WithTop ℝ) =
        secondBestPairLoss C := by
  rw [secondBestPairLoss, dite_eq_left hN]
  obtain ⟨p, hp, hmin⟩ := Finset.exists_mem_eq_inf' (secondBestPairSet_nonempty hN)
    (fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦
      max (matrixPairLoss C 1 p.1) (matrixPairLoss C 1 p.2))
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, ?_⟩
  rw [← WithTop.coe_max]
  exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) hmin.symm

theorem minPairLoss_le_secondBestPairLoss {N : ℕ} (C : Fin N → Fin N → ℝ) :
    (minPairLoss C : WithTop ℝ) ≤ secondBestPairLoss C := by
  by_cases hN : 2 ≤ N
  · obtain ⟨τ₁, τ₂, _, heq⟩ := exists_secondBestPairLoss hN C
    rw [← heq]
    exact (WithTop.coe_le_coe.mpr (minPairLoss_le C 1 τ₁)).trans (le_max_left _ _)
  · rw [secondBestPairLoss, dite_eq_right hN]
    exact le_top

theorem le_secondBestPairLoss_of_optimal {N : ℕ} (C : Fin N → Fin N → ℝ)
    {τ₀ τ : Equiv.Perm (Fin N)} (hopt : IsOptimalPairMatch C 1 τ₀) (hne : τ ≠ τ₀) :
    secondBestPairLoss C ≤ (matrixPairLoss C 1 τ : WithTop ℝ) := by
  have hle : max (matrixPairLoss C 1 τ₀) (matrixPairLoss C 1 τ) = matrixPairLoss C 1 τ :=
    max_eq_right (hopt 1 τ)
  rw [← hle, WithTop.coe_max]
  exact secondBestPairLoss_le_max C hne.symm

/-- Bifurcation detection criterion `\label{eq:bif_tol}`:
`secondBestPairLoss C < (((1 + δ) * minPairLoss C : ℝ) : WithTop ℝ)`. -/
def passesBifurcationCriterion {N : ℕ} (C : Fin N → Fin N → ℝ) (δ : ℝ) : Prop :=
  secondBestPairLoss C < (((1 + δ) * minPairLoss C : ℝ) : WithTop ℝ)

lemma passesBifurcationCriterion_def {N : ℕ} (C : Fin N → Fin N → ℝ) (δ : ℝ) :
    passesBifurcationCriterion C δ ↔
      secondBestPairLoss C < (((1 + δ) * minPairLoss C : ℝ) : WithTop ℝ) := Iff.rfl

@[simp, grind =]
lemma passesBifurcationCriterion_iff {N : ℕ} (C : Fin N → Fin N → ℝ) (δ : ℝ) :
    passesBifurcationCriterion C δ ↔
      secondBestPairLoss C < (((1 + δ) * minPairLoss C : ℝ) : WithTop ℝ) := Iff.rfl

/-- Passing the bifurcation criterion forces `2 ≤ N`, since `secondBestPairLoss C = ⊤` when
`N < 2`. -/
theorem passesBifurcationCriterion_two_le {N : ℕ} {C : Fin N → Fin N → ℝ} {δ : ℝ}
    (h : passesBifurcationCriterion C δ) : 2 ≤ N := by
  by_contra hN
  rw [passesBifurcationCriterion_iff, secondBestPairLoss, dite_eq_right hN] at h
  exact not_top_lt h

private lemma norm_circle_sub_circle_sq (r₁ r₂ α β : ℝ) :
    ‖(r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) -
      (r₂ : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (α - β) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have h1 : Complex.normSq ((r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) = r₁ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, mul_comm Complex.I,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, sq]
  have h2 : Complex.normSq ((r₂ : ℂ) * Complex.exp (Complex.I * (β : ℂ))) = r₂ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, mul_comm Complex.I,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, sq]
  have hstar : starRingEnd ℂ ((r₂ : ℂ) * Complex.exp (Complex.I * (β : ℂ))) =
      (r₂ : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hprod : (r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
      starRingEnd ℂ ((r₂ : ℂ) * Complex.exp (Complex.I * (β : ℂ))) =
      ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) := by
    rw [hstar]
    have hexp : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) =
        Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc (r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
          ((r₂ : ℂ) * Complex.exp (-Complex.I * (β : ℂ)))
        = ((r₁ : ℂ) * (r₂ : ℂ)) *
            (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (β : ℂ))) := by ring
      _ = ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
  rw [h1, h2, hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

private lemma cos_odd_mul_pi_div_le {m : ℕ} (hm : 2 ≤ m) (n : ℤ) :
    Real.cos ((2 * (n : ℝ) + 1) * Real.pi / (m : ℝ)) ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (0 : ℤ) < 2 * (m : ℤ) := by omega
  let q : ℤ := (2 * n + 1) / (2 * (m : ℤ))
  let r : ℤ := (2 * n + 1) % (2 * (m : ℤ))
  have hqr : 2 * (m : ℤ) * q + r = 2 * n + 1 := Int.mul_ediv_add_emod (2 * n + 1) (2 * (m : ℤ))
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < 2 * (m : ℤ) := Int.emod_lt_of_pos _ hm2
  have hr_odd : r % 2 = 1 := by
    have hsplit : 2 * (m : ℤ) * q + r = r + 2 * ((m : ℤ) * q) := by ring
    have hmod : (r + 2 * ((m : ℤ) * q)) % 2 = (2 * n + 1) % 2 := by
      rw [← hsplit, hqr]
    rw [Int.add_mul_emod_self_left] at hmod
    omega
  have hr_ge1 : 1 ≤ r := by omega
  have hr_le : r ≤ 2 * (m : ℤ) - 1 := by omega
  have hper : Real.cos ((2 * (n : ℝ) + 1) * Real.pi / (m : ℝ)) =
      Real.cos ((r : ℝ) * Real.pi / (m : ℝ)) := by
    have h1 : (2 * (n : ℝ) + 1) * Real.pi / (m : ℝ) =
        (r : ℝ) * Real.pi / (m : ℝ) + (q : ℝ) * (2 * Real.pi) := by
      have hqr' : 2 * (m : ℝ) * (q : ℝ) + (r : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hqr
      rw [← hqr']
      field_simp [hm_pos.ne']; ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  rw [hper]
  by_cases hrm : r ≤ (m : ℤ)
  · refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ hm_pos]
      have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
      nlinarith [Real.pi_pos]
    · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
  · let r' : ℤ := 2 * (m : ℤ) - r
    have hr'1 : 1 ≤ r' := by omega
    have hr'm : r' ≤ (m : ℤ) := by omega
    have hsym : Real.cos ((r : ℝ) * Real.pi / (m : ℝ)) =
        Real.cos ((r' : ℝ) * Real.pi / (m : ℝ)) := by
      have h2 : (r : ℝ) * Real.pi / (m : ℝ) =
          2 * Real.pi - (r' : ℝ) * Real.pi / (m : ℝ) := by
        have hr'_cast : (r' : ℝ) = 2 * (m : ℝ) - (r : ℝ) := by exact_mod_cast (rfl : r' = _)
        rw [hr'_cast]
        field_simp [hm_pos.ne']; ring
      rw [h2, Real.cos_two_pi_sub]
    rw [hsym]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ hm_pos]
      have : (r' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr'm
      nlinarith [Real.pi_pos]
    · have hr'1_real : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le

private lemma eventually_nhdsWithin_Ioi_zero_iff {P : ℝ → Prop} :
    (∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), P ε) ↔ ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, P ε := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨fun ⟨ε₀, hε₀, h⟩ ↦ ⟨ε₀, hε₀, fun ε hε ↦ h (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) hε.1⟩,
    fun ⟨ε₀, hε₀, h⟩ ↦ ⟨ε₀, hε₀, fun {ε} hdist hpos ↦ h ε ⟨hpos, by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist; exact hdist⟩⟩⟩

private lemma tendsto_of_norm_sub_div_tendsto {α : Type*} {l : Filter α} {lam : α → ℂ}
    {lamStar : ℂ} {θ : ℝ} {r : α → ℝ}
    (hr_pos : ∀ᶠ ε in l, 0 < r ε) (hr_lim : Filter.Tendsto r l (nhds 0))
    (hlam : Filter.Tendsto
      (fun ε ↦ ‖lam ε - (lamStar + (r ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ / r ε)
      l (nhds 0)) :
    Filter.Tendsto lam l (nhds lamStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hprod : Filter.Tendsto
      (fun ε ↦ (‖lam ε - (lamStar + (r ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
        r ε + 1) * r ε) l (nhds 0) := by
    simpa using (hlam.add tendsto_const_nhds).mul hr_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  refine hr_pos.mono fun ε hε ↦ ?_
  let u : ℂ := lamStar + (r ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have htri : ‖lam ε - lamStar‖ ≤ ‖lam ε - u‖ + ‖u - lamStar‖ := by
    calc ‖lam ε - lamStar‖ = ‖(lam ε - u) + (u - lamStar)‖ := by congr 1; ring
      _ ≤ ‖lam ε - u‖ + ‖u - lamStar‖ := norm_add_le _ _
  have hu : ‖u - lamStar‖ = r ε := by
    have hsub : u - lamStar = (r ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [u, add_sub_cancel_left, mul_comm Complex.I]
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hε.le]
  calc ‖lam ε - lamStar‖ ≤ ‖lam ε - u‖ + ‖u - lamStar‖ := htri
    _ = (‖lam ε - u‖ / r ε) * r ε + r ε := by rw [div_mul_cancel₀ _ hε.ne', hu]
    _ = (‖lam ε - u‖ / r ε + 1) * r ε := by ring

/-- Proposition (`ex_article.tex:335-343`): for any order-`m ≥ 2` interleaved-star bifurcation
at `lamStar` with radial scales `r₁(e₁), r₂(e₂) > 0` (`r₁(e₁) → 0`, `r₂(e₂) → 0` as
`e₁, e₂ → 0⁺`) and asymptotically star-spaced angles `θ₀ + 2π k/m` vs `θ₀ + π/m + 2π j/m`
up to `o(r₁)` and `o(r₂)`, both eigenvalue tuples converge to `lamStar` and the bifurcation
criterion `\label{eq:bif_tol}` holds for all sufficiently small `e₁, e₂ > 0`. -/
theorem star_bifurcation_passes_criterion {m : ℕ} (hm : 2 ≤ m) (lamStar : ℂ) (θ₀ : ℝ)
    (r₁ r₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ → Fin m → ℂ)
    (hr₁_pos : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 < r₁ ε)
    (hr₂_pos : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 < r₂ ε)
    (hr₁_lim : Filter.Tendsto r₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hr₂_lim : Filter.Tendsto r₂ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hlam₁ : ∀ k : Fin m, Filter.Tendsto
      (fun ε ↦ ‖lam₁ ε k - (lamStar + (r₁ ε : ℂ) *
        Complex.exp (Complex.I * ↑(θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ))))‖ / r₁ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hlam₂ : ∀ j : Fin m, Filter.Tendsto
      (fun ε ↦ ‖lam₂ ε j - (lamStar + (r₂ ε : ℂ) *
        Complex.exp (Complex.I *
          ↑(θ₀ + Real.pi / (m : ℝ) + 2 * Real.pi * (j : ℝ) / (m : ℝ))))‖ / r₂ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ k : Fin m,
      Filter.Tendsto (fun ε ↦ lam₁ ε k) (nhdsWithin 0 (Set.Ioi 0)) (nhds lamStar)) ∧
    (∀ j : Fin m,
      Filter.Tendsto (fun ε ↦ lam₂ ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds lamStar)) ∧
    ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ e₁ ∈ Set.Ioo (0 : ℝ) ε₁, ∀ e₂ ∈ Set.Ioo (0 : ℝ) ε₂,
      passesBifurcationCriterion (eigenvalueCost (lam₁ e₁) (lam₂ e₂)) δ := by
  refine ⟨fun k ↦ tendsto_of_norm_sub_div_tendsto hr₁_pos hr₁_lim (hlam₁ k),
    fun j ↦ tendsto_of_norm_sub_div_tendsto hr₂_pos hr₂_lim (hlam₂ j), ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let c : ℝ := Real.cos (Real.pi / (m : ℝ))
  have hc_nonneg : 0 ≤ c := by
    refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hm_pos], ?_⟩
    exact div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by exact_mod_cast hm)
  have hc_lt_one : c < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m)))
      (div_pos Real.pi_pos hm_pos)
  let κ : ℝ := Real.sqrt ((1 - c) / 2)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by linarith)
  let η : ℝ := δ * κ / (4 * (2 + δ))
  have hη_pos : 0 < η := by positivity
  have hev₁ : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < r₁ ε ∧ ∀ k : Fin m,
        ‖lam₁ ε k - (lamStar + (r₁ ε : ℂ) *
          Complex.exp (Complex.I * ↑(θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ))))‖ / r₁ ε < η := by
    refine hr₁_pos.and (Filter.eventually_all.mpr fun k ↦ ?_)
    exact (hlam₁ k).eventually (Iio_mem_nhds hη_pos)
  have hev₂ : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < r₂ ε ∧ ∀ j : Fin m,
        ‖lam₂ ε j - (lamStar + (r₂ ε : ℂ) *
          Complex.exp (Complex.I *
            ↑(θ₀ + Real.pi / (m : ℝ) + 2 * Real.pi * (j : ℝ) / (m : ℝ))))‖ / r₂ ε < η := by
    refine hr₂_pos.and (Filter.eventually_all.mpr fun j ↦ ?_)
    exact (hlam₂ j).eventually (Iio_mem_nhds hη_pos)
  obtain ⟨ε₁, hε₁, h₁⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hev₁
  obtain ⟨ε₂, hε₂, h₂⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hev₂
  refine ⟨ε₁, hε₁, ε₂, hε₂, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  obtain ⟨hr₁, herr₁⟩ := h₁ e₁ he₁
  obtain ⟨hr₂, herr₂⟩ := h₂ e₂ he₂
  let u : Fin m → ℂ := fun k ↦ lamStar + (r₁ e₁ : ℂ) *
    Complex.exp (Complex.I * ↑(θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))
  let v : Fin m → ℂ := fun j ↦ lamStar + (r₂ e₂ : ℂ) *
    Complex.exp (Complex.I * ↑(θ₀ + Real.pi / (m : ℝ) + 2 * Real.pi * (j : ℝ) / (m : ℝ)))
  let d₀ : ℝ := Real.sqrt ((r₁ e₁) ^ 2 + (r₂ e₂) ^ 2 - 2 * r₁ e₁ * r₂ e₂ * c)
  have hd₀_lb : κ * (r₁ e₁ + r₂ e₂) ≤ d₀ := by
    have hsq1 : 2 * r₁ e₁ * r₂ e₂ * c ≤ ((r₁ e₁) ^ 2 + (r₂ e₂) ^ 2) * c := by
      have : 0 ≤ (r₁ e₁ - r₂ e₂) ^ 2 := sq_nonneg _
      nlinarith
    have hsq2 : (r₁ e₁ + r₂ e₂) ^ 2 ≤ 2 * ((r₁ e₁) ^ 2 + (r₂ e₂) ^ 2) := by
      have : 0 ≤ (r₁ e₁ - r₂ e₂) ^ 2 := sq_nonneg _
      nlinarith
    have hsq3 : (κ * (r₁ e₁ + r₂ e₂)) ^ 2 ≤
        (r₁ e₁) ^ 2 + (r₂ e₂) ^ 2 - 2 * r₁ e₁ * r₂ e₂ * c := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    calc κ * (r₁ e₁ + r₂ e₂)
        = Real.sqrt ((κ * (r₁ e₁ + r₂ e₂)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ d₀ := Real.sqrt_le_sqrt hsq3
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by positivity) hd₀_lb
  have huv_sq : ∀ k j : Fin m,
      ‖u k - v j‖ ^ 2 = (r₁ e₁) ^ 2 + (r₂ e₂) ^ 2 -
        2 * r₁ e₁ * r₂ e₂ *
          Real.cos ((2 * ((j : ℤ) - (k : ℤ) : ℝ) + 1) * Real.pi / (m : ℝ)) := by
    intro k j
    have hsub : u k - v j =
        (r₁ e₁ : ℂ) * Complex.exp (Complex.I * ↑(θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) -
        (r₂ e₂ : ℂ) * Complex.exp (Complex.I *
          ↑(θ₀ + Real.pi / (m : ℝ) + 2 * Real.pi * (j : ℝ) / (m : ℝ))) := by
      simp [u, v]
    rw [hsub, norm_circle_sub_circle_sq]
    have hang : (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)) -
        (θ₀ + Real.pi / (m : ℝ) + 2 * Real.pi * (j : ℝ) / (m : ℝ)) =
        -((2 * ((j : ℤ) - (k : ℤ) : ℝ) + 1) * Real.pi / (m : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [hang, Real.cos_neg]
  have huv_ge : ∀ k j : Fin m, d₀ ≤ ‖u k - v j‖ := by
    intro k j
    have hcos : Real.cos ((2 * (((j : ℤ) : ℝ) - ((k : ℤ) : ℝ)) + 1) * Real.pi / (m : ℝ)) ≤ c := by
      simpa [c] using cos_odd_mul_pi_div_le hm ((j : ℤ) - (k : ℤ))
    have hsq : (r₁ e₁) ^ 2 + (r₂ e₂) ^ 2 - 2 * r₁ e₁ * r₂ e₂ * c ≤ ‖u k - v j‖ ^ 2 := by
      rw [huv_sq k j]
      have : 0 < 2 * r₁ e₁ * r₂ e₂ := by positivity
      nlinarith
    calc d₀ ≤ Real.sqrt (‖u k - v j‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖u k - v j‖ := Real.sqrt_sq (norm_nonneg _)
  have hu_err : ∀ k : Fin m, ‖lam₁ e₁ k - u k‖ ≤ η * (r₁ e₁ + r₂ e₂) := fun k ↦ by
    have hk := (div_lt_iff₀ hr₁).mp (herr₁ k)
    nlinarith
  have hv_err : ∀ j : Fin m, ‖lam₂ e₂ j - v j‖ ≤ η * (r₁ e₁ + r₂ e₂) := fun j ↦ by
    have hj := (div_lt_iff₀ hr₂).mp (herr₂ j)
    nlinarith
  let C := eigenvalueCost (lam₁ e₁) (lam₂ e₂)
  have h_min_lb : (m : ℝ) * (d₀ - 2 * η * (r₁ e₁ + r₂ e₂)) ≤ minPairLoss C := by
    obtain ⟨τ, _, hτ⟩ := exists_isOptimalPairMatch_eq_minPairLoss C
    rw [← hτ, matrixPairLoss_apply]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        d₀ - 2 * η * (r₁ e₁ + r₂ e₂) ≤ C k (τ k) := fun k _ ↦ by
      have htri : ‖u k - v (τ k)‖ ≤ ‖u k - lam₁ e₁ k‖ +
          ‖lam₁ e₁ k - lam₂ e₂ (τ k)‖ + ‖lam₂ e₂ (τ k) - v (τ k)‖ := by
        calc ‖u k - v (τ k)‖
            = ‖(u k - lam₁ e₁ k) + (lam₁ e₁ k - lam₂ e₂ (τ k)) +
                (lam₂ e₂ (τ k) - v (τ k))‖ := by congr 1; ring
          _ ≤ ‖(u k - lam₁ e₁ k) + (lam₁ e₁ k - lam₂ e₂ (τ k))‖ +
                ‖lam₂ e₂ (τ k) - v (τ k)‖ := norm_add_le _ _
          _ ≤ ‖u k - lam₁ e₁ k‖ + ‖lam₁ e₁ k - lam₂ e₂ (τ k)‖ +
                ‖lam₂ e₂ (τ k) - v (τ k)‖ := add_le_add (norm_add_le _ _) le_rfl
      rw [norm_sub_rev (u k)] at htri
      rw [norm_sub_rev (u k) (lam₁ e₁ k)] at htri
      have h1 := huv_ge k (τ k)
      rw [norm_sub_rev (u k)] at h1
      have h2 := hu_err k
      have h3 := hv_err (τ k)
      have hsub_lb : d₀ - 2 * (η * (r₁ e₁ + r₂ e₂)) ≤ ‖lam₁ e₁ k - lam₂ e₂ (τ k)‖ := by linarith
      dsimp only [C, eigenvalueCost_apply]
      calc d₀ - 2 * η * (r₁ e₁ + r₂ e₂)
          = d₀ - 2 * (η * (r₁ e₁ + r₂ e₂)) := by ring
        _ ≤ ‖lam₁ e₁ k - lam₂ e₂ (τ k)‖ := hsub_lb
    calc (m : ℝ) * (d₀ - 2 * η * (r₁ e₁ + r₂ e₂))
        = ∑ _k : Fin m, (d₀ - 2 * η * (r₁ e₁ + r₂ e₂)) := by simp; ring
      _ ≤ ∑ k : Fin m, C k (τ k) := Finset.sum_le_sum hterm
  let _ : NeZero m := ⟨by omega⟩
  let τ₁ : Equiv.Perm (Fin m) := 1
  let τ₂ : Equiv.Perm (Fin m) := Equiv.subRight (1 : Fin m)
  have hzero_sub_one : ((0 : Fin m) - (1 : Fin m)).val = m - 1 := by
    rw [Fin.val_sub, Fin.val_zero, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hτ_ne : τ₁ ≠ τ₂ := by
    intro h
    have h0 := congrArg (fun σ ↦ (σ (0 : Fin m)).val) h
    simp only [τ₁, τ₂, Equiv.Perm.coe_one, id_eq, Equiv.subRight_apply, Fin.val_zero,
      hzero_sub_one] at h0
    omega
  have hτ₁_ub : matrixPairLoss C 1 τ₁ ≤ (m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) := by
    simp only [matrixPairLoss_apply, Equiv.Perm.coe_one, id_eq, τ₁]
    calc ∑ k : Fin m, C k k
        ≤ ∑ _k : Fin m, (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hkk : ‖u k - v k‖ = d₀ := by
            have hsq := huv_sq k k
            have hcos : Real.cos ((2 * ((k : ℤ) - (k : ℤ) : ℝ) + 1) * Real.pi / (m : ℝ)) = c := by
              simp [c]
            rw [hcos] at hsq
            calc ‖u k - v k‖ = Real.sqrt (‖u k - v k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ = d₀ := by rw [hsq]
          have htri : ‖lam₁ e₁ k - lam₂ e₂ k‖ ≤
              ‖lam₁ e₁ k - u k‖ + ‖u k - v k‖ + ‖v k - lam₂ e₂ k‖ := by
            calc ‖lam₁ e₁ k - lam₂ e₂ k‖
                = ‖(lam₁ e₁ k - u k) + (u k - v k) + (v k - lam₂ e₂ k)‖ := by congr 1; ring
              _ ≤ ‖(lam₁ e₁ k - u k) + (u k - v k)‖ + ‖v k - lam₂ e₂ k‖ := norm_add_le _ _
              _ ≤ ‖lam₁ e₁ k - u k‖ + ‖u k - v k‖ + ‖v k - lam₂ e₂ k‖ :=
                  add_le_add (norm_add_le _ _) le_rfl
          rw [norm_sub_rev (v k)] at htri
          have h2 := hu_err k
          have h3 := hv_err k
          have hsum_ub : ‖lam₁ e₁ k - lam₂ e₂ k‖ ≤ d₀ + 2 * (η * (r₁ e₁ + r₂ e₂)) := by linarith
          dsimp only [C, eigenvalueCost_apply]
          calc ‖lam₁ e₁ k - lam₂ e₂ k‖
              ≤ d₀ + 2 * (η * (r₁ e₁ + r₂ e₂)) := hsum_ub
            _ = d₀ + 2 * η * (r₁ e₁ + r₂ e₂) := by ring
      _ = (m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) := by simp; ring
  have hτ₂_ub : matrixPairLoss C 1 τ₂ ≤ (m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) := by
    simp only [matrixPairLoss_apply, Equiv.Perm.coe_one, id_eq, τ₂, Equiv.subRight_apply]
    calc ∑ k : Fin m, C k (k - 1)
        ≤ ∑ _k : Fin m, (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hkk : ‖u k - v (k - 1)‖ = d₀ := by
            have hsq := huv_sq k (k - 1)
            have hcos : Real.cos ((2 * ((((k - 1).val : ℤ) : ℝ) - ((k.val : ℤ) : ℝ)) + 1) *
                Real.pi / (m : ℝ)) = c := by
              by_cases hk0 : k = 0
              · subst hk0
                have hcast : (((((0 : Fin m) - 1).val : ℤ)) : ℝ) = (m : ℝ) - 1 := by
                  rw [hzero_sub_one, Nat.cast_sub (by omega : 1 ≤ m)]
                  push_cast; ring
                have hangle : (2 * (((((0 : Fin m) - 1).val : ℤ) : ℝ) -
                    (((0 : Fin m).val : ℤ) : ℝ)) + 1) *
                    Real.pi / (m : ℝ) = 2 * Real.pi - Real.pi / (m : ℝ) := by
                  rw [hcast]; simp; field_simp [hm_pos.ne']; ring
                rw [hangle, Real.cos_two_pi_sub]
              · have hval : (k - 1).val = k.val - 1 := Fin.val_sub_one_of_ne_zero hk0
                have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk0)
                have hcast : ((((k - 1).val : ℤ)) : ℝ) = ((k.val : ℤ) : ℝ) - 1 := by
                  rw [hval, Nat.cast_sub hk1]
                  push_cast; ring
                have hangle : (2 * ((((k - 1).val : ℤ) : ℝ) - ((k.val : ℤ) : ℝ)) + 1) *
                    Real.pi / (m : ℝ) = -(Real.pi / (m : ℝ)) := by
                  rw [hcast]; field_simp [hm_pos.ne']; ring
                rw [hangle, Real.cos_neg]
            rw [hcos] at hsq
            calc ‖u k - v (k - 1)‖ = Real.sqrt (‖u k - v (k - 1)‖ ^ 2) :=
                  (Real.sqrt_sq (norm_nonneg _)).symm
              _ = d₀ := by rw [hsq]
          have htri : ‖lam₁ e₁ k - lam₂ e₂ (k - 1)‖ ≤
              ‖lam₁ e₁ k - u k‖ + ‖u k - v (k - 1)‖ + ‖v (k - 1) - lam₂ e₂ (k - 1)‖ := by
            calc ‖lam₁ e₁ k - lam₂ e₂ (k - 1)‖
                = ‖(lam₁ e₁ k - u k) + (u k - v (k - 1)) +
                    (v (k - 1) - lam₂ e₂ (k - 1))‖ := by congr 1; ring
              _ ≤ ‖(lam₁ e₁ k - u k) + (u k - v (k - 1))‖ +
                    ‖v (k - 1) - lam₂ e₂ (k - 1)‖ := norm_add_le _ _
              _ ≤ ‖lam₁ e₁ k - u k‖ + ‖u k - v (k - 1)‖ +
                    ‖v (k - 1) - lam₂ e₂ (k - 1)‖ := add_le_add (norm_add_le _ _) le_rfl
          rw [norm_sub_rev (v (k - 1))] at htri
          have h2 := hu_err k
          have h3 := hv_err (k - 1)
          have hsum_ub : ‖lam₁ e₁ k - lam₂ e₂ (k - 1)‖ ≤
              d₀ + 2 * (η * (r₁ e₁ + r₂ e₂)) := by linarith
          dsimp only [C, eigenvalueCost_apply]
          calc ‖lam₁ e₁ k - lam₂ e₂ (k - 1)‖
              ≤ d₀ + 2 * (η * (r₁ e₁ + r₂ e₂)) := hsum_ub
            _ = d₀ + 2 * η * (r₁ e₁ + r₂ e₂) := by ring
      _ = (m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) := by simp; ring
  have h_sec_ub :
      secondBestPairLoss C ≤
        (((m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) : ℝ) : WithTop ℝ) :=
    (secondBestPairLoss_le_max C hτ_ne).trans (WithTop.coe_le_coe.mpr (max_le hτ₁_ub hτ₂_ub))
  have h_gap : (2 + δ) * (2 * η * (r₁ e₁ + r₂ e₂)) < δ * d₀ := by
    have h1 : (2 + δ) * (2 * η * (r₁ e₁ + r₂ e₂)) =
        (δ / 2) * (κ * (r₁ e₁ + r₂ e₂)) := by
      simp only [η]
      have h2δ : (2 + δ : ℝ) ≠ 0 := by linarith
      field_simp [h2δ]; ring
    rw [h1]
    nlinarith
  have h_strict : (m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) <
      (1 + δ) * ((m : ℝ) * (d₀ - 2 * η * (r₁ e₁ + r₂ e₂))) := by
    have hinner : d₀ + 2 * η * (r₁ e₁ + r₂ e₂) <
        (1 + δ) * (d₀ - 2 * η * (r₁ e₁ + r₂ e₂)) := by linarith
    calc (m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂))
        < (m : ℝ) * ((1 + δ) * (d₀ - 2 * η * (r₁ e₁ + r₂ e₂))) :=
          mul_lt_mul_of_pos_left hinner hm_pos
      _ = (1 + δ) * ((m : ℝ) * (d₀ - 2 * η * (r₁ e₁ + r₂ e₂))) := by ring
  rw [passesBifurcationCriterion_iff]
  have h1δ : 0 < 1 + δ := by linarith
  have h_lt_real : (m : ℝ) * (d₀ + 2 * η * (r₁ e₁ + r₂ e₂)) < (1 + δ) * minPairLoss C := by
    nlinarith
  exact h_sec_ub.trans_lt (WithTop.coe_lt_coe.mpr h_lt_real)

/-- Concrete corollary for `\label{eq:smallpnep}`: for `smallBifurcationMatrix` with
eigenvalue branches `±√(-e₁)` at `p₁ = -e₁` and `±√(e₂)` at `p₂ = e₂`, both branches
converge to `0` and the bifurcation criterion holds for all sufficiently small `e₁, e₂ > 0`
and every `δ > 0`. -/
theorem smallBifurcation_passes_criterion {δ : ℝ} (hδ : 0 < δ) :
    let lam₁ : ℝ → Fin 2 → ℂ := fun e₁ ↦
      ![-Complex.I * (Real.sqrt e₁ : ℂ), Complex.I * (Real.sqrt e₁ : ℂ)]
    let lam₂ : ℝ → Fin 2 → ℂ := fun e₂ ↦
      ![(Real.sqrt e₂ : ℂ), -(Real.sqrt e₂ : ℂ)]
    (∀ k : Fin 2, Filter.Tendsto (fun e₁ ↦ lam₁ e₁ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ j : Fin 2, Filter.Tendsto (fun e₂ ↦ lam₂ e₂ j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ e₁ ∈ Set.Ioo (0 : ℝ) ε₁, ∀ e₂ ∈ Set.Ioo (0 : ℝ) ε₂,
      (∀ k : Fin 2, (smallBifurcationMatrix (lam₁ e₁ k) (-e₁)).det = 0) ∧
      (∀ j : Fin 2, (smallBifurcationMatrix (lam₂ e₂ j) e₂).det = 0) ∧
      passesBifurcationCriterion (eigenvalueCost (lam₁ e₁) (lam₂ e₂)) δ := by
  intro lam₁ lam₂
  have hexp0 :
      Complex.exp (Complex.I * ↑(-Real.pi / 2 + 2 * Real.pi * ((0 : Fin 2) : ℝ) / (2 : ℕ))) =
        -Complex.I := by
    have :
        Complex.I * ↑(-Real.pi / 2 + 2 * Real.pi * ((0 : Fin 2) : ℝ) / (2 : ℕ)) =
          -((Real.pi : ℂ) / 2 * Complex.I) := by
      simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, add_zero]
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hexp1 :
      Complex.exp (Complex.I * ↑(-Real.pi / 2 + 2 * Real.pi * ((1 : Fin 2) : ℝ) / (2 : ℕ))) =
        Complex.I := by
    have :
        Complex.I * ↑(-Real.pi / 2 + 2 * Real.pi * ((1 : Fin 2) : ℝ) / (2 : ℕ)) =
          (Real.pi : ℂ) / 2 * Complex.I := by
      simp only [Fin.val_one, Nat.cast_one, mul_one]
      push_cast; ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  have hexp2 : Complex.exp (Complex.I *
      ↑(-Real.pi / 2 + Real.pi / (2 : ℕ) + 2 * Real.pi * ((0 : Fin 2) : ℝ) / (2 : ℕ))) = 1 := by
    have :
        Complex.I *
            ↑(-Real.pi / 2 + Real.pi / (2 : ℕ) + 2 * Real.pi * ((0 : Fin 2) : ℝ) / (2 : ℕ)) =
          0 := by
      simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, add_zero]
      push_cast; ring
    rw [this, Complex.exp_zero]
  have hexp3 : Complex.exp (Complex.I *
      ↑(-Real.pi / 2 + Real.pi / (2 : ℕ) + 2 * Real.pi * ((1 : Fin 2) : ℝ) / (2 : ℕ))) = -1 := by
    have :
        Complex.I *
            ↑(-Real.pi / 2 + Real.pi / (2 : ℕ) + 2 * Real.pi * ((1 : Fin 2) : ℝ) / (2 : ℕ)) =
          ↑Real.pi * Complex.I := by
      simp only [Fin.val_one, Nat.cast_one, mul_one]
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hsqrt_lim : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hstar := star_bifurcation_passes_criterion (le_refl 2) 0 (-Real.pi / 2)
    Real.sqrt Real.sqrt lam₁ lam₂
    (eventually_nhdsWithin_of_forall fun _ hε ↦ Real.sqrt_pos.mpr hε)
    (eventually_nhdsWithin_of_forall fun _ hε ↦ Real.sqrt_pos.mpr hε)
    hsqrt_lim hsqrt_lim
    (fun k ↦ by
      fin_cases k
      · have h0 : ∀ ε : ℝ, ‖lam₁ ε 0 - (0 + (Real.sqrt ε : ℂ) *
            Complex.exp
              (Complex.I * ↑(-Real.pi / 2 + 2 * Real.pi * ((0 : Fin 2) : ℝ) / (2 : ℕ))))‖ /
            Real.sqrt ε = 0 := fun ε ↦ by
          rw [hexp0]
          refine div_eq_zero_iff.mpr (Or.inl ?_)
          simp [lam₁]; ring
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun ε ↦ (h0 ε).symm)
      · have h1 : ∀ ε : ℝ, ‖lam₁ ε 1 - (0 + (Real.sqrt ε : ℂ) *
            Complex.exp
              (Complex.I * ↑(-Real.pi / 2 + 2 * Real.pi * ((1 : Fin 2) : ℝ) / (2 : ℕ))))‖ /
            Real.sqrt ε = 0 := fun ε ↦ by
          rw [hexp1]
          refine div_eq_zero_iff.mpr (Or.inl ?_)
          simp [lam₁]; ring
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun ε ↦ (h1 ε).symm))
    (fun j ↦ by
      fin_cases j
      · have h0 : ∀ ε : ℝ, ‖lam₂ ε 0 - (0 + (Real.sqrt ε : ℂ) *
            Complex.exp (Complex.I *
              ↑(-Real.pi / 2 + Real.pi / (2 : ℕ) +
                2 * Real.pi * ((0 : Fin 2) : ℝ) / (2 : ℕ))))‖ /
            Real.sqrt ε = 0 := fun ε ↦ by
          rw [hexp2]
          refine div_eq_zero_iff.mpr (Or.inl ?_)
          simp [lam₂]
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun ε ↦ (h0 ε).symm)
      · have h1 : ∀ ε : ℝ, ‖lam₂ ε 1 - (0 + (Real.sqrt ε : ℂ) *
            Complex.exp (Complex.I *
              ↑(-Real.pi / 2 + Real.pi / (2 : ℕ) +
                2 * Real.pi * ((1 : Fin 2) : ℝ) / (2 : ℕ))))‖ /
            Real.sqrt ε = 0 := fun ε ↦ by
          rw [hexp3]
          refine div_eq_zero_iff.mpr (Or.inl ?_)
          simp [lam₂]
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun ε ↦ (h1 ε).symm))
    hδ
  obtain ⟨hlim₁, hlim₂, ε₁, hε₁, ε₂, hε₂, hcrit⟩ := hstar
  refine ⟨hlim₁, hlim₂, ε₁, hε₁, ε₂, hε₂,
    fun e₁ he₁ e₂ he₂ ↦ ⟨fun k ↦ ?_, fun j ↦ ?_, hcrit e₁ he₁ e₂ he₂⟩⟩
  · fin_cases k <;>
      simp [smallBifurcationMatrix_det, lam₁, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt he₁.1.le]
  · fin_cases j <;>
      simp [smallBifurcationMatrix_det, lam₂, ← Complex.ofReal_pow, Real.sq_sqrt he₂.1.le]

/-! ### Algorithm 1: Bifurcation flagging via prohibited entries -/

/-- Replace entry `(r, c)` of `C : Fin N → Fin N → ℝ` with `⊤ : WithTop ℝ` (`∞`). -/
def prohibitEntry {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N) :
    Fin N → Fin N → WithTop ℝ :=
  fun u v ↦ if u = r ∧ v = c then ⊤ else (C u v : WithTop ℝ)

lemma prohibitEntry_def {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N) :
    prohibitEntry C r c = fun u v ↦ if u = r ∧ v = c then ⊤ else (C u v : WithTop ℝ) := rfl

@[simp, grind =]
lemma prohibitEntry_apply {N : ℕ} (C : Fin N → Fin N → ℝ) (r c u v : Fin N) :
    prohibitEntry C r c u v = if u = r ∧ v = c then ⊤ else (C u v : WithTop ℝ) := rfl

/-- Total extended-real pair loss `∑ k, C' (σ k) (τ k)` in `WithTop ℝ`. -/
def extendedPairLoss {N : ℕ} (C' : Fin N → Fin N → WithTop ℝ)
    (σ τ : Equiv.Perm (Fin N)) : WithTop ℝ :=
  ∑ k : Fin N, C' (σ k) (τ k)

lemma extendedPairLoss_def {N : ℕ} (C' : Fin N → Fin N → WithTop ℝ)
    (σ τ : Equiv.Perm (Fin N)) :
    extendedPairLoss C' σ τ = ∑ k : Fin N, C' (σ k) (τ k) := rfl

@[simp, grind =]
lemma extendedPairLoss_apply {N : ℕ} (C' : Fin N → Fin N → WithTop ℝ)
    (σ τ : Equiv.Perm (Fin N)) :
    extendedPairLoss C' σ τ = ∑ k : Fin N, C' (σ k) (τ k) := rfl

theorem extendedPairLoss_mul_right {N : ℕ} (C' : Fin N → Fin N → WithTop ℝ)
    (σ τ ρ : Equiv.Perm (Fin N)) :
    extendedPairLoss C' (σ * ρ) (τ * ρ) = extendedPairLoss C' σ τ := by
  simp only [extendedPairLoss_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  exact Equiv.sum_comp ρ fun i ↦ C' (σ i) (τ i)

theorem extendedPairLoss_prohibitEntry_eq_top_of_mem {N : ℕ} (C : Fin N → Fin N → ℝ)
    (r c : Fin N) {σ τ : Equiv.Perm (Fin N)} (hmem : ∃ k : Fin N, σ k = r ∧ τ k = c) :
    extendedPairLoss (prohibitEntry C r c) σ τ = ⊤ := by
  obtain ⟨k, hkr, hkc⟩ := hmem
  rw [extendedPairLoss_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp [prohibitEntry_apply, hkr, hkc]

theorem extendedPairLoss_prohibitEntry_eq_coe_of_not_mem {N : ℕ} (C : Fin N → Fin N → ℝ)
    (r c : Fin N) {σ τ : Equiv.Perm (Fin N)} (hnot : ¬∃ k : Fin N, σ k = r ∧ τ k = c) :
    extendedPairLoss (prohibitEntry C r c) σ τ = (matrixPairLoss C σ τ : WithTop ℝ) := by
  simp only [extendedPairLoss_apply, matrixPairLoss_apply, WithTop.coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ¬(σ k = r ∧ τ k = c) := fun h ↦ hnot ⟨k, h⟩
  simp [prohibitEntry_apply, hk]

/-- Minimum extended pair loss in `WithTop ℝ` when entry `(r, c)` is prohibited. -/
def prohibitedMatchLoss {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N) : WithTop ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun τ' : Equiv.Perm (Fin N) ↦ extendedPairLoss (prohibitEntry C r c) 1 τ')

lemma prohibitedMatchLoss_def {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N) :
    prohibitedMatchLoss C r c = Finset.univ.inf' Finset.univ_nonempty
      (fun τ' : Equiv.Perm (Fin N) ↦ extendedPairLoss (prohibitEntry C r c) 1 τ') := rfl

lemma prohibitedMatchLoss_le {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N)
    (σ' τ' : Equiv.Perm (Fin N)) :
    prohibitedMatchLoss C r c ≤ extendedPairLoss (prohibitEntry C r c) σ' τ' := by
  have hrew : extendedPairLoss (prohibitEntry C r c) σ' τ' =
      extendedPairLoss (prohibitEntry C r c) 1 (σ'.symm.trans τ') := by
    simpa [Equiv.Perm.mul_def] using
      (extendedPairLoss_mul_right (prohibitEntry C r c) σ' τ' σ'⁻¹).symm
  rw [prohibitedMatchLoss_def, hrew]
  exact Finset.inf'_le _ (Finset.mem_univ _)

/-- A pair `(σ', τ')` is optimal for `C` with entry `(r, c)` prohibited if it minimizes
`extendedPairLoss (prohibitEntry C r c)` over all permutation pairs. -/
def IsOptimalProhibitedMatch {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N)
    (σ' τ' : Equiv.Perm (Fin N)) : Prop :=
  ∀ σ'' τ'' : Equiv.Perm (Fin N),
    extendedPairLoss (prohibitEntry C r c) σ' τ' ≤ extendedPairLoss (prohibitEntry C r c) σ'' τ''

lemma isOptimalProhibitedMatch_def {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N)
    (σ' τ' : Equiv.Perm (Fin N)) :
    IsOptimalProhibitedMatch C r c σ' τ' ↔
      ∀ σ'' τ'' : Equiv.Perm (Fin N),
        extendedPairLoss (prohibitEntry C r c) σ' τ' ≤
          extendedPairLoss (prohibitEntry C r c) σ'' τ'' := Iff.rfl

@[simp, grind =]
lemma isOptimalProhibitedMatch_iff {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N)
    (σ' τ' : Equiv.Perm (Fin N)) :
    IsOptimalProhibitedMatch C r c σ' τ' ↔
      ∀ σ'' τ'' : Equiv.Perm (Fin N),
        extendedPairLoss (prohibitEntry C r c) σ' τ' ≤
          extendedPairLoss (prohibitEntry C r c) σ'' τ'' := Iff.rfl

theorem exists_isOptimalProhibitedMatch {N : ℕ} (C : Fin N → Fin N → ℝ) (r c : Fin N) :
    ∃ σ' τ' : Equiv.Perm (Fin N), IsOptimalProhibitedMatch C r c σ' τ' ∧
      extendedPairLoss (prohibitEntry C r c) σ' τ' = prohibitedMatchLoss C r c := by
  obtain ⟨τ', -, hτ'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun τ' : Equiv.Perm (Fin N) ↦ extendedPairLoss (prohibitEntry C r c) 1 τ')
  exact ⟨1, τ', fun σ'' τ'' ↦ hτ'.symm.trans_le (prohibitedMatchLoss_le C r c σ'' τ''), hτ'.symm⟩

/-- Index pairs `(u, v) : Fin N × Fin N` flagged by Algorithm 1 as
potentially involved in a bifurcation relative to optimal match `(σ, τ)` and tolerance `δ`. -/
def algoBifurcationFlaggedPairs {N : ℕ} (C : Fin N → Fin N → ℝ) (δ : ℝ)
    (σ τ : Equiv.Perm (Fin N)) : Set (Fin N × Fin N) :=
  {p : Fin N × Fin N |
    (∃ k : Fin N, σ k = p.1 ∧ τ k = p.2) ∧
    ∃ (i : Fin N) (σ' τ' : Equiv.Perm (Fin N)),
      IsOptimalProhibitedMatch C (σ i) (τ i) σ' τ' ∧
      extendedPairLoss (prohibitEntry C (σ i) (τ i)) σ' τ' <
        (((1 + δ) * matrixPairLoss C σ τ : ℝ) : WithTop ℝ) ∧
      ¬∃ k : Fin N, σ' k = p.1 ∧ τ' k = p.2}

lemma algoBifurcationFlaggedPairs_def {N : ℕ} (C : Fin N → Fin N → ℝ) (δ : ℝ)
    (σ τ : Equiv.Perm (Fin N)) :
    algoBifurcationFlaggedPairs C δ σ τ =
      {p : Fin N × Fin N |
        (∃ k : Fin N, σ k = p.1 ∧ τ k = p.2) ∧
        ∃ (i : Fin N) (σ' τ' : Equiv.Perm (Fin N)),
          IsOptimalProhibitedMatch C (σ i) (τ i) σ' τ' ∧
          extendedPairLoss (prohibitEntry C (σ i) (τ i)) σ' τ' <
            (((1 + δ) * matrixPairLoss C σ τ : ℝ) : WithTop ℝ) ∧
          ¬∃ k : Fin N, σ' k = p.1 ∧ τ' k = p.2} := rfl

@[simp, grind =]
lemma mem_algoBifurcationFlaggedPairs {N : ℕ} (C : Fin N → Fin N → ℝ) (δ : ℝ)
    (σ τ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) :
    p ∈ algoBifurcationFlaggedPairs C δ σ τ ↔
      (∃ k : Fin N, σ k = p.1 ∧ τ k = p.2) ∧
      ∃ (i : Fin N) (σ' τ' : Equiv.Perm (Fin N)),
        IsOptimalProhibitedMatch C (σ i) (τ i) σ' τ' ∧
        extendedPairLoss (prohibitEntry C (σ i) (τ i)) σ' τ' <
          (((1 + δ) * matrixPairLoss C σ τ : ℝ) : WithTop ℝ) ∧
        ¬∃ k : Fin N, σ' k = p.1 ∧ τ' k = p.2 := Iff.rfl

/-- Completeness of Algorithm 1: when `(σ, τ)` is optimal and
`passesBifurcationCriterion C δ` holds, Algorithm 1 flags at least one pair. -/
theorem exists_flagged_pair_of_passesBifurcationCriterion {N : ℕ}
    {C : Fin N → Fin N → ℝ} {δ : ℝ} {σ τ : Equiv.Perm (Fin N)}
    (hopt : IsOptimalPairMatch C σ τ) (hcrit : passesBifurcationCriterion C δ) :
    (algoBifurcationFlaggedPairs C δ σ τ).Nonempty := by
  have hN : 2 ≤ N := passesBifurcationCriterion_two_le hcrit
  let ρ₀ : Equiv.Perm (Fin N) := σ.symm.trans τ
  have hloss₀ : matrixPairLoss C σ τ = minPairLoss C :=
    (isOptimalPairMatch_iff_eq_minPairLoss C σ τ).mp hopt
  obtain ⟨τ₁, τ₂, hτ₁₂, hsec⟩ := exists_secondBestPairLoss hN C
  have hex_alt : ∃ ρ : Equiv.Perm (Fin N), ρ ≠ ρ₀ ∧
      (matrixPairLoss C 1 ρ : WithTop ℝ) ≤ secondBestPairLoss C := by
    by_cases h1 : τ₁ = ρ₀
    · refine ⟨τ₂, fun h2 ↦ hτ₁₂ (h1.trans h2.symm), ?_⟩
      rw [← hsec]; exact WithTop.coe_le_coe.mpr (le_max_right _ _)
    · refine ⟨τ₁, h1, ?_⟩
      rw [← hsec]; exact WithTop.coe_le_coe.mpr (le_max_left _ _)
  obtain ⟨ρ, hρ_ne, hρ_le⟩ := hex_alt
  have hdiff : ∃ j : Fin N, ρ j ≠ ρ₀ j := by
    by_contra hall
    push Not at hall
    exact hρ_ne (Equiv.ext hall)
  obtain ⟨j, hj⟩ := hdiff
  let i : Fin N := σ.symm j
  have hσi : σ i = j := σ.apply_symm_apply j
  have hτi : τ i = ρ₀ j := by simp [i, ρ₀]
  have hnot_mem : ¬∃ k : Fin N, (1 : Equiv.Perm (Fin N)) k = σ i ∧ ρ k = τ i := by
    rintro ⟨k, hk1, hk2⟩
    simp only [Equiv.Perm.coe_one, id_eq] at hk1
    rw [hk1, hσi] at hk2
    exact hj (hk2.trans hτi)
  obtain ⟨σ', τ', hopt', heq'⟩ := exists_isOptimalProhibitedMatch C (σ i) (τ i)
  have hle_top : extendedPairLoss (prohibitEntry C (σ i) (τ i)) σ' τ' ≤
      secondBestPairLoss C := by
    calc extendedPairLoss (prohibitEntry C (σ i) (τ i)) σ' τ'
        = prohibitedMatchLoss C (σ i) (τ i) := heq'
      _ ≤ extendedPairLoss (prohibitEntry C (σ i) (τ i)) 1 ρ :=
          prohibitedMatchLoss_le C (σ i) (τ i) 1 ρ
      _ = (matrixPairLoss C 1 ρ : WithTop ℝ) :=
          extendedPairLoss_prohibitEntry_eq_coe_of_not_mem C (σ i) (τ i) hnot_mem
      _ ≤ secondBestPairLoss C := hρ_le
  have hlt_top : extendedPairLoss (prohibitEntry C (σ i) (τ i)) σ' τ' <
      (((1 + δ) * matrixPairLoss C σ τ : ℝ) : WithTop ℝ) := by
    rw [hloss₀]
    exact lt_of_le_of_lt hle_top hcrit
  have hnot_mem' : ¬∃ k : Fin N, σ' k = σ i ∧ τ' k = τ i := by
    intro hmem
    rw [extendedPairLoss_prohibitEntry_eq_top_of_mem C (σ i) (τ i) hmem] at hlt_top
    exact not_top_lt hlt_top
  exact ⟨(σ i, τ i), ⟨i, rfl, rfl⟩, i, σ', τ', hopt', hlt_top, hnot_mem'⟩

/-- Soundness of Algorithm 1: if `(σ, τ)` is optimal and `algoBifurcationFlaggedPairs C δ σ τ`
is nonempty, then `passesBifurcationCriterion C δ` holds. -/
theorem passesBifurcationCriterion_of_flagged_nonempty {N : ℕ}
    {C : Fin N → Fin N → ℝ} {δ : ℝ} {σ τ : Equiv.Perm (Fin N)}
    (hopt : IsOptimalPairMatch C σ τ) (hne : (algoBifurcationFlaggedPairs C δ σ τ).Nonempty) :
    passesBifurcationCriterion C δ := by
  obtain ⟨_, _, i, σ', τ', _, hlt, _⟩ := hne
  have hnot_mem' : ¬∃ k : Fin N, σ' k = σ i ∧ τ' k = τ i := by
    intro hmem
    rw [extendedPairLoss_prohibitEntry_eq_top_of_mem C (σ i) (τ i) hmem] at hlt
    exact not_top_lt hlt
  rw [extendedPairLoss_prohibitEntry_eq_coe_of_not_mem C (σ i) (τ i) hnot_mem',
    WithTop.coe_lt_coe] at hlt
  let ρ₀ : Equiv.Perm (Fin N) := σ.symm.trans τ
  let ρ' : Equiv.Perm (Fin N) := σ'.symm.trans τ'
  have hρ_ne : ρ' ≠ ρ₀ := by
    intro heq
    refine hnot_mem' ⟨σ'.symm (σ i), σ'.apply_symm_apply (σ i), ?_⟩
    have hval := DFunLike.congr_fun heq (σ i)
    simpa [ρ', ρ₀] using hval
  have hloss₀ : matrixPairLoss C σ τ = minPairLoss C :=
    (isOptimalPairMatch_iff_eq_minPairLoss C σ τ).mp hopt
  have hopt₀ : IsOptimalPairMatch C 1 ρ₀ := by
    rw [isOptimalPairMatch_iff_eq_minPairLoss, ← hloss₀]
    simpa [ρ₀, Equiv.Perm.mul_def] using matrixPairLoss_mul_right C σ τ σ⁻¹
  have hloss' : matrixPairLoss C 1 ρ' = matrixPairLoss C σ' τ' := by
    simpa [ρ', Equiv.Perm.mul_def] using matrixPairLoss_mul_right C σ' τ' σ'⁻¹
  rw [passesBifurcationCriterion_iff, ← hloss₀]
  exact (le_secondBestPairLoss_of_optimal C hopt₀ hρ_ne).trans_lt
    (WithTop.coe_lt_coe.mpr (hloss'.trans_lt hlt))

/-- Exact characterization of when Algorithm 1 flags at least one bifurcation pair. -/
theorem algoBifurcationFlaggedPairs_nonempty_iff {N : ℕ}
    {C : Fin N → Fin N → ℝ} {δ : ℝ} {σ τ : Equiv.Perm (Fin N)}
    (hopt : IsOptimalPairMatch C σ τ) :
    (algoBifurcationFlaggedPairs C δ σ τ).Nonempty ↔ passesBifurcationCriterion C δ :=
  ⟨passesBifurcationCriterion_of_flagged_nonempty hopt,
    exists_flagged_pair_of_passesBifurcationCriterion hopt⟩

/-! ### Unbalanced bifurcation flagging limitation -/

/-- Replace entry `(r, c)` of rectangular `C : Fin N₁ → Fin N₂ → ℝ` with `⊤ : WithTop ℝ`. -/
def prohibitUnbalancedEntry {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ) (r : Fin N₁)
    (c : Fin N₂) : Fin N₁ → Fin N₂ → WithTop ℝ :=
  fun u v ↦ if u = r ∧ v = c then ⊤ else (C u v : WithTop ℝ)

lemma prohibitUnbalancedEntry_def {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ) (r : Fin N₁)
    (c : Fin N₂) : prohibitUnbalancedEntry C r c =
      fun u v ↦ if u = r ∧ v = c then ⊤ else (C u v : WithTop ℝ) := rfl

@[simp, grind =]
lemma prohibitUnbalancedEntry_apply {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ) (r : Fin N₁)
    (c : Fin N₂) (u : Fin N₁) (v : Fin N₂) : prohibitUnbalancedEntry C r c u v =
      if u = r ∧ v = c then ⊤ else (C u v : WithTop ℝ) := rfl

/-- Total extended-real unbalanced pair loss over `min N₁ N₂` matched pairs in `WithTop ℝ`. -/
def extendedUnbalancedPairLoss {N₁ N₂ : ℕ} (C' : Fin N₁ → Fin N₂ → WithTop ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : WithTop ℝ :=
  ∑ i : Fin (min N₁ N₂),
    C' (σ (Fin.castLE (Nat.min_le_left _ _) i)) (τ (Fin.castLE (Nat.min_le_right _ _) i))

lemma extendedUnbalancedPairLoss_def {N₁ N₂ : ℕ} (C' : Fin N₁ → Fin N₂ → WithTop ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) :
    extendedUnbalancedPairLoss C' σ τ = ∑ i : Fin (min N₁ N₂),
      C' (σ (Fin.castLE (Nat.min_le_left _ _) i)) (τ (Fin.castLE (Nat.min_le_right _ _) i)) := rfl

@[simp, grind =]
lemma extendedUnbalancedPairLoss_apply {N₁ N₂ : ℕ} (C' : Fin N₁ → Fin N₂ → WithTop ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) :
    extendedUnbalancedPairLoss C' σ τ = ∑ i : Fin (min N₁ N₂),
      C' (σ (Fin.castLE (Nat.min_le_left _ _) i)) (τ (Fin.castLE (Nat.min_le_right _ _) i)) := rfl

/-- A pair `(σ', τ')` is optimal for rectangular `C` with `(r, c)` prohibited if it minimizes
`extendedUnbalancedPairLoss (prohibitUnbalancedEntry C r c)`. -/
def IsOptimalProhibitedUnbalancedMatch {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (r : Fin N₁) (c : Fin N₂) (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)) : Prop :=
  ∀ (σ'' : Equiv.Perm (Fin N₁)) (τ'' : Equiv.Perm (Fin N₂)),
    extendedUnbalancedPairLoss (prohibitUnbalancedEntry C r c) σ' τ' ≤
      extendedUnbalancedPairLoss (prohibitUnbalancedEntry C r c) σ'' τ''

lemma isOptimalProhibitedUnbalancedMatch_def {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (r : Fin N₁) (c : Fin N₂) (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)) :
    IsOptimalProhibitedUnbalancedMatch C r c σ' τ' ↔
      ∀ (σ'' : Equiv.Perm (Fin N₁)) (τ'' : Equiv.Perm (Fin N₂)),
        extendedUnbalancedPairLoss (prohibitUnbalancedEntry C r c) σ' τ' ≤
          extendedUnbalancedPairLoss (prohibitUnbalancedEntry C r c) σ'' τ'' := Iff.rfl

@[simp, grind =]
lemma isOptimalProhibitedUnbalancedMatch_iff {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ)
    (r : Fin N₁) (c : Fin N₂) (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)) :
    IsOptimalProhibitedUnbalancedMatch C r c σ' τ' ↔
      ∀ (σ'' : Equiv.Perm (Fin N₁)) (τ'' : Equiv.Perm (Fin N₂)),
        extendedUnbalancedPairLoss (prohibitUnbalancedEntry C r c) σ' τ' ≤
          extendedUnbalancedPairLoss (prohibitUnbalancedEntry C r c) σ'' τ'' := Iff.rfl

/-- Unbalanced generalization of Algorithm 1, looping
over the `min N₁ N₂` matched pairs `(σ i, τ i)` and flagging matched pairs omitted by a
near-optimal prohibited unbalanced match. -/
def unbalancedAlgoFlaggedPairs {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ) (δ : ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) : Set (Fin N₁ × Fin N₂) :=
  {p | (∃ k : Fin (min N₁ N₂),
        σ (Fin.castLE (Nat.min_le_left _ _) k) = p.1 ∧
        τ (Fin.castLE (Nat.min_le_right _ _) k) = p.2) ∧
      ∃ (i : Fin (min N₁ N₂)) (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)),
        IsOptimalProhibitedUnbalancedMatch C (σ (Fin.castLE (Nat.min_le_left _ _) i))
          (τ (Fin.castLE (Nat.min_le_right _ _) i)) σ' τ' ∧
        extendedUnbalancedPairLoss (prohibitUnbalancedEntry C
          (σ (Fin.castLE (Nat.min_le_left _ _) i))
          (τ (Fin.castLE (Nat.min_le_right _ _) i))) σ' τ' <
          (((1 + δ) * unbalancedPairLoss C σ τ : ℝ) : WithTop ℝ) ∧
        ¬∃ k : Fin (min N₁ N₂),
          σ' (Fin.castLE (Nat.min_le_left _ _) k) = p.1 ∧
          τ' (Fin.castLE (Nat.min_le_right _ _) k) = p.2}

lemma unbalancedAlgoFlaggedPairs_def {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ) (δ : ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) :
    unbalancedAlgoFlaggedPairs C δ σ τ = {p |
      (∃ k : Fin (min N₁ N₂),
        σ (Fin.castLE (Nat.min_le_left _ _) k) = p.1 ∧
        τ (Fin.castLE (Nat.min_le_right _ _) k) = p.2) ∧
      ∃ (i : Fin (min N₁ N₂)) (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)),
        IsOptimalProhibitedUnbalancedMatch C (σ (Fin.castLE (Nat.min_le_left _ _) i))
          (τ (Fin.castLE (Nat.min_le_right _ _) i)) σ' τ' ∧
        extendedUnbalancedPairLoss (prohibitUnbalancedEntry C
          (σ (Fin.castLE (Nat.min_le_left _ _) i))
          (τ (Fin.castLE (Nat.min_le_right _ _) i))) σ' τ' <
          (((1 + δ) * unbalancedPairLoss C σ τ : ℝ) : WithTop ℝ) ∧
        ¬∃ k : Fin (min N₁ N₂),
          σ' (Fin.castLE (Nat.min_le_left _ _) k) = p.1 ∧
          τ' (Fin.castLE (Nat.min_le_right _ _) k) = p.2} := rfl

@[simp, grind =]
lemma mem_unbalancedAlgoFlaggedPairs {N₁ N₂ : ℕ} (C : Fin N₁ → Fin N₂ → ℝ) (δ : ℝ)
    (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) (p : Fin N₁ × Fin N₂) :
    p ∈ unbalancedAlgoFlaggedPairs C δ σ τ ↔
      (∃ k : Fin (min N₁ N₂),
        σ (Fin.castLE (Nat.min_le_left _ _) k) = p.1 ∧
        τ (Fin.castLE (Nat.min_le_right _ _) k) = p.2) ∧
      ∃ (i : Fin (min N₁ N₂)) (σ' : Equiv.Perm (Fin N₁)) (τ' : Equiv.Perm (Fin N₂)),
        IsOptimalProhibitedUnbalancedMatch C (σ (Fin.castLE (Nat.min_le_left _ _) i))
          (τ (Fin.castLE (Nat.min_le_right _ _) i)) σ' τ' ∧
        extendedUnbalancedPairLoss (prohibitUnbalancedEntry C
          (σ (Fin.castLE (Nat.min_le_left _ _) i))
          (τ (Fin.castLE (Nat.min_le_right _ _) i))) σ' τ' <
          (((1 + δ) * unbalancedPairLoss C σ τ : ℝ) : WithTop ℝ) ∧
        ¬∃ k : Fin (min N₁ N₂),
          σ' (Fin.castLE (Nat.min_le_left _ _) k) = p.1 ∧
          τ' (Fin.castLE (Nat.min_le_right _ _) k) = p.2 := Iff.rfl

private lemma extendedUnbalancedPairLoss_eq_extendedPairLoss {N : ℕ}
    (C' : Fin N → Fin N → WithTop ℝ) (σ τ : Equiv.Perm (Fin N)) :
    extendedUnbalancedPairLoss C' σ τ = extendedPairLoss C' σ τ := by
  simp only [extendedUnbalancedPairLoss_apply, extendedPairLoss_apply]
  refine Finset.sum_equiv (Fin.castOrderIso (Nat.min_self N)).toEquiv (fun _ ↦ by simp)
    (fun _ _ ↦ by dsimp; congr 2)

/-- In the balanced case `N₁ = N₂ = N`, `unbalancedAlgoFlaggedPairs` coincides with
`algoBifurcationFlaggedPairs`. -/
theorem unbalancedAlgoFlaggedPairs_eq_algoBifurcationFlaggedPairs {N : ℕ}
    (C : Fin N → Fin N → ℝ) (δ : ℝ) (σ τ : Equiv.Perm (Fin N)) :
    unbalancedAlgoFlaggedPairs C δ σ τ = algoBifurcationFlaggedPairs C δ σ τ := by
  have hproh : ∀ r c : Fin N, prohibitUnbalancedEntry C r c = prohibitEntry C r c := fun _ _ ↦ rfl
  ext p
  simp only [mem_unbalancedAlgoFlaggedPairs, mem_algoBifurcationFlaggedPairs,
    isOptimalProhibitedUnbalancedMatch_iff, isOptimalProhibitedMatch_iff,
    unbalancedPairLoss_eq_matrixPairLoss, extendedUnbalancedPairLoss_eq_extendedPairLoss, hproh]
  have hcast : ∀ (α β : Equiv.Perm (Fin N)) (u v : Fin N),
      (∃ k : Fin (min N N), α (Fin.castLE (Nat.min_le_left _ _) k) = u ∧
        β (Fin.castLE (Nat.min_le_right _ _) k) = v) ↔ (∃ k : Fin N, α k = u ∧ β k = v) :=
    fun α β u v ↦ ⟨fun ⟨k, h1, h2⟩ ↦ ⟨Fin.castLE (Nat.min_le_left _ _) k, h1, by
        simpa [Fin.ext_iff] using h2⟩,
      fun ⟨k, h1, h2⟩ ↦ ⟨⟨k.1, by omega⟩, by simpa using h1, by simpa using h2⟩⟩
  refine and_congr (hcast σ τ p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨i, σ', τ', hopt, hlt, hnot⟩
    refine ⟨Fin.castLE (Nat.min_le_left _ _) i, σ', τ', ?_, ?_,
      (hcast σ' τ' p.1 p.2).not.mp hnot⟩
    · simpa [Fin.ext_iff] using hopt
    · simpa [Fin.ext_iff] using hlt
  · rintro ⟨i, σ', τ', hopt, hlt, hnot⟩
    refine ⟨⟨i.1, by omega⟩, σ', τ', ?_, ?_, (hcast σ' τ' p.1 p.2).not.mpr hnot⟩
    · simpa [Fin.ext_iff] using hopt
    · simpa [Fin.ext_iff] using hlt

/-- Limitation of `\label{rem:unbalancedbifurcation}` (left-migrating eigenvalues): if
`min N₁ N₂ ≤ i.1`, then `(σ i, v)` is never flagged by `unbalancedAlgoFlaggedPairs`. -/
theorem unmatched_left_notMem_unbalancedAlgoFlaggedPairs {N₁ N₂ : ℕ}
    (C : Fin N₁ → Fin N₂ → ℝ) (δ : ℝ) (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂))
    {i : Fin N₁} (hi : min N₁ N₂ ≤ i.1) :
    ∀ v : Fin N₂, (σ i, v) ∉ unbalancedAlgoFlaggedPairs C δ σ τ := by
  intro v hp
  obtain ⟨⟨k, hk1, _⟩, _⟩ := (mem_unbalancedAlgoFlaggedPairs C δ σ τ (σ i, v)).mp hp
  have hlt : (Fin.castLE (Nat.min_le_left _ _) k).1 < min N₁ N₂ := k.isLt
  rw [σ.injective hk1] at hlt; omega

/-- Limitation of `\label{rem:unbalancedbifurcation}` (right-migrating eigenvalues): if
`min N₁ N₂ ≤ j.1`, then `(u, τ j)` is never flagged by `unbalancedAlgoFlaggedPairs`. -/
theorem unmatched_right_notMem_unbalancedAlgoFlaggedPairs {N₁ N₂ : ℕ}
    (C : Fin N₁ → Fin N₂ → ℝ) (δ : ℝ) (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂))
    {j : Fin N₂} (hj : min N₁ N₂ ≤ j.1) :
    ∀ u : Fin N₁, (u, τ j) ∉ unbalancedAlgoFlaggedPairs C δ σ τ := by
  intro u hp
  obtain ⟨⟨k, _, hk2⟩, _⟩ := (mem_unbalancedAlgoFlaggedPairs C δ σ τ (u, τ j)).mp hp
  have hlt : (Fin.castLE (Nat.min_le_right _ _) k).1 < min N₁ N₂ := k.isLt
  rw [τ.injective hk2] at hlt; omega

end Papers.arxiv_2308_05335
