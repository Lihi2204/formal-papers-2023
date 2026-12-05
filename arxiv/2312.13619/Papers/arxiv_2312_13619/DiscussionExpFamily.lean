module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Tilted
public import Papers.arxiv_2312_13619.Axiomatic
public import Papers.arxiv_2312_13619.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential Family Synthesis and Motivation-Switching

Formalization of Section 8 (§§8.1–8.2) of Ian Hamilton, Nicholas Tawn, and David Firth,
*The many routes to the ubiquitous Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07):
the synthesis of the Bradley–Terry model as an affine canonical submodel of the pairwise
comparison exponential family, the recovery of the retrodictive criterion as the canonical
"observed equals expected" stationarity condition, the exponential-tilting bridge on a binary
outcome measure, and motivation-switching extensions to points-based tournament scoring with ties
and variable-size spherical race result vectors.

## Main declarations

- **§8.1 Exponential family synthesis**:
  - `expFamilyLogLik`, `expFamily_hasDerivAt_coord`, `expFamily_coord_deriv_zero_iff`,
    `expFamily_stationary_iff`: general exponential family log-likelihood `l(θ) = ⟨y, θ⟩ - k(θ)`
    and coordinatewise stationarity `y = ∇k(θ)`.
  - `pairwiseCanonParam`, `pairwiseCumulant`, `pairwiseExpFamilyLogLik`,
    `pairwiseExpFamilyLogLik_eq_canon`, `pairwiseExpFamilyLogLik_eq_expFamilyLogLik`:
    canonical log-odds parameterization of the pairwise comparison log-likelihood.
  - `submodelLogLik`, `submodelLogLik_eq`, `submodelLogLik_zero_offset`: affine canonical
    submodel `θ = a + X *ᵥ β`.
  - `btDesignMatrix`, `btDesignMulVec`, `btSubmodelCumulant`, `btSubmodelLogLik`,
    `pairwiseExpFamilyLogLik_btLogProb_eq_btSubmodelLogLik`,
    `hasDerivAt_btSubmodelCumulant_coord`, `hasDerivAt_btSubmodelLogLik_coord`,
    `hasDerivAt_btSubmodelLogLik_zero_iff_retrodictive`: Bradley–Terry affine submodel and
    equivalence of log-likelihood stationarity with the retrodictive criterion.
  - `bernoulliBaseMeasure`, `mgf_id_bernoulliBaseMeasure`, `cgf_id_bernoulliBaseMeasure`,
    `deriv_cgf_id_bernoulliBaseMeasure`, `integral_tilted_id_bernoulliBaseMeasure`,
    `integral_tilted_btLogProb`: exponential-tilting realization of `Real.sigmoid` and
    `btLogProb` via `MeasureTheory.Measure.tilted` and `ProbabilityTheory.integral_tilted_mul_self`.
- **§8.2 Motivation-switching**:
  - `pointsTotal`, `pointsTotal_davidson`, `pointsTotal_firthAlt3`, `pointsTotal_cycleSwapMatrix`:
    points sufficiency for win/draw tournament data (covering Davidson's `(2, 1)` ties model and
    Firth's `(3, 1)` alt-3 model) and invariance under 3-cycle win and draw swaps.
  - `raceResultVec`, `sum_raceResultVec_eq_zero`, `norm_raceResultVec`,
    `raceResultVec_pair_eq_mcCullaghVec`, `sum_sq_norm_sub_raceResultVec`,
    `sum_sq_norm_sub_raceResultVec_le_iff`: variable-size standardized race vectors on the unit
    sphere, consistency with McCullagh's pairwise unit vectors, and equivalence of cumulative
    squared Euclidean distance minimization to inner-product maximization.
-/

public section

namespace Papers.arxiv_2312_13619

open Matrix ProbabilityTheory MeasureTheory
open scoped Matrix InnerProductSpace

/-! ### §8.1 Exponential family synthesis -/

section GeneralExpFamily

/-- General exponential family log-likelihood `l(θ) = ∑ e, y e * θ e - k(θ)` with canonical
statistic `y`, canonical parameter `θ`, and cumulant function `k`. -/
noncomputable def expFamilyLogLik {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (k : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ :=
  (∑ e, y e * θ e) - k θ

/-- Definitional unfolding of `expFamilyLogLik`. -/
theorem expFamilyLogLik_def {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (k : (ι → ℝ) → ℝ) (θ : ι → ℝ) :
    expFamilyLogLik y k θ = (∑ e, y e * θ e) - k θ := by
  rfl

private lemma sum_mul_update_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y θ : ι → ℝ) (e : ι) (t : ℝ) :
    (∑ i, y i * Function.update θ e (θ e + t) i) = (∑ i, y i * θ i) + y e * t := by
  have hsingle : ∀ i : ι,
      y i * Function.update θ e (θ e + t) i = y i * θ i + if i = e then y e * t else 0 := by
    intro i
    by_cases hi : i = e
    · subst hi; simp [mul_add]
    · simp [hi]
  simp_rw [hsingle, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Directional derivative of `expFamilyLogLik y k` along coordinate `e` at `θ` equals
`y e - grad_e` whenever `k` has directional derivative `grad_e` along coordinate `e`. -/
theorem expFamily_hasDerivAt_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {k : (ι → ℝ) → ℝ} (θ : ι → ℝ) (e : ι) {grad_e : ℝ}
    (hk : HasDerivAt (fun t ↦ k (Function.update θ e (θ e + t))) grad_e 0) :
    HasDerivAt (fun t ↦ expFamilyLogLik y k (Function.update θ e (θ e + t)))
      (y e - grad_e) 0 := by
  have hlin : HasDerivAt (fun t ↦ (∑ i, y i * θ i) + y e * t) (y e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (y e)).const_add (∑ i, y i * θ i)
  have hfun : (fun t ↦ expFamilyLogLik y k (Function.update θ e (θ e + t))) =
      fun t ↦ ((∑ i, y i * θ i) + y e * t) - k (Function.update θ e (θ e + t)) := by
    ext t
    rw [expFamilyLogLik_def, sum_mul_update_add]
  rw [hfun]
  exact hlin.sub hk

/-- Coordinate `e` of `expFamilyLogLik y k` is stationary at `θ` if and only if the canonical
statistic `y e` equals the coordinate derivative `grad_e` of the cumulant function. -/
theorem expFamily_coord_deriv_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {k : (ι → ℝ) → ℝ} (θ : ι → ℝ) (e : ι) {grad_e : ℝ}
    (hk : HasDerivAt (fun t ↦ k (Function.update θ e (θ e + t))) grad_e 0) :
    HasDerivAt (fun t ↦ expFamilyLogLik y k (Function.update θ e (θ e + t))) 0 0 ↔
      y e = grad_e := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := (expFamily_hasDerivAt_coord y θ e hk).unique h
    linarith
  · simpa [h] using expFamily_hasDerivAt_coord y θ e hk

/-- Full coordinatewise stationarity `0 = ∇l(θ)` of an exponential family log-likelihood is
equivalent to the "observed equals expected" equation `y = grad`. -/
theorem expFamily_stationary_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {k : (ι → ℝ) → ℝ} (θ : ι → ℝ) (grad : ι → ℝ)
    (hk : ∀ e, HasDerivAt (fun t ↦ k (Function.update θ e (θ e + t))) (grad e) 0) :
    (∀ e, HasDerivAt (fun t ↦ expFamilyLogLik y k (Function.update θ e (θ e + t))) 0 0) ↔
      y = grad := by
  simp_rw [fun e ↦ expFamily_coord_deriv_zero_iff y θ e (hk e), funext_iff]

end GeneralExpFamily

section PairwiseExpFamily

/-- Canonical log-odds parameter `θ_{ij} = log (p_{ij} / (1 - p_{ij}))` of the pairwise
comparison exponential family. -/
noncomputable def pairwiseCanonParam {ι : Type*} (p : ι → ι → ℝ) (i j : ι) : ℝ :=
  Real.log (p i j / (1 - p i j))

/-- Definitional unfolding of `pairwiseCanonParam`. -/
theorem pairwiseCanonParam_def {ι : Type*} (p : ι → ι → ℝ) (i j : ι) :
    pairwiseCanonParam p i j = Real.log (p i j / (1 - p i j)) := by
  rfl

/-- Under Bradley–Terry log-strengths `lam`, `pairwiseCanonParam (btLogProb lam) i j` equals
`lam i - lam j`. -/
@[simp]
theorem pairwiseCanonParam_btLogProb {ι : Type*} (lam : ι → ℝ) (i j : ι) :
    pairwiseCanonParam (btLogProb lam) i j = lam i - lam j :=
  log_btLogProb_div_one_sub lam i j

/-- Cumulant function `(1 / 2) ∑ i, ∑ j, M i j * log (1 + exp (θ i j))` of the pairwise
comparison exponential family. -/
noncomputable def pairwiseCumulant {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (θ : ι → ι → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i, ∑ j, M i j * Real.log (1 + Real.exp (θ i j))

/-- Definitional unfolding of `pairwiseCumulant`. -/
theorem pairwiseCumulant_def {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (θ : ι → ι → ℝ) :
    pairwiseCumulant M θ = (2 : ℝ)⁻¹ * ∑ i, ∑ j, M i j * Real.log (1 + Real.exp (θ i j)) := by
  rfl

/-- Pairwise comparison log-likelihood up to an additive binomial constant:
`∑_{i < j} (C i j * log (p i j / (1 - p i j)) + matchMatrix C i j * log (1 - p i j))`. -/
noncomputable def pairwiseExpFamilyLogLik {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
    (C i j * Real.log (p i j / (1 - p i j)) + matchMatrix C i j * Real.log (1 - p i j))

/-- Definitional unfolding of `pairwiseExpFamilyLogLik`. -/
theorem pairwiseExpFamilyLogLik_def {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → ℝ) :
    pairwiseExpFamilyLogLik C p =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        (C i j * Real.log (p i j / (1 - p i j)) + matchMatrix C i j * Real.log (1 - p i j)) := by
  rfl

/-- `pairwiseExpFamilyLogLik` coincides with `btPairwiseLogLikelihood`. -/
theorem pairwiseExpFamilyLogLik_eq_btPairwiseLogLikelihood {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → ℝ) :
    pairwiseExpFamilyLogLik C p = btPairwiseLogLikelihood C p := by
  rw [pairwiseExpFamilyLogLik_def, btPairwiseLogLikelihood_def]

/-- Canonical exponential family rewriting of the pairwise comparison log-likelihood:
`l(θ) = (1 / 2) ∑ i, ∑ j, C i j * θ i j - pairwiseCumulant (matchMatrix C) θ` where
`θ = pairwiseCanonParam p`. -/
theorem pairwiseExpFamilyLogLik_eq_canon {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, C i i = 0)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1)
    (hp_sum : ∀ i j, p i j + p j i = 1) :
    pairwiseExpFamilyLogLik C p =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, C i j * pairwiseCanonParam p i j -
        pairwiseCumulant (matchMatrix C) (pairwiseCanonParam p) := by
  let g : Fin n → Fin n → ℝ := fun i j ↦ C i j * Real.log (p i j) + C j i * Real.log (p j i)
  have hgsym : ∀ i j, g i j = g j i := fun i j ↦ by simp only [g]; ring
  have hgdiag : ∀ i, g i i = 0 := fun i ↦ by simp only [g, hdiag i, zero_mul, add_zero]
  have hord : pairwiseExpFamilyLogLik C p =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, (C i j * Real.log (p i j) + C j i * Real.log (p j i)) := by
    rw [pairwiseExpFamilyLogLik_eq_btPairwiseLogLikelihood,
      btPairwiseLogLikelihood_eq_ordered C hp hp_sum]
    exact sum_fin_lt_eq_half_sum hgsym hgdiag
  have hterm : ∀ i j,
      C i j * pairwiseCanonParam p i j -
        matchMatrix C i j * Real.log (1 + Real.exp (pairwiseCanonParam p i j)) =
      C i j * Real.log (p i j) + C j i * Real.log (p j i) := by
    intro i j
    have hsub : 1 - p i j = p j i := by linarith [hp_sum i j]
    have hlog : pairwiseCanonParam p i j = Real.log (p i j) - Real.log (p j i) := by
      rw [pairwiseCanonParam_def, hsub, Real.log_div (hp i j).1.ne' (hp j i).1.ne']
    have hexp : 1 + Real.exp (pairwiseCanonParam p i j) = (p j i)⁻¹ := by
      rw [pairwiseCanonParam_def, hsub, Real.exp_log (div_pos (hp i j).1 (hp j i).1)]
      have hpji : p j i ≠ 0 := (hp j i).1.ne'
      field_simp [hpji]
      linarith [hp_sum i j]
    rw [hexp, hlog, Real.log_inv, matchMatrix_apply]
    ring
  rw [hord, pairwiseCumulant_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (hterm i j).symm

/-- `pairwiseExpFamilyLogLik C p` expressed directly via `expFamilyLogLik` with canonical
statistic `(i, j) ↦ (1 / 2) * C i j` and cumulant `pairwiseCumulant (matchMatrix C)`. -/
theorem pairwiseExpFamilyLogLik_eq_expFamilyLogLik {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, C i i = 0)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1)
    (hp_sum : ∀ i j, p i j + p j i = 1) :
    pairwiseExpFamilyLogLik C p =
      expFamilyLogLik (fun e : Fin n × Fin n ↦ (2 : ℝ)⁻¹ * C e.1 e.2)
        (fun θ : Fin n × Fin n → ℝ ↦ pairwiseCumulant (matchMatrix C) (Function.curry θ))
        (Function.uncurry (pairwiseCanonParam p)) := by
  rw [pairwiseExpFamilyLogLik_eq_canon hdiag hp hp_sum, expFamilyLogLik_def,
    Fintype.sum_prod_type]
  have hcur : Function.curry (Function.uncurry (pairwiseCanonParam p)) = pairwiseCanonParam p :=
    Function.curry_uncurry _
  rw [hcur]
  simp only [Function.uncurry_apply_pair, mul_assoc, ← Finset.mul_sum]

end PairwiseExpFamily

section AffineSubmodel

/-- Affine canonical submodel log-likelihood `expFamilyLogLik y k (a + X *ᵥ β)` under the
affine reparameterization `θ = a + X *ᵥ β`. -/
noncomputable def submodelLogLik {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : ι → ℝ) (k : (ι → ℝ) → ℝ) (a : ι → ℝ) (X : Matrix ι κ ℝ) (β : κ → ℝ) : ℝ :=
  expFamilyLogLik y k (a + X *ᵥ β)

/-- Definitional unfolding of `submodelLogLik`. -/
theorem submodelLogLik_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : ι → ℝ) (k : (ι → ℝ) → ℝ) (a : ι → ℝ) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    submodelLogLik y k a X β = expFamilyLogLik y k (a + X *ᵥ β) := by
  rfl

/-- Canonical submodel identity: `submodelLogLik y k a X β` expands to
`∑ e, y e * a e + ∑ j, ((Xᵀ *ᵥ y) j) * β j - k (a + X *ᵥ β)`. -/
theorem submodelLogLik_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : ι → ℝ) (k : (ι → ℝ) → ℝ) (a : ι → ℝ) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    submodelLogLik y k a X β =
      (∑ e, y e * a e) + (∑ j, ((Xᵀ *ᵥ y) j) * β j) - k (a + X *ᵥ β) := by
  rw [submodelLogLik_def, expFamilyLogLik_def]
  have hlin : (∑ e, y e * (a + X *ᵥ β) e) =
      (∑ e, y e * a e) + ∑ j, ((Xᵀ *ᵥ y) j) * β j := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_)
    ring
  rw [hlin]

/-- When the offset `a = 0`, `submodelLogLik` reduces directly to an exponential family with
canonical statistic `Xᵀ *ᵥ y` and cumulant `b ↦ k (X *ᵥ b)`. -/
theorem submodelLogLik_zero_offset {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : ι → ℝ) (k : (ι → ℝ) → ℝ) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    submodelLogLik y k 0 X β =
      expFamilyLogLik (Xᵀ *ᵥ y) (fun b ↦ k (X *ᵥ b)) β := by
  rw [submodelLogLik_eq, expFamilyLogLik_def, zero_add]
  simp

end AffineSubmodel

section BTSubmodel

/-- Directed pairwise comparison design matrix `X` indexed by `(ι × ι) × ι` with entries
`X (i, j) k = δ_{ik} - δ_{jk}`. -/
noncomputable def btDesignMatrix {ι : Type*} [DecidableEq ι] : Matrix (ι × ι) ι ℝ :=
  Matrix.of fun e k ↦ (if e.1 = k then 1 else 0) - (if e.2 = k then 1 else 0)

/-- Definitional unfolding of `btDesignMatrix`. -/
theorem btDesignMatrix_def {ι : Type*} [DecidableEq ι] :
    (btDesignMatrix : Matrix (ι × ι) ι ℝ) =
      Matrix.of fun e k ↦ (if e.1 = k then 1 else 0) - (if e.2 = k then 1 else 0) := by
  rfl

/-- Action of the Bradley–Terry design matrix on log-strengths `lam`:
`btDesignMulVec lam i j = lam i - lam j`. -/
def btDesignMulVec {ι : Type*} (lam : ι → ℝ) (i j : ι) : ℝ :=
  lam i - lam j

/-- Definitional unfolding of `btDesignMulVec`. -/
theorem btDesignMulVec_def {ι : Type*} (lam : ι → ℝ) (i j : ι) :
    btDesignMulVec lam i j = lam i - lam j := by
  rfl

/-- Multiplying `btDesignMatrix` by `lam` yields `btDesignMulVec lam`. -/
theorem btDesignMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (e : ι × ι) :
    (btDesignMatrix *ᵥ lam) e = btDesignMulVec lam e.1 e.2 := by
  simp [btDesignMatrix_def, mulVec, dotProduct, btDesignMulVec_def, sub_mul]

/-- The transpose of `btDesignMatrix` maps `(i, j) ↦ (1 / 2) * C i j` to
`(1 / 2) * (rowWins C k - colLosses C k)`. -/
theorem btDesignMatrix_transpose_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (k : ι) :
    ((btDesignMatrix : Matrix (ι × ι) ι ℝ)ᵀ *ᵥ fun e ↦ (2 : ℝ)⁻¹ * C e.1 e.2) k =
      (2 : ℝ)⁻¹ * (rowWins C k - colLosses C k) := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, btDesignMatrix_def, Matrix.of_apply,
    Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have h1 : (∑ i : ι, ∑ j : ι, if i = k then (2 : ℝ)⁻¹ * C i j else 0) =
      (2 : ℝ)⁻¹ * rowWins C k := by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [rowWins_def, Finset.mul_sum]
  have h2 : (∑ i : ι, ∑ j : ι, if j = k then (2 : ℝ)⁻¹ * C i j else 0) =
      (2 : ℝ)⁻¹ * colLosses C k := by
    rw [Finset.sum_comm, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [colLosses_def, Finset.mul_sum]
  rw [h1, h2]
  ring

/-- Bradley–Terry submodel cumulant function
`(1 / 2) ∑ i, ∑ j, M i j * (lam i + log (1 + exp (lam i - lam j)))`. -/
noncomputable def btSubmodelCumulant {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (lam : ι → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i, ∑ j, M i j * (lam i + Real.log (1 + Real.exp (lam i - lam j)))

/-- Definitional unfolding of `btSubmodelCumulant`. -/
theorem btSubmodelCumulant_def {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (lam : ι → ℝ) :
    btSubmodelCumulant M lam =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, M i j * (lam i + Real.log (1 + Real.exp (lam i - lam j))) := by
  rfl

/-- Bradley–Terry submodel log-likelihood
`l(lam) = ∑ i, rowWins C i * lam i - btSubmodelCumulant (matchMatrix C) lam`
with canonical statistic `rowWins C` and canonical parameter `lam`. -/
noncomputable def btSubmodelLogLik {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (lam : ι → ℝ) : ℝ :=
  (∑ i, rowWins C i * lam i) - btSubmodelCumulant (matchMatrix C) lam

/-- Definitional unfolding of `btSubmodelLogLik`. -/
theorem btSubmodelLogLik_def {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (lam : ι → ℝ) :
    btSubmodelLogLik C lam =
      (∑ i, rowWins C i * lam i) - btSubmodelCumulant (matchMatrix C) lam := by
  rfl

/-- `btSubmodelLogLik C lam` coincides with
`expFamilyLogLik (rowWins C) (btSubmodelCumulant (matchMatrix C)) lam`. -/
theorem btSubmodelLogLik_eq_expFamilyLogLik {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (lam : ι → ℝ) :
    btSubmodelLogLik C lam =
      expFamilyLogLik (rowWins C) (btSubmodelCumulant (matchMatrix C)) lam := by
  rfl

/-- Evaluating the pairwise comparison exponential family log-likelihood at `btLogProb lam`
yields the Bradley–Terry submodel log-likelihood `btSubmodelLogLik C lam`. -/
theorem pairwiseExpFamilyLogLik_btLogProb_eq_btSubmodelLogLik {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, C i i = 0) (lam : Fin n → ℝ) :
    pairwiseExpFamilyLogLik C (btLogProb lam) = btSubmodelLogLik C lam := by
  rw [pairwiseExpFamilyLogLik_eq_canon hdiag (fun i j ↦ btLogProb_mem_Ioo lam i j)
    (fun i j ↦ btLogProb_add_swap lam i j)]
  simp only [pairwiseCanonParam_btLogProb, pairwiseCumulant_def, btSubmodelLogLik_def,
    btSubmodelCumulant_def]
  have hlin : (2 : ℝ)⁻¹ * ∑ i, ∑ j, C i j * (lam i - lam j) =
      (∑ i, rowWins C i * lam i) -
        (2 : ℝ)⁻¹ * ∑ i, ∑ j, matchMatrix C i j * lam i := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, C i j * (lam i - lam j)) =
        (∑ i : Fin n, rowWins C i * lam i) - ∑ i : Fin n, colLosses C i * lam i := by
      simp only [mul_sub, Finset.sum_sub_distrib, rowWins_def, colLosses_def, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ C i j * lam j)]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, matchMatrix C i j * lam i) =
        (∑ i : Fin n, rowWins C i * lam i) + ∑ i : Fin n, colLosses C i * lam i := by
      simp only [matchMatrix_apply, add_mul, Finset.sum_add_distrib, rowWins_def, colLosses_def,
        Finset.sum_mul]
    rw [h1, h2]
    ring
  rw [hlin]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private lemma hasDerivAt_btSubmodelTerm {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℝ) (lam : ι → ℝ) (k i j : ι) :
    HasDerivAt
      (fun t ↦ M i j * (Function.update lam k (lam k + t) i +
        Real.log (1 + Real.exp (Function.update lam k (lam k + t) i -
          Function.update lam k (lam k + t) j))))
      (M i j * ((if i = k then 1 else 0) +
        btLogProb lam i j * ((if i = k then 1 else 0) - (if j = k then 1 else 0)))) 0 := by
  have hi : HasDerivAt (fun t ↦ Function.update lam k (lam k + t) i)
      (if i = k then 1 else 0) 0 := by
    by_cases hik : i = k
    · subst hik
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (lam i)
    · simp [hik, hasDerivAt_const]
  have hj : HasDerivAt (fun t ↦ Function.update lam k (lam k + t) j)
      (if j = k then 1 else 0) 0 := by
    by_cases hjk : j = k
    · subst hjk
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (lam j)
    · simp [hjk, hasDerivAt_const]
  have hdiff : HasDerivAt
      (fun t ↦ Function.update lam k (lam k + t) i - Function.update lam k (lam k + t) j)
      ((if i = k then 1 else 0) - (if j = k then 1 else 0)) 0 := hi.sub hj
  have hlog0 : HasDerivAt (fun x ↦ Real.log (1 + Real.exp x))
      (btLogProb lam i j) (Function.update lam k (lam k + 0) i -
        Function.update lam k (lam k + 0) j) := by
    have h0 : Function.update lam k (lam k + 0) i - Function.update lam k (lam k + 0) j =
        lam i - lam j := by simp
    rw [h0, btLogProb_eq_sigmoid]
    exact Real.hasDerivAt_log_one_add_exp (lam i - lam j)
  have hlog : HasDerivAt
      (fun t ↦ Real.log (1 + Real.exp (Function.update lam k (lam k + t) i -
        Function.update lam k (lam k + t) j)))
      (btLogProb lam i j * ((if i = k then 1 else 0) - (if j = k then 1 else 0))) 0 := by
    simpa [Function.comp_def] using hlog0.comp 0 hdiff
  exact (hi.add hlog).const_mul (M i j)

/-- Coordinate partial derivative of `btSubmodelCumulant M` for symmetric `M`:
differentiating `t ↦ btSubmodelCumulant M (Function.update lam k (lam k + t))` at `0` gives
`∑ j, M k j * btLogProb lam k j`. -/
theorem hasDerivAt_btSubmodelCumulant_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (lam : ι → ℝ) (k : ι) :
    HasDerivAt (fun t ↦ btSubmodelCumulant M (Function.update lam k (lam k + t)))
      (∑ j, M k j * btLogProb lam k j) 0 := by
  have hsum : HasDerivAt
      (fun t ↦ (2 : ℝ)⁻¹ * ∑ i, ∑ j, M i j * (Function.update lam k (lam k + t) i +
        Real.log (1 + Real.exp (Function.update lam k (lam k + t) i -
          Function.update lam k (lam k + t) j))))
      ((2 : ℝ)⁻¹ * ∑ i, ∑ j, M i j * ((if i = k then 1 else 0) +
        btLogProb lam i j * ((if i = k then 1 else 0) - (if j = k then 1 else 0)))) 0 :=
    (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_btSubmodelTerm M lam k i j).const_mul (2 : ℝ)⁻¹
  have hval :
      ((2 : ℝ)⁻¹ * ∑ i, ∑ j, M i j * ((if i = k then 1 else 0) +
        btLogProb lam i j * ((if i = k then 1 else 0) - (if j = k then 1 else 0)))) =
      ∑ j, M k j * btLogProb lam k j := by
    have hexp : ∀ i j : ι,
        M i j * ((if i = k then 1 else 0) +
          btLogProb lam i j * ((if i = k then 1 else 0) - (if j = k then 1 else 0))) =
        (if i = k then M k j * (1 + btLogProb lam k j) else 0) -
          (if j = k then M i k * btLogProb lam i k else 0) := by
      intro i j
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik; subst hjk; simp; ring
      · subst hik; simp [hjk]
      · subst hjk; simp [hik]
      · simp [hik, hjk]
    simp_rw [hexp, Finset.sum_sub_distrib]
    have hs1 : (∑ i : ι, ∑ j : ι, if i = k then M k j * (1 + btLogProb lam k j) else 0) =
        ∑ j : ι, M k j * (1 + btLogProb lam k j) := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp
    have hs2 : (∑ i : ι, ∑ j : ι, if j = k then M i k * btLogProb lam i k else 0) =
        ∑ j : ι, M k j * (1 - btLogProb lam k j) := by
      rw [Finset.sum_comm, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp only [ite_true]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym : M i k = M k i := by
        simpa [Matrix.transpose_apply] using (congrFun (congrFun hM i) k).symm
      rw [hsym, btLogProb_one_sub]
    rw [hs1, hs2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [hval] at hsum

/-- Coordinate partial derivative of the Bradley–Terry submodel log-likelihood `btSubmodelLogLik C`
at `lam` equals `rowWins C k - ∑ j, matchMatrix C k j * btLogProb lam k j`. -/
theorem hasDerivAt_btSubmodelLogLik_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (lam : ι → ℝ) (k : ι) :
    HasDerivAt (fun t ↦ btSubmodelLogLik C (Function.update lam k (lam k + t)))
      (rowWins C k - ∑ j, matchMatrix C k j * btLogProb lam k j) 0 :=
  expFamily_hasDerivAt_coord (rowWins C) lam k
    (hasDerivAt_btSubmodelCumulant_coord (matchMatrix_transpose C) lam k)

/-- Stationarity of the Bradley–Terry submodel log-likelihood `btSubmodelLogLik C` at `lam` is
equivalent to the retrodictive criterion `retrodictiveCriterion C (btLogProb lam)`
("observed wins equal expected wins"). -/
theorem hasDerivAt_btSubmodelLogLik_zero_iff_retrodictive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (lam : ι → ℝ) :
    (∀ k, HasDerivAt (fun t ↦ btSubmodelLogLik C (Function.update lam k (lam k + t))) 0 0) ↔
      retrodictiveCriterion C (btLogProb lam) := by
  rw [retrodictiveCriterion_iff]
  exact (expFamily_stationary_iff (rowWins C) lam
    (fun k ↦ ∑ j, matchMatrix C k j * btLogProb lam k j)
    (hasDerivAt_btSubmodelCumulant_coord (matchMatrix_transpose C) lam)).trans funext_iff

end BTSubmodel

section TiltedBridge

/-- Two-point counting base measure `δ_0 + δ_1` on `ℝ` representing binary pairwise outcomes
`ω ∈ {0, 1}` with canonical statistic `X(ω) = ω`. -/
noncomputable def bernoulliBaseMeasure : Measure ℝ :=
  Measure.dirac 0 + Measure.dirac 1

/-- Definitional unfolding of `bernoulliBaseMeasure`. -/
theorem bernoulliBaseMeasure_def :
    bernoulliBaseMeasure = Measure.dirac 0 + Measure.dirac 1 := by
  rfl

private lemma isFiniteMeasure_bernoulliBaseMeasure : IsFiniteMeasure bernoulliBaseMeasure := by
  rw [bernoulliBaseMeasure_def]
  infer_instance

private lemma neZero_bernoulliBaseMeasure : NeZero bernoulliBaseMeasure := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : bernoulliBaseMeasure Set.univ = 0 := by rw [h]; simp
  rw [bernoulliBaseMeasure_def] at h1
  simp at h1

private lemma integrable_exp_mul_bernoulliBaseMeasure (θ : ℝ) :
    Integrable (fun ω : ℝ ↦ Real.exp (θ * id ω)) bernoulliBaseMeasure := by
  rw [bernoulliBaseMeasure_def]
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

/-- Every real canonical parameter `θ` lies in the interior of `integrableExpSet id` for
`bernoulliBaseMeasure`. -/
theorem mem_interior_integrableExpSet_bernoulliBaseMeasure (θ : ℝ) :
    θ ∈ interior (integrableExpSet id bernoulliBaseMeasure) := by
  have huniv : integrableExpSet id bernoulliBaseMeasure = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact integrable_exp_mul_bernoulliBaseMeasure t
  rw [huniv, interior_univ]
  exact Set.mem_univ θ

/-- Moment generating function `mgf id bernoulliBaseMeasure θ = 1 + exp θ`. -/
theorem mgf_id_bernoulliBaseMeasure (θ : ℝ) :
    mgf id bernoulliBaseMeasure θ = 1 + Real.exp θ := by
  rw [bernoulliBaseMeasure_def,
    mgf_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    mgf_dirac', mgf_dirac']
  simp

/-- Cumulant generating function `cgf id bernoulliBaseMeasure θ = log (1 + exp θ)`. -/
theorem cgf_id_bernoulliBaseMeasure (θ : ℝ) :
    cgf id bernoulliBaseMeasure θ = Real.log (1 + Real.exp θ) := by
  have := neZero_bernoulliBaseMeasure
  have hexp := exp_cgf (integrable_exp_mul_bernoulliBaseMeasure θ)
  rw [mgf_id_bernoulliBaseMeasure] at hexp
  rw [← hexp, Real.log_exp]

/-- Derivative of the cumulant generating function of `bernoulliBaseMeasure` equals
`Real.sigmoid θ`. -/
theorem deriv_cgf_id_bernoulliBaseMeasure (θ : ℝ) :
    deriv (cgf id bernoulliBaseMeasure) θ = Real.sigmoid θ := by
  have hfun : cgf id bernoulliBaseMeasure = fun t ↦ Real.log (1 + Real.exp t) :=
    funext cgf_id_bernoulliBaseMeasure
  rw [hfun, Real.deriv_log_one_add_exp]

/-- Exponential tilting of `bernoulliBaseMeasure` by canonical parameter `θ` yields expectation
`(bernoulliBaseMeasure.tilted (θ * ·))[id] = deriv (cgf id bernoulliBaseMeasure) θ =
Real.sigmoid θ`. -/
theorem integral_tilted_id_bernoulliBaseMeasure (θ : ℝ) :
    (bernoulliBaseMeasure.tilted (θ * ·))[id] = Real.sigmoid θ := by
  have htilted := integral_tilted_mul_self (mem_interior_integrableExpSet_bernoulliBaseMeasure θ)
  have hmul : (fun x : ℝ ↦ θ * id x) = (θ * ·) := rfl
  rw [hmul] at htilted
  rw [htilted, deriv_cgf_id_bernoulliBaseMeasure]

/-- Under the exponentially tilted measure `bernoulliBaseMeasure.tilted ((lam i - lam j) * ·)`,
the expected outcome equals `btLogProb lam i j`. -/
theorem integral_tilted_btLogProb {ι : Type*} (lam : ι → ℝ) (i j : ι) :
    (bernoulliBaseMeasure.tilted ((lam i - lam j) * ·))[id] = btLogProb lam i j := by
  rw [integral_tilted_id_bernoulliBaseMeasure, btLogProb_eq_sigmoid]

end TiltedBridge

/-! ### §8.2 Motivation-switching -/

section SportsPointsSufficiency

/-- Total tournament points `winPts * rowWins W i + drawPts * rowWins D i` for competitor `i`
given win matrix `W`, draw matrix `D`, and point awards `(winPts, drawPts)`. -/
noncomputable def pointsTotal {ι : Type*} [Fintype ι]
    (W D : Matrix ι ι ℝ) (winPts drawPts : ℝ) (i : ι) : ℝ :=
  winPts * rowWins W i + drawPts * rowWins D i

/-- Definitional unfolding of `pointsTotal`. -/
theorem pointsTotal_def {ι : Type*} [Fintype ι]
    (W D : Matrix ι ι ℝ) (winPts drawPts : ℝ) (i : ι) :
    pointsTotal W D winPts drawPts i = winPts * rowWins W i + drawPts * rowWins D i := by
  rfl

/-- Davidson (1970) ties scoring with `2` points for a win and `1` point for a draw
(proportional to `(1, 1 / 2)`). -/
theorem pointsTotal_davidson {ι : Type*} [Fintype ι] (W D : Matrix ι ι ℝ) (i : ι) :
    pointsTotal W D 2 1 i = 2 * rowWins W i + rowWins D i := by
  rw [pointsTotal_def, one_mul]

/-- Firth's alt-3 soccer scoring with `3` points for a win and `1` point for a draw. -/
theorem pointsTotal_firthAlt3 {ι : Type*} [Fintype ι] (W D : Matrix ι ι ℝ) (i : ι) :
    pointsTotal W D 3 1 i = 3 * rowWins W i + rowWins D i := by
  rw [pointsTotal_def, one_mul]

/-- Total points `pointsTotal W D winPts drawPts` are invariant under 3-cycle win swaps
`cycleSwapMatrix W k l m` and 3-cycle draw swaps `cycleSwapMatrix D k' l' m'`. -/
theorem pointsTotal_cycleSwapMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W D : Matrix ι ι ℝ) (winPts drawPts : ℝ) (k l m k' l' m' : ι) :
    pointsTotal (cycleSwapMatrix W k l m) (cycleSwapMatrix D k' l' m') winPts drawPts =
      pointsTotal W D winPts drawPts := by
  ext i
  rw [pointsTotal_def, pointsTotal_def, rowWins_cycleSwapMatrix, rowWins_cycleSwapMatrix]

end SportsPointsSufficiency

section VariableSizeRaces

/-- Standardized result vector in `EuclideanSpace ℝ ι` for a variable-size race over entrant
subset `A : Finset ι` with finishing ranks `r : ι → ℝ`, having coordinate
`((A.card + 1) / 2 - r i) / √(A.card * (A.card ^ 2 - 1) / 12)` for `i ∈ A` and `0` otherwise. -/
noncomputable def raceResultVec {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (r : ι → ℝ) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm fun i ↦
    if i ∈ A then
      (((A.card : ℝ) + 1) / 2 - r i) /
        Real.sqrt ((A.card : ℝ) * ((A.card : ℝ) ^ 2 - 1) / 12)
    else 0

/-- Definitional unfolding of `raceResultVec`. -/
theorem raceResultVec_def {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (r : ι → ℝ) :
    raceResultVec A r =
      (WithLp.equiv 2 (ι → ℝ)).symm fun i ↦
        if i ∈ A then
          (((A.card : ℝ) + 1) / 2 - r i) /
            Real.sqrt ((A.card : ℝ) * ((A.card : ℝ) ^ 2 - 1) / 12)
        else 0 := by
  rfl

@[simp, grind =]
theorem raceResultVec_apply {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (r : ι → ℝ) (i : ι) :
    raceResultVec A r i =
      if i ∈ A then
        (((A.card : ℝ) + 1) / 2 - r i) /
          Real.sqrt ((A.card : ℝ) * ((A.card : ℝ) ^ 2 - 1) / 12)
      else 0 := by
  rfl

private lemma sum_fin_add_one (m : ℕ) :
    (∑ j : Fin m, ((j : ℝ) + 1)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_add_one_sq (m : ℕ) :
    (∑ j : Fin m, ((j : ℝ) + 1) ^ 2) =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_ranks_eq {ι : Type*} {A : Finset ι} {r : ι → ℝ}
    (hr : ∃ e : A ≃ Fin A.card, ∀ i : A, r i.1 = (e i : ℝ) + 1) :
    ∑ i ∈ A, r i = (A.card : ℝ) * ((A.card : ℝ) + 1) / 2 := by
  obtain ⟨e, he⟩ := hr
  rw [← Finset.sum_coe_sort A r]
  have h1 : (∑ i : A, r i.1) = ∑ i : A, ((e i : ℝ) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ he i
  rw [h1, Equiv.sum_comp e fun j : Fin A.card ↦ (j : ℝ) + 1, sum_fin_add_one]

private lemma sum_ranks_sq_eq {ι : Type*} {A : Finset ι} {r : ι → ℝ}
    (hr : ∃ e : A ≃ Fin A.card, ∀ i : A, r i.1 = (e i : ℝ) + 1) :
    ∑ i ∈ A, (r i) ^ 2 =
      (A.card : ℝ) * ((A.card : ℝ) + 1) * (2 * (A.card : ℝ) + 1) / 6 := by
  obtain ⟨e, he⟩ := hr
  rw [← Finset.sum_coe_sort A fun i ↦ (r i) ^ 2]
  have h1 : (∑ i : A, (r i.1) ^ 2) = ∑ i : A, ((e i : ℝ) + 1) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [he i]
  rw [h1, Equiv.sum_comp e fun j : Fin A.card ↦ ((j : ℝ) + 1) ^ 2, sum_fin_add_one_sq]

/-- Every race result vector has zero coordinate sum `∑ i, raceResultVec A r i = 0`. -/
theorem sum_raceResultVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Finset ι} {r : ι → ℝ}
    (hr : ∃ e : A ≃ Fin A.card, ∀ i : A, r i.1 = (e i : ℝ) + 1) :
    ∑ i, raceResultVec A r i = 0 := by
  simp only [raceResultVec_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [sum_ranks_eq hr, sub_self, zero_div]

/-- For a race with `2 ≤ A.card` and bijection of ranks onto `{1, ..., A.card}`,
`raceResultVec A r` lies on the Euclidean unit sphere (`‖raceResultVec A r‖ = 1`). -/
theorem norm_raceResultVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Finset ι} {r : ι → ℝ} (hcard : 2 ≤ A.card)
    (hr : ∃ e : A ≃ Fin A.card, ∀ i : A, r i.1 = (e i : ℝ) + 1) :
    ‖raceResultVec A r‖ = 1 := by
  have hm_ge : (2 : ℝ) ≤ (A.card : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hvar_pos : 0 < (A.card : ℝ) * ((A.card : ℝ) ^ 2 - 1) / 12 := by nlinarith
  have hnum_sq :
      (∑ i ∈ A, (((A.card : ℝ) + 1) / 2 - r i) ^ 2) =
        (A.card : ℝ) * ((A.card : ℝ) ^ 2 - 1) / 12 := by
    have hexp : ∀ i ∈ A,
        (((A.card : ℝ) + 1) / 2 - r i) ^ 2 =
          (((A.card : ℝ) + 1) / 2) ^ 2 - ((A.card : ℝ) + 1) * r i + (r i) ^ 2 := by
      intro i _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_ranks_eq hr, sum_ranks_sq_eq hr]
    ring
  have hnorm_sq : ‖raceResultVec A r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, raceResultVec_apply, ite_pow, zero_pow two_ne_zero,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, div_pow,
      Real.sq_sqrt hvar_pos.le, ← Finset.sum_div, hnum_sq, div_self hvar_pos.ne']
  nlinarith [norm_nonneg (raceResultVec A r)]

/-- When `A = {i, j}` with `i ≠ j` and `r i = 1`, `r j = 2`, `raceResultVec A r` coincides
identically with McCullagh's pairwise unit vector `mcCullaghVec i j`. -/
theorem raceResultVec_pair_eq_mcCullaghVec {ι : Type*} [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) {r : ι → ℝ} (hri : r i = 1) (hrj : r j = 2) :
    raceResultVec ({i, j} : Finset ι) r = mcCullaghVec i j := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  ext k
  rw [raceResultVec_apply, mcCullaghVec_apply, Finset.card_pair hij]
  simp only [Nat.cast_ofNat]
  have hsqrt : Real.sqrt ((2 : ℝ) * ((2 : ℝ) ^ 2 - 1) / 12) = 1 / Real.sqrt 2 := by
    have h12 : (2 : ℝ) * ((2 : ℝ) ^ 2 - 1) / 12 = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.sqrt_inv, one_div]
  rw [hsqrt]
  by_cases hki : k = i
  · subst hki
    simp [hij, hri]
    field_simp [hne2]
    linarith
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm, hrj]
      field_simp [hne2]
      linarith
    · simp [hki, hkj]

/-- Cumulative squared Euclidean distance from unit-norm race vectors `raceResultVec (A k) (r k)`
to `lam` expands as `s.card * (1 + ‖lam‖ ^ 2) - 2 * ∑ k ∈ s, ⟪raceResultVec (A k) (r k), lam⟫_ℝ`. -/
theorem sum_sq_norm_sub_raceResultVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (A : κ → Finset ι) (r : κ → ι → ℝ)
    (hcard : ∀ k ∈ s, 2 ≤ (A k).card)
    (hr : ∀ k ∈ s, ∃ e : A k ≃ Fin (A k).card, ∀ i : A k, r k i.1 = (e i : ℝ) + 1)
    (lam : EuclideanSpace ℝ ι) :
    ∑ k ∈ s, ‖raceResultVec (A k) (r k) - lam‖ ^ 2 =
      (s.card : ℝ) * (1 + ‖lam‖ ^ 2) - 2 * ∑ k ∈ s, ⟪raceResultVec (A k) (r k), lam⟫_ℝ := by
  have hterm : ∀ k ∈ s,
      ‖raceResultVec (A k) (r k) - lam‖ ^ 2 =
        (1 + ‖lam‖ ^ 2) - 2 * ⟪raceResultVec (A k) (r k), lam⟫_ℝ := by
    intro k hk
    rw [norm_sub_sq_real, norm_raceResultVec (hcard k hk) (hr k hk)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]

/-- On any sphere of constant norm (`‖lam₁‖ = ‖lam₂‖`), minimizing the cumulative squared
Euclidean distance `∑ k ∈ s, ‖raceResultVec (A k) (r k) - lam‖ ^ 2` is equivalent to
maximizing the cumulative inner product `∑ k ∈ s, ⟪raceResultVec (A k) (r k), lam⟫_ℝ`. -/
theorem sum_sq_norm_sub_raceResultVec_le_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (A : κ → Finset ι) (r : κ → ι → ℝ)
    (hcard : ∀ k ∈ s, 2 ≤ (A k).card)
    (hr : ∀ k ∈ s, ∃ e : A k ≃ Fin (A k).card, ∀ i : A k, r k i.1 = (e i : ℝ) + 1)
    {lam₁ lam₂ : EuclideanSpace ℝ ι} (hnorm : ‖lam₁‖ = ‖lam₂‖) :
    (∑ k ∈ s, ‖raceResultVec (A k) (r k) - lam₁‖ ^ 2) ≤
        (∑ k ∈ s, ‖raceResultVec (A k) (r k) - lam₂‖ ^ 2) ↔
      (∑ k ∈ s, ⟪raceResultVec (A k) (r k), lam₂⟫_ℝ) ≤
        (∑ k ∈ s, ⟪raceResultVec (A k) (r k), lam₁⟫_ℝ) := by
  rw [sum_sq_norm_sub_raceResultVec s A r hcard hr lam₁,
    sum_sq_norm_sub_raceResultVec s A r hcard hr lam₂, hnorm]
  constructor <;> intro h <;> linarith

end VariableSizeRaces

end Papers.arxiv_2312_13619
