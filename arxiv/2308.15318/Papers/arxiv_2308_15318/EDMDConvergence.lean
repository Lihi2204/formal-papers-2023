module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, Giovanni Fantuzzi,
   "Data-driven Discovery of Invariant Measures", arXiv:2308.15318,
   https://arxiv.org/abs/2308.15318, DOI: https://doi.org/10.1098/rspa.2023.0627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2308_15318.EDMDMatrices
public import TauCeti.Probability.StrongLaw

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Matrix.PosDef

/-!
# Full-Rank Constraints and Strong-Law EDMD Convergence

This module formalizes Section 4.1 (`ss:analysis-assumptions`) of Bramburger and Fantuzzi
(`arXiv:2308.15318v2`), establishing full row rank of the reduced constraint matrix and
almost-sure strong-law convergence of the rectangular EDMD matrices:

1. **Assumptions 4.1–4.3, positive-definite moment matrices, and full row rank**:
   `HasNonAlgebraicSupport`, strict positive definiteness and invertibility of moment and
   localizing moment matrices (`posDef_momentMatrix_measureRieszFunctional`,
   `posDef_localizingMomentMatrix_measureMoment`), `PolyMapIndependentIncrements`, and full row
   rank `rank_reducedExtendedInvarianceMatrix` of the reduced constraint matrix `B`.
2. **Strong-law convergence of EDMD Gram matrices and approximate Lie derivatives (Theorem 4.2)**:
   via `TauCeti.Probability.strong_law_ae_infinitePi`, almost-sure convergence of
   `(m : ℝ)⁻¹ • (P_m * P_mᵀ)` and `(m : ℝ)⁻¹ • (Q_m * P_mᵀ)`, convergence of `approxLieOp` to
   the `L²(ν)`-orthogonal projection of `𝒦 g - g` onto degree-`≤ l` polynomials, and almost-sure
   eventual exact recovery `approxLieMatrix k l m ... = extendedInvarianceMatrix F k l` when
   `d * k ≤ l`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Matrix MeasureTheory MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2308_15318

/-! ### Assumptions 4.1–4.3, positive-definite moment matrices, and full row rank -/

section AssumptionsAndFullRank

/-- A Borel measure `ν` on `ℝⁿ` has non-algebraic support (Assumptions 4.1(ii) and 4.3) if no
nonzero multivariate polynomial vanishes `ν`-almost everywhere. -/
@[nolint defsWithUnderscore]
def HasNonAlgebraicSupport {n : ℕ} (ν : Measure (Fin n → ℝ)) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℝ, p ≠ 0 → ¬ (∀ᵐ x ∂ν, eval x p = 0)

/-- Explicit definitional formula for `HasNonAlgebraicSupport`. -/
theorem hasNonAlgebraicSupport_def {n : ℕ} (ν : Measure (Fin n → ℝ)) :
    HasNonAlgebraicSupport ν =
      (∀ p : MvPolynomial (Fin n) ℝ, p ≠ 0 → ¬ (∀ᵐ x ∂ν, eval x p = 0)) := by
  unfold HasNonAlgebraicSupport; rfl

/-- Characterization of `HasNonAlgebraicSupport`. -/
@[simp, grind =] theorem hasNonAlgebraicSupport_iff {n : ℕ} {ν : Measure (Fin n → ℝ)} :
    HasNonAlgebraicSupport ν ↔
      ∀ p : MvPolynomial (Fin n) ℝ, p ≠ 0 → ¬ (∀ᵐ x ∂ν, eval x p = 0) :=
  Iff.rfl

/-- If `ν` has non-algebraic support and `p` vanishes `ν`-almost everywhere, then `p = 0`. -/
theorem HasNonAlgebraicSupport.eq_zero_of_ae_eval_eq_zero {n : ℕ} {ν : Measure (Fin n → ℝ)}
    (hν : HasNonAlgebraicSupport ν) {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ᵐ x ∂ν, eval x p = 0) : p = 0 := by
  by_contra hne; exact hasNonAlgebraicSupport_iff.mp hν p hne hp

/-- If `ν` has non-algebraic support, two polynomials agreeing `ν`-almost everywhere are equal. -/
theorem HasNonAlgebraicSupport.eq_of_ae_eval_eq {n : ℕ} {ν : Measure (Fin n → ℝ)}
    (hν : HasNonAlgebraicSupport ν) {p q : MvPolynomial (Fin n) ℝ}
    (hpq : ∀ᵐ x ∂ν, eval x p = eval x q) : p = q := by
  rw [← sub_eq_zero]
  refine hν.eq_zero_of_ae_eval_eq_zero ?_
  filter_upwards [hpq] with x hx; simp [hx]

private lemma continuous_finsetSum' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finsetSum' {α ι : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finsetSum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finsetProd' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_eval' {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun x : Fin n → ℝ ↦ eval x p := by
  simp_rw [eval_eq]
  exact continuous_finsetSum' fun s _ ↦
    continuous_const.mul (continuous_finsetProd' fun i _ ↦ (continuous_apply i).pow (s i))

private lemma integrable_eval_of_isCompact' {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x ↦ eval x p) μ := by
  obtain ⟨M, hM⟩ := (hX.image (continuous_eval' p)).isBounded.exists_pos_norm_le
  refine Integrable.of_bound (continuous_eval' p).aestronglyMeasurable M ?_
  rw [ae_iff]
  exact measure_mono_null (t := Xᶜ) (fun x hx hxX ↦ hx (hM.2 (eval x p) ⟨x, hxX, rfl⟩)) hμX

private lemma rieszFunctional_measureMoment_eq_integral' {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0)
    (p : MvPolynomial (Fin n) ℝ) :
    rieszFunctional (measureMoment μ) p = ∫ x, eval x p ∂μ := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum]
  have hint : ∀ s ∈ p.support, Integrable (fun x ↦ eval x (monomial s (p.coeff s))) μ :=
    fun s _ ↦ integrable_eval_of_isCompact' hX hμX _
  have hsum : ∫ x, eval x (∑ s ∈ p.support, monomial s (p.coeff s)) ∂μ =
      ∑ s ∈ p.support, ∫ x, eval x (monomial s (p.coeff s)) ∂μ := by
    simp_rw [map_sum]; exact integral_finsetSum p.support hint
  rw [hsum]
  congr 1; ext s
  rw [rieszFunctional_monomial, measureMoment_eq_integral_monomial]
  have hcmul : (fun x ↦ eval x (monomial s (p.coeff s))) =
      fun x ↦ p.coeff s * eval x (monomial s (1 : ℝ)) := by ext x; simp [eval_monomial]
  rw [hcmul, integral_const_mul]

/-- Equivalence between `HasNonAlgebraicSupport ν` and the positive-definite quadratic condition
`∫ x, (eval x g) ^ 2 ∂ν = 0 → g = 0` for finite measures supported on a compact set `X`. -/
theorem hasNonAlgebraicSupport_iff_integral_sq_eq_zero {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν] (hνX : ν Xᶜ = 0) :
    HasNonAlgebraicSupport ν ↔
      ∀ g : MvPolynomial (Fin n) ℝ, ∫ x, (eval x g) ^ 2 ∂ν = 0 → g = 0 := by
  constructor
  · intro hν g hg
    have hint : Integrable (fun x ↦ (eval x g) ^ 2) ν := by
      have h2 := integrable_eval_of_isCompact' hX hνX (g ^ 2)
      simp only [map_pow] at h2
      exact h2
    have hae : ∀ᵐ x ∂ν, (eval x g) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hg
    exact hν.eq_zero_of_ae_eval_eq_zero (hae.mono fun _ hx ↦ sq_eq_zero_iff.mp hx)
  · intro h p hp hzero
    have hint : ∫ x, (eval x p) ^ 2 ∂ν = 0 :=
      integral_eq_zero_of_ae (hzero.mono fun _ hx ↦ by simp [hx])
    exact hp (h p hint)

/-- Disproof of the literal mean-zero formulation of Assumption 4.3 (`00-content.tex:313`): in
dimension `n ≥ 1`, every Borel probability measure `ν` supported on a compact set `X` admits a
nonzero polynomial `g` with `∫ x, eval x g ∂ν = 0`. -/
theorem exists_ne_zero_integral_eval_eq_zero {n : ℕ} (hn : 1 ≤ n) {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν] (hνX : ν Xᶜ = 0) :
    ∃ g : MvPolynomial (Fin n) ℝ, g ≠ 0 ∧ ∫ x, eval x g ∂ν = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let c : ℝ := ∫ x, eval x (MvPolynomial.X i₀) ∂ν
  refine ⟨MvPolynomial.X i₀ - C c, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff (Finsupp.single i₀ 1)) h0
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i₀ 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    simp [coeff_C, coeff_X, hne] at hcoeff
  · simp only [map_sub, eval_C]
    rw [integral_sub
      (integrable_eval_of_isCompact' hX hνX (MvPolynomial.X i₀)) (integrable_const c)]
    simp [c]

private lemma poly_of_boundedVec_ne_zero {n r : ℕ}
    {c : BoundedDegreeIndex (Fin n) r → ℝ} (hc : c ≠ 0) :
    (∑ α : BoundedDegreeIndex (Fin n) r, C (c α) * monomial α.1 1) ≠ 0 := by
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hc
  intro hp
  have hcoeff :
      (∑ α : BoundedDegreeIndex (Fin n) r, C (c α) * monomial α.1 (1 : ℝ)).coeff α₀.1 = 0 := by
    simp [hp]
  rw [coeff_sum] at hcoeff
  have hsum :
      ∑ α : BoundedDegreeIndex (Fin n) r,
        (C (c α) * monomial α.1 (1 : ℝ)).coeff α₀.1 = c α₀ := by
    rw [Finset.sum_eq_single α₀]
    · simp [C_mul_monomial]
    · intro β _ hβ
      have hne : β.1 ≠ α₀.1 := fun h ↦ hβ (Subtype.ext h)
      simp [C_mul_monomial, coeff_monomial, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α₀))
  rw [hsum] at hcoeff
  exact hα₀ hcoeff

private lemma truncatedRieszFunctional_truncateMoments_eq' {n m : ℕ}
    (y : (Fin n →₀ ℕ) → ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ m) :
    truncatedRieszFunctional (truncateMoments m y) p = rieszFunctional y p := by
  rw [p.as_sum, map_sum, map_sum]
  congr 1; ext s
  by_cases hs : s ∈ p.support
  · have hsdeg : s.degree ≤ m := (le_totalDegree hs).trans hp
    rw [truncatedRieszFunctional_monomial_of_le _ hsdeg, rieszFunctional_monomial,
      truncateMoments_apply]
  · simp [notMem_support_iff.mp hs]

/-- For a finite measure `ν` supported on a compact set `X` with non-algebraic support, the
`ν`-moment matrix `momentMatrix l (measureRieszFunctional ν)` is strictly positive definite. -/
theorem posDef_momentMatrix_measureRieszFunctional {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν] (hνX : ν Xᶜ = 0)
    (hν : HasNonAlgebraicSupport ν) (l : ℕ) :
    (momentMatrix l (measureRieszFunctional ν)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (momentMatrix_isHermitian l _) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_momentMatrix_mulVec, measureRieszFunctional_def,
    rieszFunctional_measureMoment_eq_integral' hX hνX]
  set p := ∑ α : BoundedDegreeIndex (Fin n) l, C (c α) * monomial α.1 (1 : ℝ)
  have hint : Integrable (fun x ↦ eval x (p ^ 2)) ν := integrable_eval_of_isCompact' hX hνX (p ^ 2)
  have hnonneg : 0 ≤ᵐ[ν] fun x ↦ eval x (p ^ 2) :=
    Filter.Eventually.of_forall fun x ↦ by simp [sq_nonneg]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun h0 ↦ ?_
  have hae : ∀ᵐ x ∂ν, eval x (p ^ 2) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp h0.symm
  refine hasNonAlgebraicSupport_iff.mp hν p (poly_of_boundedVec_ne_zero hc) ?_
  filter_upwards [hae] with x hx; simpa using hx

/-- Under `HasNonAlgebraicSupport ν`, the moment matrix `momentMatrix l (measureRieszFunctional ν)`
is invertible (`IsUnit`). -/
theorem isUnit_momentMatrix_measureRieszFunctional {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν] (hνX : ν Xᶜ = 0)
    (hν : HasNonAlgebraicSupport ν) (l : ℕ) :
    IsUnit (momentMatrix l (measureRieszFunctional ν)) :=
  (posDef_momentMatrix_measureRieszFunctional hX hνX hν l).posSemidef.posDef_iff_isUnit.mp
    (posDef_momentMatrix_measureRieszFunctional hX hνX hν l)

/-- For a finite measure `μ` supported on `S.domain` with non-algebraic support, if every defining
polynomial `S.sigma j` is nonzero, then every localizing moment matrix `M(σⱼ y)` of `μ` at degree
`l ≥ d` is strictly positive definite. -/
theorem posDef_localizingMomentMatrix_measureMoment {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (hσ : ∀ j : Fin J, S.sigma j ≠ 0)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμS : μ S.domainᶜ = 0)
    (hμ : HasNonAlgebraicSupport μ) {l : ℕ} (hl : d ≤ l) (j : Fin (J + 1)) :
    (localizingMomentMatrix S l (truncateMoments l (measureMoment μ)) j).PosDef := by
  have hdeg : (S.sigmaExt j).totalDegree ≤ l := (S.totalDegree_sigmaExt_le j).trans hl
  rw [localizingMomentMatrix_def]
  set r := (l - (S.sigmaExt j).totalDegree) / 2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (momentMatrix_isHermitian r _) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_momentMatrix_mulVec]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  set p := ∑ α : BoundedDegreeIndex (Fin n) r, C (c α) * monomial α.1 (1 : ℝ)
  have hpdeg : p.totalDegree ≤ r := by
    refine totalDegree_finsetSum_le (d := r) fun α _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_monomial_le _ _).trans α.2
  have hmul_deg : (S.sigmaExt j * p ^ 2).totalDegree ≤ l := by
    calc (S.sigmaExt j * p ^ 2).totalDegree
        ≤ (S.sigmaExt j).totalDegree + (p ^ 2).totalDegree := totalDegree_mul _ _
      _ ≤ (S.sigmaExt j).totalDegree + 2 * p.totalDegree :=
          Nat.add_le_add_left (totalDegree_pow p 2) _
      _ ≤ (S.sigmaExt j).totalDegree + 2 * r :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpdeg) _
      _ ≤ (S.sigmaExt j).totalDegree + (l - (S.sigmaExt j).totalDegree) :=
          Nat.add_le_add_left (Nat.mul_div_le _ 2) _
      _ = l := Nat.add_sub_of_le hdeg
  rw [truncatedRieszFunctional_truncateMoments_eq' _ hmul_deg,
    rieszFunctional_measureMoment_eq_integral' S.isCompact_domain hμS]
  have hσ_ne : S.sigmaExt j ≠ 0 := by
    cases j using Fin.cases with
    | zero => simp
    | succ i => rw [S.sigmaExt_succ]; exact hσ i
  have hint : Integrable (fun x ↦ eval x (S.sigmaExt j * p ^ 2)) μ :=
    integrable_eval_of_isCompact' S.isCompact_domain hμS _
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ eval x (S.sigmaExt j * p ^ 2) := by
    rw [EventuallyLE, ae_iff]
    refine measure_mono_null (t := S.domainᶜ) (fun x hx hmem ↦ hx ?_) hμS
    rw [Pi.zero_apply, map_mul, map_pow]
    have hσx : 0 ≤ eval x (S.sigmaExt j) := by
      cases j using Fin.cases with
      | zero => simp
      | succ i => rw [S.sigmaExt_succ]; exact (S.mem_domain_iff x).mp hmem i
    exact mul_nonneg hσx (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun h0 ↦ ?_
  have hae : ∀ᵐ x ∂μ, eval x (S.sigmaExt j * p ^ 2) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp h0.symm
  refine hasNonAlgebraicSupport_iff.mp hμ (S.sigmaExt j * p)
    (mul_ne_zero hσ_ne (poly_of_boundedVec_ne_zero hc)) ?_
  filter_upwards [hae] with x hx
  simp only [map_mul, map_pow, mul_eq_zero, sq_eq_zero_iff] at hx ⊢; exact hx

/-- Under Assumption 4.1(ii), the degree-`l` moment vector of an `F`-invariant probability measure
`μ` supported on `S.domain` with non-algebraic support is strictly feasible for
`MeasureSDPExtended`. -/
theorem MeasureLPFeasible.truncation_strictlyFeasible_sdpExtended {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} (hσ : ∀ j : Fin J, S.sigma j ≠ 0)
    {F : PolyMapData n d} (hFS : MapsTo F.evalMap S.domain S.domain)
    {μ : Measure (Fin n → ℝ)} (hμ : MeasureLPFeasible S.domain F μ)
    (hμ_supp : HasNonAlgebraicSupport μ) {k l : ℕ} (hk : 1 ≤ k) (hkl : d * k ≤ l) :
    MeasureSDPExtendedStrictlyFeasible S F k l (truncateMoments l (measureMoment μ)) := by
  obtain ⟨_, hμS, _⟩ := measureLPFeasible_iff.mp hμ
  have hdl : d ≤ l := (Nat.le_mul_of_pos_right d hk).trans hkl
  have hfeas := measureSDPExtendedFeasible_iff.mp (hμ.truncation_feasible_sdpExtended hFS hk hkl)
  exact measureSDPExtendedStrictlyFeasible_iff.mpr
    ⟨hfeas.1, hfeas.2.1, posDef_localizingMomentMatrix_measureMoment S hσ hμS hμ_supp hdl⟩

/-- Assumption 4.1(i): the constant polynomial `1` together with the Koopman increments
`f^*(X^α) - X^α` for all nonzero multi-indices `α ≠ 0` are linearly independent over `ℝ`. -/
@[nolint defsWithUnderscore]
def PolyMapIndependentIncrements {n d : ℕ} (F : PolyMapData n d) : Prop :=
  LinearIndependent ℝ (fun o : Option {α : Fin n →₀ ℕ // α ≠ 0} ↦
    Option.elim o (1 : MvPolynomial (Fin n) ℝ)
      fun α ↦ F.pullbackPoly (monomial α.1 1) - monomial α.1 1)

/-- Explicit definitional formula for `PolyMapIndependentIncrements`. -/
theorem polyMapIndependentIncrements_def {n d : ℕ} (F : PolyMapData n d) :
    PolyMapIndependentIncrements F =
      LinearIndependent ℝ (fun o : Option {α : Fin n →₀ ℕ // α ≠ 0} ↦
        Option.elim o (1 : MvPolynomial (Fin n) ℝ)
          fun α ↦ F.pullbackPoly (monomial α.1 1) - monomial α.1 1) :=
  by rfl

/-- Characterization of `PolyMapIndependentIncrements`. -/
@[simp, grind =] theorem polyMapIndependentIncrements_iff {n d : ℕ} {F : PolyMapData n d} :
    PolyMapIndependentIncrements F ↔
      LinearIndependent ℝ (fun o : Option {α : Fin n →₀ ℕ // α ≠ 0} ↦
        Option.elim o (1 : MvPolynomial (Fin n) ℝ)
          fun α ↦ F.pullbackPoly (monomial α.1 1) - monomial α.1 1) :=
  Iff.rfl

/-- Disproof of the literal inclusion of `α = 0` in Assumption 4.1(1) (`00-content.tex:298`):
including `α = 0` produces the zero polynomial `[f(x)]^0 - x^0 = 0`, making the family linearly
dependent for every polynomial map `F`. -/
theorem not_linearIndependent_with_zero_increment {n d : ℕ} (F : PolyMapData n d) :
    ¬ LinearIndependent ℝ (fun o : Option (Fin n →₀ ℕ) ↦
      Option.elim o (1 : MvPolynomial (Fin n) ℝ)
        fun α ↦ F.pullbackPoly (monomial α 1) - monomial α 1) := by
  intro hlin
  have hzero : (Option.elim (some (0 : Fin n →₀ ℕ)) (1 : MvPolynomial (Fin n) ℝ)
      fun α ↦ F.pullbackPoly (monomial α 1) - monomial α 1) = 0 := by
    simp [F.pullbackPoly_def]
  exact hlin.ne_zero (some 0) hzero

/-- Reduced exact linear constraint matrix `B ∈ ℝ^{k_x × ℓ_x}` obtained by replacing the zero
`0`-th row of `A_{kℓ}` with the normalization row `eᵀ` (`if β.1 = 0 then 1 else 0`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedExtendedInvarianceMatrix {n d : ℕ} (F : PolyMapData n d) (k l : ℕ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  Matrix.of fun α β ↦
    if α.1 = 0 then (if β.1 = 0 then 1 else 0) else extendedInvarianceMatrix F k l α β

/-- Explicit definitional formula for `reducedExtendedInvarianceMatrix`. -/
theorem reducedExtendedInvarianceMatrix_def {n d : ℕ} (F : PolyMapData n d) (k l : ℕ) :
    reducedExtendedInvarianceMatrix F k l =
      Matrix.of fun (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) ↦
        if α.1 = 0 then (if β.1 = 0 then 1 else 0) else extendedInvarianceMatrix F k l α β :=
  by rfl

/-- Entry `(α, β)` of `reducedExtendedInvarianceMatrix F k l`. -/
@[simp, grind =] lemma reducedExtendedInvarianceMatrix_apply {n d : ℕ} (F : PolyMapData n d)
    (k l : ℕ) (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) :
    reducedExtendedInvarianceMatrix F k l α β =
      if α.1 = 0 then (if β.1 = 0 then 1 else 0) else extendedInvarianceMatrix F k l α β := by
  unfold reducedExtendedInvarianceMatrix; rfl

/-- Reduced data-driven constraint matrix `B_m ∈ ℝ^{k_x × ℓ_x}` obtained by replacing the `0`-th
row of `L_{kℓ}` with `eᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def reducedApproxLieMatrix {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  Matrix.of fun α β ↦
    if α.1 = 0 then (if β.1 = 0 then 1 else 0) else approxLieMatrix k l m x z α β

/-- Explicit definitional formula for `reducedApproxLieMatrix`. -/
theorem reducedApproxLieMatrix_def {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ) :
    reducedApproxLieMatrix k l m x z =
      Matrix.of fun (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) ↦
        if α.1 = 0 then (if β.1 = 0 then 1 else 0) else approxLieMatrix k l m x z α β := by
  unfold reducedApproxLieMatrix; rfl

/-- Entry `(α, β)` of `reducedApproxLieMatrix k l m x z`. -/
@[simp, grind =] lemma reducedApproxLieMatrix_apply {n : ℕ} (k l m : ℕ) (x z : Fin m → Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) :
    reducedApproxLieMatrix k l m x z α β =
      if α.1 = 0 then (if β.1 = 0 then 1 else 0) else approxLieMatrix k l m x z α β := by
  unfold reducedApproxLieMatrix; rfl

/-- Right-hand side vector `c ∈ ℝ^{k_x}` (`c₀ = 1`, `c_α = 0` for `α ≠ 0`) for the reduced linear
equality system `B y = c`. -/
@[nolint defsWithUnderscore]
def reducedConstraintRhs {n : ℕ} (k : ℕ) : BoundedDegreeIndex (Fin n) k → ℝ :=
  fun α ↦ if α.1 = 0 then 1 else 0

/-- Explicit definitional formula for `reducedConstraintRhs`. -/
theorem reducedConstraintRhs_def {n : ℕ} (k : ℕ) :
    reducedConstraintRhs (n := n) k = fun α ↦ if α.1 = 0 then 1 else 0 := by
  unfold reducedConstraintRhs; rfl

/-- Entry `α` of `reducedConstraintRhs k`. -/
@[simp, grind =] lemma reducedConstraintRhs_apply {n : ℕ} (k : ℕ)
    (α : BoundedDegreeIndex (Fin n) k) :
    reducedConstraintRhs k α = if α.1 = 0 then 1 else 0 := by
  unfold reducedConstraintRhs; rfl

private lemma extendedInvarianceMatrix_row_zero_eq_zero {n d : ℕ} (F : PolyMapData n d)
    (k l : ℕ) {α : BoundedDegreeIndex (Fin n) k} (hα : α.1 = 0)
    (β : BoundedDegreeIndex (Fin n) l) :
    extendedInvarianceMatrix F k l α β = 0 := by
  rw [extendedInvarianceMatrix_apply]
  split_ifs with hdeg
  · rw [invarianceMatrix_apply, hα, monomial_zero', F.pullbackPoly_def]; simp
  · rfl

private lemma dotProduct_unitZero_eq {n l : ℕ} (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    (∑ β : BoundedDegreeIndex (Fin n) l, (if β.1 = 0 then (1 : ℝ) else 0) * y β) =
      y ⟨0, Nat.zero_le l⟩ := by
  rw [Finset.sum_eq_single ⟨0, Nat.zero_le l⟩]
  · simp
  · intro β _ hβ
    have hne : β.1 ≠ 0 := fun h ↦ hβ (Subtype.ext h)
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Equivalence `B y = c ↔ A_{kℓ} y = 0 ∧ y₀ = 1` for the exact reduced constraint matrix. -/
theorem reducedExtendedInvarianceMatrix_mulVec_eq_iff {n d : ℕ}
    (F : PolyMapData n d) (k l : ℕ) (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    (reducedExtendedInvarianceMatrix F k l).mulVec y = reducedConstraintRhs k ↔
      (extendedInvarianceMatrix F k l).mulVec y = 0 ∧ y ⟨0, Nat.zero_le _⟩ = 1 := by
  constructor
  · intro hB
    refine ⟨?_, ?_⟩
    · ext α; rw [Pi.zero_apply]
      by_cases hα : α.1 = 0
      · simp only [Matrix.mulVec, dotProduct, extendedInvarianceMatrix_row_zero_eq_zero F k l hα,
          zero_mul, Finset.sum_const_zero]
      · have hαB := congrFun hB α
        simp only [Matrix.mulVec, dotProduct, reducedExtendedInvarianceMatrix_apply,
          reducedConstraintRhs_apply, hα, ↓reduceIte] at hαB ⊢
        exact hαB
    · have h0B := congrFun hB ⟨0, Nat.zero_le k⟩
      simp only [Matrix.mulVec, dotProduct, reducedExtendedInvarianceMatrix_apply,
        reducedConstraintRhs_apply, ↓reduceIte] at h0B
      rwa [dotProduct_unitZero_eq] at h0B
  · rintro ⟨hA, hy0⟩; ext α
    by_cases hα : α.1 = 0
    · simp only [Matrix.mulVec, dotProduct, reducedExtendedInvarianceMatrix_apply,
        reducedConstraintRhs_apply, hα, ↓reduceIte]
      rw [dotProduct_unitZero_eq, hy0]
    · have hαA := congrFun hA α
      simp only [Matrix.mulVec, dotProduct, reducedExtendedInvarianceMatrix_apply,
        reducedConstraintRhs_apply, hα, ↓reduceIte, Pi.zero_apply] at hαA ⊢
      exact hαA

/-- When `edmdDataMatrixP l m x` has full row rank, `B_m y = c ↔ L_{kℓ} y = 0 ∧ y₀ = 1`. -/
theorem reducedApproxLieMatrix_mulVec_eq_iff_of_rank_eq {n k l m : ℕ}
    {x z : Fin m → Fin n → ℝ}
    (hP : (edmdDataMatrixP l m x).rank = Fintype.card (BoundedDegreeIndex (Fin n) l))
    (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    (reducedApproxLieMatrix k l m x z).mulVec y = reducedConstraintRhs k ↔
      (approxLieMatrix k l m x z).mulVec y = 0 ∧ y ⟨0, Nat.zero_le _⟩ = 1 := by
  have hrow0 : ∀ {α : BoundedDegreeIndex (Fin n) k} (hα : α.1 = 0)
      (β : BoundedDegreeIndex (Fin n) l), approxLieMatrix k l m x z α β = 0 := by
    intro α hα β
    have hQ : ∀ i : Fin m, edmdDataMatrixQ k m z α i =
        (monomialProjectionMatrix (n := n) k l * edmdDataMatrixP l m x) α i := by
      intro i
      rw [edmdDataMatrixQ_apply, monomialVec_apply, hα, Matrix.mul_apply]
      simp only [Finsupp.zero_apply, pow_zero, Finset.prod_const_one,
        monomialProjectionMatrix_apply, edmdDataMatrixP_apply]
      rw [Finset.sum_eq_single (⟨0, Nat.zero_le l⟩ : BoundedDegreeIndex (Fin n) l)]
      · simp [hα, monomialVec_apply]
      · intro γ _ hγ
        have hne : γ.1 ≠ 0 := fun h ↦ hγ (Subtype.ext h)
        simp [hα, hne.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hQP : (edmdDataMatrixQ k m z * (edmdDataMatrixP l m x).pinv) α β =
        monomialProjectionMatrix k l α β := by
      calc (edmdDataMatrixQ k m z * (edmdDataMatrixP l m x).pinv) α β
          = ∑ i : Fin m, edmdDataMatrixQ k m z α i * (edmdDataMatrixP l m x).pinv i β := rfl
        _ = ∑ i : Fin m, (monomialProjectionMatrix (n := n) k l * edmdDataMatrixP l m x) α i *
              (edmdDataMatrixP l m x).pinv i β := by congr 1; ext i; rw [hQ i]
        _ = ((monomialProjectionMatrix (n := n) k l * edmdDataMatrixP l m x) *
              (edmdDataMatrixP l m x).pinv) α β := rfl
        _ = (monomialProjectionMatrix (n := n) k l *
              (edmdDataMatrixP l m x * (edmdDataMatrixP l m x).pinv)) α β := by
            rw [Matrix.mul_assoc]
        _ = monomialProjectionMatrix k l α β := by rw [mul_pinv_of_rank_eq hP, Matrix.mul_one]
    rw [approxLieMatrix_def, approxKoopmanMatrix_def, Matrix.sub_apply, hQP, sub_self]
  constructor
  · intro hB
    refine ⟨?_, ?_⟩
    · ext α; rw [Pi.zero_apply]
      by_cases hα : α.1 = 0
      · simp only [Matrix.mulVec, dotProduct, hrow0 hα, zero_mul, Finset.sum_const_zero]
      · have hαB := congrFun hB α
        simp only [Matrix.mulVec, dotProduct, reducedApproxLieMatrix_apply,
          reducedConstraintRhs_apply, hα, ↓reduceIte] at hαB ⊢
        exact hαB
    · have h0B := congrFun hB ⟨0, Nat.zero_le k⟩
      simp only [Matrix.mulVec, dotProduct, reducedApproxLieMatrix_apply,
        reducedConstraintRhs_apply, ↓reduceIte] at h0B
      rwa [dotProduct_unitZero_eq] at h0B
  · rintro ⟨hL, hy0⟩; ext α
    by_cases hα : α.1 = 0
    · simp only [Matrix.mulVec, dotProduct, reducedApproxLieMatrix_apply,
        reducedConstraintRhs_apply, hα, ↓reduceIte]
      rw [dotProduct_unitZero_eq, hy0]
    · have hαL := congrFun hL α
      simp only [Matrix.mulVec, dotProduct, reducedApproxLieMatrix_apply,
        reducedConstraintRhs_apply, hα, ↓reduceIte, Pi.zero_apply] at hαL ⊢
      exact hαL

/-- Under Assumption 4.1(i) (`PolyMapIndependentIncrements F`) and `d * k ≤ l`, the reduced
constraint matrix `B = reducedExtendedInvarianceMatrix F k l` has full row rank
`Fintype.card (BoundedDegreeIndex (Fin n) k)`. -/
theorem rank_reducedExtendedInvarianceMatrix {n d k l : ℕ}
    (F : PolyMapData n d) (hFindep : PolyMapIndependentIncrements F) (hkl : d * k ≤ l) :
    (reducedExtendedInvarianceMatrix F k l).rank =
      Fintype.card (BoundedDegreeIndex (Fin n) k) := by
  have hinj : Function.Injective (reducedExtendedInvarianceMatrix F k l).vecMul := by
    intro w₁ w₂ hw12
    dsimp only at hw12
    set w : BoundedDegreeIndex (Fin n) k → ℝ := w₁ - w₂
    have hw : (reducedExtendedInvarianceMatrix F k l).vecMul w = 0 := by
      rw [Matrix.sub_vecMul, hw12, sub_self]
    let q : BoundedDegreeIndex (Fin n) k → MvPolynomial (Fin n) ℝ := fun α ↦
      if α.1 = 0 then 1 else F.pullbackPoly (monomial α.1 1) - monomial α.1 1
    have hq_deg : ∀ α : BoundedDegreeIndex (Fin n) k, (q α).totalDegree ≤ l := by
      intro α; dsimp only [q]
      split_ifs with hα
      · simp
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact ((F.totalDegree_pullbackPoly_le _).trans
            (Nat.mul_le_mul_left d ((totalDegree_monomial_le _ _).trans α.2))).trans hkl
        · exact ((totalDegree_monomial_le _ _).trans
            (α.2.trans (Nat.le_mul_of_pos_left k F.d_pos))).trans hkl
    have hq_coeff : ∀ (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l),
        (q α).coeff β.1 = reducedExtendedInvarianceMatrix F k l α β := by
      intro α β
      rw [reducedExtendedInvarianceMatrix_apply]
      by_cases hα : α.1 = 0
      · simp only [q, hα, ↓reduceIte, coeff_one]
        by_cases hβ : β.1 = 0 <;> simp [hβ, eq_comm]
      · simp only [q, hα, ↓reduceIte, extendedInvarianceMatrix_apply]
        split_ifs with hdeg
        · rw [invarianceMatrix_apply]
        · have hpdeg : (F.pullbackPoly (monomial α.1 1) - monomial α.1 1).totalDegree ≤ d * k := by
            refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
            · exact (F.totalDegree_pullbackPoly_le _).trans
                (Nat.mul_le_mul_left d ((totalDegree_monomial_le _ _).trans α.2))
            · exact (totalDegree_monomial_le _ _).trans
                (α.2.trans (Nat.le_mul_of_pos_left k F.d_pos))
          exact coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hpdeg (Nat.not_le.mp hdeg))
    let P : MvPolynomial (Fin n) ℝ := ∑ α : BoundedDegreeIndex (Fin n) k, w α • q α
    have hP_deg : P.totalDegree ≤ l :=
      totalDegree_finsetSum_le fun α _ ↦ (totalDegree_smul_le _ _).trans (hq_deg α)
    have hP_zero : P = 0 := by
      ext s; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hs : s.degree ≤ l
      · dsimp only [P]; rw [coeff_sum]
        have hsum :
            ∑ α : BoundedDegreeIndex (Fin n) k, (w α • q α).coeff s =
              ((reducedExtendedInvarianceMatrix F k l).vecMul w) ⟨s, hs⟩ := by
          simp only [coeff_smul, smul_eq_mul, Matrix.vecMul, dotProduct]
          exact Finset.sum_congr rfl fun α _ ↦ by rw [hq_coeff α ⟨s, hs⟩]
        rw [hsum, hw, Pi.zero_apply]
      · exact coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hP_deg (Nat.not_le.mp hs))
    let emb : BoundedDegreeIndex (Fin n) k ↪ Option {α : Fin n →₀ ℕ // α ≠ 0} :=
      ⟨fun α ↦ if h : α.1 = 0 then none else some ⟨α.1, h⟩, by
        intro α₁ α₂ h; dsimp only at h
        split_ifs at h with h1 h2 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · have hval : (⟨α₁.1, h1⟩ : {α : Fin n →₀ ℕ // α ≠ 0}) = ⟨α₂.1, h2⟩ := Option.some.inj h
          exact Subtype.ext (congrArg (Subtype.val : {α : Fin n →₀ ℕ // α ≠ 0} → _) hval)⟩
    let fam : Option {α : Fin n →₀ ℕ // α ≠ 0} → MvPolynomial (Fin n) ℝ :=
      fun o ↦ Option.elim o (1 : MvPolynomial (Fin n) ℝ)
        fun α ↦ F.pullbackPoly (monomial α.1 1) - monomial α.1 1
    have hlin : LinearIndependent ℝ (fam ∘ emb) :=
      (polyMapIndependentIncrements_iff.mp hFindep).comp emb emb.injective
    have hP_eq : ∑ α : BoundedDegreeIndex (Fin n) k, w α • (fam ∘ emb) α = 0 := by
      have hcongr : ∀ α : BoundedDegreeIndex (Fin n) k, (fam ∘ emb) α = q α := by
        intro α
        change
          (if h : α.1 = 0 then (none : Option {α : Fin n →₀ ℕ // α ≠ 0})
            else some ⟨α.1, h⟩).elim
            (1 : MvPolynomial (Fin n) ℝ)
            (fun β ↦ F.pullbackPoly (monomial β.1 1) - monomial β.1 1) = q α
        dsimp only [q]
        split_ifs <;> rfl
      simp_rw [hcongr]; exact hP_zero
    ext α
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin w hP_eq α)
  have hunit : IsUnit ((reducedExtendedInvarianceMatrix F k l) *
      (reducedExtendedInvarianceMatrix F k l)ᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective _).mpr hinj
  exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mp hunit

end AssumptionsAndFullRank

/-! ### Strong-law convergence of EDMD Gram matrices and approximate Lie derivatives -/

section StrongLawEDMD

/-- Cross-moment matrix `H_{kℓ} ∈ ℝ^{k_x × ℓ_x}` of a map `f : ℝⁿ → ℝⁿ` with `(α, β)`-entry
`∫ x, (f(x))^α x^β dν(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def mapCrossMomentMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (k l : ℕ)
    (ν : Measure (Fin n → ℝ)) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  Matrix.of fun α β ↦ ∫ x, monomialVec k (f x) α * monomialVec l x β ∂ν

/-- Explicit definitional formula for `mapCrossMomentMatrix`. -/
theorem mapCrossMomentMatrix_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (k l : ℕ)
    (ν : Measure (Fin n → ℝ)) :
    mapCrossMomentMatrix f k l ν =
      Matrix.of fun α β ↦ ∫ x, monomialVec k (f x) α * monomialVec l x β ∂ν := by
  unfold mapCrossMomentMatrix; rfl

/-- Entry `(α, β)` of `mapCrossMomentMatrix f k l ν`. -/
@[simp, grind =] lemma mapCrossMomentMatrix_apply {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (k l : ℕ) (ν : Measure (Fin n → ℝ))
    (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) :
    mapCrossMomentMatrix f k l ν α β =
      ∫ x, monomialVec k (f x) α * monomialVec l x β ∂ν := by
  unfold mapCrossMomentMatrix; rfl

/-- Cross-moment matrix `H_{kℓ} ∈ ℝ^{k_x × ℓ_x}` with `(α, β)`-entry
`∫ x, (f(x))^α x^β dν(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def crossMomentMatrix {n d : ℕ} (F : PolyMapData n d) (k l : ℕ)
    (ν : Measure (Fin n → ℝ)) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  Matrix.of fun α β ↦
    measureRieszFunctional ν (F.pullbackPoly (monomial α.1 1) * monomial β.1 1)

/-- Explicit definitional formula for `crossMomentMatrix`. -/
theorem crossMomentMatrix_def {n d : ℕ} (F : PolyMapData n d) (k l : ℕ)
    (ν : Measure (Fin n → ℝ)) :
    crossMomentMatrix F k l ν =
      Matrix.of fun α β ↦
        measureRieszFunctional ν (F.pullbackPoly (monomial α.1 1) * monomial β.1 1) :=
  by rfl

/-- Entry `(α, β)` of `crossMomentMatrix F k l ν`. -/
@[simp, grind =] lemma crossMomentMatrix_apply {n d : ℕ} (F : PolyMapData n d) (k l : ℕ)
    (ν : Measure (Fin n → ℝ)) (α : BoundedDegreeIndex (Fin n) k)
    (β : BoundedDegreeIndex (Fin n) l) :
    crossMomentMatrix F k l ν α β =
      measureRieszFunctional ν (F.pullbackPoly (monomial α.1 1) * monomial β.1 1) := by
  unfold crossMomentMatrix; rfl

/-- For a polynomial map `F` and a finite measure `ν` supported on a compact set `X`,
`mapCrossMomentMatrix F.evalMap k l ν` coincides with `crossMomentMatrix F k l ν`. -/
theorem mapCrossMomentMatrix_evalMap_eq_crossMomentMatrix {n d : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) (F : PolyMapData n d) (k l : ℕ) {ν : Measure (Fin n → ℝ)}
    [IsFiniteMeasure ν] (hνX : ν Xᶜ = 0) :
    mapCrossMomentMatrix F.evalMap k l ν = crossMomentMatrix F k l ν := by
  ext α β
  rw [mapCrossMomentMatrix_apply, crossMomentMatrix_apply, measureRieszFunctional_def,
    rieszFunctional_measureMoment_eq_integral' hX hνX]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [map_mul, F.eval_pullbackPoly, eval_monomial_eq_monomialVec, eval_monomial_eq_monomialVec]

private lemma integrable_of_continuousOn_isCompact' {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContinuousOn φ X) :
    Integrable φ μ := by
  have hmem : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr hμX
  rw [← Measure.restrict_eq_self_of_ae_mem hmem]
  exact hφ.integrableOn_compact hX

/-- Strong-law convergence of the empirical state-dictionary Gram matrix
`(m : ℝ)⁻¹ • (P_m * P_mᵀ)` to `momentMatrix l (measureRieszFunctional ν)`. -/
theorem ae_tendsto_edmdGramMatrixP {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    (ν : ProbabilityMeasure (Fin n → ℝ)) (hνX : (ν : Measure (Fin n → ℝ)) Xᶜ = 0) (l : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      Tendsto
        (fun m : ℕ ↦
          (m : ℝ)⁻¹ •
            (edmdDataMatrixP l m (fun i ↦ ω i) * (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ))
        atTop (𝓝 (momentMatrix l (measureRieszFunctional (ν : Measure (Fin n → ℝ))))) := by
  have h_entry :
      ∀ p : BoundedDegreeIndex (Fin n) l × BoundedDegreeIndex (Fin n) l,
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
          Tendsto
            (fun m : ℕ ↦
              ((m : ℝ)⁻¹ •
                (edmdDataMatrixP l m (fun i ↦ ω i) *
                  (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ)) p.1 p.2)
            atTop
            (𝓝 (momentMatrix l (measureRieszFunctional (ν : Measure (Fin n → ℝ))) p.1 p.2)) := by
    rintro ⟨α, β⟩
    have hint := integrable_eval_of_isCompact' hX hνX (μ := (ν : Measure (Fin n → ℝ)))
      (monomial (α.1 + β.1) 1)
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi (ν : Measure (Fin n → ℝ)) hint]
      with ω hω
    have heq :
        (fun m : ℕ ↦
          ((m : ℝ)⁻¹ •
            (edmdDataMatrixP l m (fun i ↦ ω i) *
              (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ)) α β) =
        fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, eval (ω i) (monomial (α.1 + β.1) 1) := by
      ext m
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        edmdDataMatrixP_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range fun i ↦ monomialVec l (ω i) α * monomialVec l (ω i) β]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ monomialVec_mul_monomialVec (ω i) α β
    rw [heq, momentMatrix_apply, measureRieszFunctional_def,
      rieszFunctional_measureMoment_eq_integral' hX hνX]
    exact hω
  filter_upwards [eventually_all.mpr h_entry] with ω hω
  refine tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ hω (α, β)

/-- Strong-law convergence of the empirical cross-dictionary Gram matrix
`(m : ℝ)⁻¹ • (Q_m * P_mᵀ)` to `mapCrossMomentMatrix f k l ν` for any map `f` continuous on `X`. -/
theorem ae_tendsto_edmdCrossMatrixQP_of_continuousOn {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContinuousOn f X)
    (ν : ProbabilityMeasure (Fin n → ℝ)) (hνX : (ν : Measure (Fin n → ℝ)) Xᶜ = 0) (k l : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      Tendsto
        (fun m : ℕ ↦
          (m : ℝ)⁻¹ •
            (edmdDataMatrixQ k m (fun i ↦ f (ω i)) *
              (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ))
        atTop (𝓝 (mapCrossMomentMatrix f k l (ν : Measure (Fin n → ℝ)))) := by
  have h_entry :
      ∀ p : BoundedDegreeIndex (Fin n) k × BoundedDegreeIndex (Fin n) l,
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
          Tendsto
            (fun m : ℕ ↦
              ((m : ℝ)⁻¹ •
                (edmdDataMatrixQ k m (fun i ↦ f (ω i)) *
                  (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ)) p.1 p.2)
            atTop
            (𝓝 (mapCrossMomentMatrix f k l (ν : Measure (Fin n → ℝ)) p.1 p.2)) := by
    rintro ⟨α, β⟩
    have hcont : ContinuousOn (fun x ↦ monomialVec k (f x) α * monomialVec l x β) X := by
      have h1 : ContinuousOn (fun x ↦ monomialVec k (f x) α) X := by
        simpa only [Function.comp_def, eval_monomial_eq_monomialVec] using
          (continuous_eval' (monomial α.1 1)).comp_continuousOn hf
      have h2 : ContinuousOn (fun x ↦ monomialVec l x β) X := by
        simpa only [← eval_monomial_eq_monomialVec] using
          (continuous_eval' (monomial β.1 1)).continuousOn
      exact h1.mul h2
    have hint := integrable_of_continuousOn_isCompact' hX hνX
      (μ := (ν : Measure (Fin n → ℝ))) hcont
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi (ν : Measure (Fin n → ℝ)) hint]
      with ω hω
    have heq :
        (fun m : ℕ ↦
          ((m : ℝ)⁻¹ •
            (edmdDataMatrixQ k m (fun i ↦ f (ω i)) *
              (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ)) α β) =
        fun m : ℕ ↦
          (m : ℝ)⁻¹ •
            ∑ i ∈ Finset.range m, monomialVec k (f (ω i)) α * monomialVec l (ω i) β := by
      ext m
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        edmdDataMatrixQ_apply, edmdDataMatrixP_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range fun i ↦ monomialVec k (f (ω i)) α * monomialVec l (ω i) β]
    rw [heq, mapCrossMomentMatrix_apply]
    exact hω
  filter_upwards [eventually_all.mpr h_entry] with ω hω
  refine tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ hω (α, β)

/-- Strong-law convergence of the empirical cross-dictionary Gram matrix
`(m : ℝ)⁻¹ • (Q_m * P_mᵀ)` to `crossMomentMatrix F k l ν`. -/
theorem ae_tendsto_edmdCrossMatrixQP {n d : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    (F : PolyMapData n d) (ν : ProbabilityMeasure (Fin n → ℝ))
    (hνX : (ν : Measure (Fin n → ℝ)) Xᶜ = 0) (k l : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      Tendsto
        (fun m : ℕ ↦
          (m : ℝ)⁻¹ •
            (edmdDataMatrixQ k m (fun i ↦ F.evalMap (ω i)) *
              (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ))
        atTop (𝓝 (crossMomentMatrix F k l (ν : Measure (Fin n → ℝ)))) := by
  rw [← mapCrossMomentMatrix_evalMap_eq_crossMomentMatrix hX F k l hνX]
  exact ae_tendsto_edmdCrossMatrixQP_of_continuousOn hX F.continuous_evalMap.continuousOn ν hνX k l

/-- Almost-sure eventual full row rank of `edmdDataMatrixP l m (fun i ↦ ω i)` when the sampling
measure `ν` has non-algebraic support. -/
theorem ae_eventually_rank_edmdDataMatrixP {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    (ν : ProbabilityMeasure (Fin n → ℝ)) (hνX : (ν : Measure (Fin n → ℝ)) Xᶜ = 0)
    (hν : HasNonAlgebraicSupport (ν : Measure (Fin n → ℝ))) (l : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      ∀ᶠ m in atTop,
        (edmdDataMatrixP l m (fun i ↦ ω i)).rank = Fintype.card (BoundedDegreeIndex (Fin n) l) := by
  have hM := isUnit_momentMatrix_measureRieszFunctional hX hνX hν l
  have hdet_ne :
      (momentMatrix l (measureRieszFunctional (ν : Measure (Fin n → ℝ)))).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hM).ne_zero
  filter_upwards [ae_tendsto_edmdGramMatrixP hX ν hνX l] with ω hω
  have hdet_lim :
      Tendsto
        (fun m : ℕ ↦
          ((m : ℝ)⁻¹ •
            (edmdDataMatrixP l m (fun i ↦ ω i) * (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ)).det)
        atTop
        (𝓝 (momentMatrix l (measureRieszFunctional (ν : Measure (Fin n → ℝ)))).det) :=
    (continuous_id.matrix_det.tendsto _).comp hω
  refine (hdet_lim.eventually_ne hdet_ne).mono fun m hm ↦ ?_
  by_cases hcard : Fintype.card (BoundedDegreeIndex (Fin n) l) = 0
  · have hle := Matrix.rank_le_card_height (edmdDataMatrixP l m fun i ↦ ω i)
    omega
  · rw [Matrix.det_smul] at hm
    have hdetP :
        (edmdDataMatrixP l m (fun i ↦ ω i) * (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ).det ≠ 0 :=
      right_ne_zero_of_mul hm
    have htr : (edmdDataMatrixP l m (fun i ↦ ω i))ᴴ = (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ := by
      ext α i; simp
    have hunit : IsUnit
        (edmdDataMatrixP l m (fun i ↦ ω i) * (edmdDataMatrixP l m (fun i ↦ ω i))ᴴ) := by
      rw [htr]; exact (Matrix.isUnit_iff_isUnit_det _).mpr hdetP.isUnit
    exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mp hunit

/-- **Theorem 4.2 (`[bramburger2023auxiliary, Theorem 4.1]`)**: for any map `f : ℝⁿ → ℝⁿ`
continuous on a compact set `X`, any `k ≤ l`, and any sampling measure `ν` supported on `X` with
non-algebraic support, almost surely as `m → ∞`, `approxLieMatrix k l m` converges to
`H_{kℓ} M_ν⁻¹ - Θ_{kℓ}` and `approxLieOp k l m c pt` converges to the `L²(ν)`-orthogonal projection
of `x ↦ c ⬝ᵥ monomialVec k (f x) - c ⬝ᵥ monomialVec k x` onto the space of degree-`≤ l`
polynomials. -/
theorem ae_tendsto_approxLieOp_and_l2_orthogonality {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContinuousOn f X)
    (ν : ProbabilityMeasure (Fin n → ℝ)) (hνX : (ν : Measure (Fin n → ℝ)) Xᶜ = 0)
    (hν : HasNonAlgebraicSupport (ν : Measure (Fin n → ℝ))) {k l : ℕ} (hkl : k ≤ l) :
    let Mν := momentMatrix l (measureRieszFunctional (ν : Measure (Fin n → ℝ)))
    let Hkℓ := mapCrossMomentMatrix f k l (ν : Measure (Fin n → ℝ))
    let Llim := Hkℓ * Mν⁻¹ - monomialProjectionMatrix k l
    (∀ (c : BoundedDegreeIndex (Fin n) k → ℝ) (w : BoundedDegreeIndex (Fin n) l → ℝ),
      ∫ x, dotProduct w (monomialVec l x) *
        (dotProduct c (Llim.mulVec (monomialVec l x)) -
          (dotProduct c (monomialVec k (f x)) - dotProduct c (monomialVec k x)))
        ∂(ν : Measure (Fin n → ℝ)) = 0) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      Tendsto
        (fun m : ℕ ↦
          approxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ f (ω i)))
        atTop (𝓝 Llim) ∧
      ∀ (c : BoundedDegreeIndex (Fin n) k → ℝ) (pt : Fin n → ℝ),
        Tendsto
          (fun m : ℕ ↦
            approxLieOp k l m (fun i ↦ ω i) (fun i ↦ f (ω i)) c pt)
          atTop (𝓝 (dotProduct c (Llim.mulVec (monomialVec l pt)))) := by
  intro Mν Hkℓ Llim
  have hM_pos : Mν.PosDef := posDef_momentMatrix_measureRieszFunctional hX hνX hν l
  have hM_unit : IsUnit Mν := hM_pos.posSemidef.posDef_iff_isUnit.mp hM_pos
  have hM_symm : Mν.IsSymm := momentMatrix_isSymm l _
  refine ⟨?_, ?_⟩
  · intro c w
    have hM_inv_symm : (Mν⁻¹)ᵀ = Mν⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_symm.eq]
    have hM_mul_inv : Mν * Mν⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Mν ((Matrix.isUnit_iff_isUnit_det Mν).mp hM_unit)
    have hlin_alg :
        Mν.mulVec (Llimᵀ.mulVec c) =
          Hkℓᵀ.mulVec c - Mν.mulVec ((monomialProjectionMatrix k l)ᵀ.mulVec c) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
      congr 1
      dsimp only [Llim]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, hM_inv_symm, Matrix.mul_sub,
        ← Matrix.mul_assoc, hM_mul_inv, Matrix.one_mul]
    have hint_dbl : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
        (a : ι₁ → ι₂ → ℝ) (P : ι₁ → ι₂ → MvPolynomial (Fin n) ℝ),
        Integrable (fun x ↦ ∑ i : ι₁, ∑ j : ι₂, a i j * eval x (P i j))
          (ν : Measure (Fin n → ℝ)) ∧
        (∫ x, (∑ i : ι₁, ∑ j : ι₂, a i j * eval x (P i j)) ∂(ν : Measure (Fin n → ℝ))) =
          ∑ i : ι₁, ∑ j : ι₂, a i j * measureRieszFunctional (ν : Measure (Fin n → ℝ)) (P i j) := by
      intro ι₁ ι₂ _ _ a P
      have hi_int : ∀ i : ι₁, Integrable (fun x ↦ ∑ j : ι₂, a i j * eval x (P i j))
          (ν : Measure (Fin n → ℝ)) := fun i ↦
        integrable_finsetSum' fun j _ ↦ (integrable_eval_of_isCompact' hX hνX _).const_mul _
      refine ⟨integrable_finsetSum' fun i _ ↦ hi_int i, ?_⟩
      rw [integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦
        (integrable_eval_of_isCompact' hX hνX _).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, measureRieszFunctional_def,
        rieszFunctional_measureMoment_eq_integral' hX hνX]
    have hdot1 : ∀ x : Fin n → ℝ,
        dotProduct w (monomialVec l x) * dotProduct c (Llim.mulVec (monomialVec l x)) =
          ∑ β : BoundedDegreeIndex (Fin n) l, ∑ γ : BoundedDegreeIndex (Fin n) l,
            w β * (Llimᵀ.mulVec c) γ * eval x (monomial (β.1 + γ.1) 1) := by
      intro x
      have htrans : dotProduct c (Llim.mulVec (monomialVec l x)) =
          dotProduct (monomialVec l x) (Llimᵀ.mulVec c) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rw [htrans]
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← monomialVec_mul_monomialVec]; ring
    have hdot3 : ∀ x : Fin n → ℝ,
        dotProduct w (monomialVec l x) * dotProduct c (monomialVec k x) =
          ∑ β : BoundedDegreeIndex (Fin n) l, ∑ α : BoundedDegreeIndex (Fin n) k,
            w β * c α * eval x (monomial (α.1 + β.1) 1) := by
      intro x
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      have hmul :
          eval x (monomial β.1 (1 : ℝ)) * eval x (monomial α.1 (1 : ℝ)) =
            eval x (monomial (α.1 + β.1) 1) := by
        rw [← map_mul, monomial_mul_monomial, mul_one, add_comm]
      rw [← eval_monomial_eq_monomialVec x α, ← eval_monomial_eq_monomialVec x β]
      linear_combination w β * c α * hmul
    obtain ⟨hint1_int, hint1_eq⟩ := hint_dbl (fun β γ ↦ w β * (Llimᵀ.mulVec c) γ)
      (fun β γ ↦ monomial (β.1 + γ.1) 1)
    obtain ⟨hint3_int, hint3_eq⟩ := hint_dbl (fun β α ↦ w β * c α)
      (fun β α ↦ monomial (α.1 + β.1) 1)
    simp_rw [← hdot1] at hint1_int hint1_eq
    simp_rw [← hdot3] at hint3_int hint3_eq
    have hint1 :
        ∫ x, dotProduct w (monomialVec l x) * dotProduct c (Llim.mulVec (monomialVec l x))
          ∂(ν : Measure (Fin n → ℝ)) =
        dotProduct w (Mν.mulVec (Llimᵀ.mulVec c)) := by
      rw [hint1_eq]
      change (∑ β, ∑ γ, w β * (Llimᵀ.mulVec c) γ *
        measureRieszFunctional (ν : Measure (Fin n → ℝ)) (monomial (β.1 + γ.1) 1)) =
        ∑ β, w β * ∑ γ, Mν β γ * (Llimᵀ.mulVec c) γ
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp only [Mν]
      rw [momentMatrix_apply]; ring
    have hcont2 : ∀ (β : BoundedDegreeIndex (Fin n) l) (α : BoundedDegreeIndex (Fin n) k),
        ContinuousOn (fun x ↦ w β * c α * (monomialVec k (f x) α * monomialVec l x β)) X := by
      intro β α
      have h1 : ContinuousOn (fun x ↦ monomialVec k (f x) α) X := by
        simpa only [Function.comp_def, eval_monomial_eq_monomialVec] using
          (continuous_eval' (monomial α.1 1)).comp_continuousOn hf
      have h2 : ContinuousOn (fun x ↦ monomialVec l x β) X := by
        simpa only [← eval_monomial_eq_monomialVec] using
          (continuous_eval' (monomial β.1 1)).continuousOn
      exact continuousOn_const.mul (h1.mul h2)
    have hint2_term : ∀ (β : BoundedDegreeIndex (Fin n) l) (α : BoundedDegreeIndex (Fin n) k),
        Integrable (fun x ↦ w β * c α * (monomialVec k (f x) α * monomialVec l x β))
          (ν : Measure (Fin n → ℝ)) :=
      fun β α ↦ integrable_of_continuousOn_isCompact' hX hνX (hcont2 β α)
    have hint2_inner : ∀ β : BoundedDegreeIndex (Fin n) l,
        Integrable (fun x ↦ ∑ α : BoundedDegreeIndex (Fin n) k,
          w β * c α * (monomialVec k (f x) α * monomialVec l x β))
          (ν : Measure (Fin n → ℝ)) :=
      fun β ↦ integrable_finsetSum' fun α _ ↦ hint2_term β α
    have hint2_int :
        Integrable (fun x ↦ dotProduct w (monomialVec l x) * dotProduct c (monomialVec k (f x)))
          (ν : Measure (Fin n → ℝ)) := by
      have hrew :
          (fun x ↦ dotProduct w (monomialVec l x) * dotProduct c (monomialVec k (f x))) =
          fun x ↦ ∑ β : BoundedDegreeIndex (Fin n) l, ∑ α : BoundedDegreeIndex (Fin n) k,
            w β * c α * (monomialVec k (f x) α * monomialVec l x β) := by
        ext x; simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hrew]
      exact integrable_finsetSum' fun β _ ↦ hint2_inner β
    have hint2 :
        ∫ x, dotProduct w (monomialVec l x) * dotProduct c (monomialVec k (f x))
          ∂(ν : Measure (Fin n → ℝ)) =
        dotProduct w (Hkℓᵀ.mulVec c) := by
      have hrew :
          (fun x ↦ dotProduct w (monomialVec l x) * dotProduct c (monomialVec k (f x))) =
          fun x ↦ ∑ β : BoundedDegreeIndex (Fin n) l, ∑ α : BoundedDegreeIndex (Fin n) k,
            w β * c α * (monomialVec k (f x) α * monomialVec l x β) := by
        ext x; simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hrew, integral_finsetSum Finset.univ fun β _ ↦ hint2_inner β]
      simp_rw [integral_finsetSum Finset.univ fun α _ ↦ hint2_term _ α]
      have hterm_eq : ∀ (β : BoundedDegreeIndex (Fin n) l) (α : BoundedDegreeIndex (Fin n) k),
          ∫ x, w β * c α * (monomialVec k (f x) α * monomialVec l x β)
            ∂(ν : Measure (Fin n → ℝ)) =
          w β * (Hkℓ α β * c α) := by
        intro β α
        rw [integral_const_mul]
        dsimp only [Hkℓ]
        rw [mapCrossMomentMatrix_apply]; ring
      simp_rw [hterm_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    have hint3 :
        ∫ x, dotProduct w (monomialVec l x) * dotProduct c (monomialVec k x)
          ∂(ν : Measure (Fin n → ℝ)) =
        dotProduct w (Mν.mulVec ((monomialProjectionMatrix k l)ᵀ.mulVec c)) := by
      rw [hint3_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, monomialProjectionMatrix_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hrow :
          (∑ α : BoundedDegreeIndex (Fin n) k,
            w β * c α * measureRieszFunctional (ν : Measure (Fin n → ℝ)) (monomial (α.1 + β.1) 1)) =
          ∑ α : BoundedDegreeIndex (Fin n) k, ∑ γ : BoundedDegreeIndex (Fin n) l,
            w β * (Mν β γ * ((if α.1 = γ.1 then (1 : ℝ) else 0) * c α)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        let αl : BoundedDegreeIndex (Fin n) l := ⟨α.1, α.2.trans hkl⟩
        have hθ : (∑ γ : BoundedDegreeIndex (Fin n) l,
            Mν β γ * (if α.1 = γ.1 then (1 : ℝ) else 0)) =
            measureRieszFunctional (ν : Measure (Fin n → ℝ)) (monomial (α.1 + β.1) 1) := by
          rw [Finset.sum_eq_single αl]
          · simp [αl, Mν, add_comm]
          · intro γ _ hγ
            have hne : α.1 ≠ γ.1 := fun h ↦ hγ (Subtype.ext h.symm)
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ αl))
        calc w β * c α * measureRieszFunctional (ν : Measure (Fin n → ℝ)) (monomial (α.1 + β.1) 1)
            = w β * ((∑ γ : BoundedDegreeIndex (Fin n) l,
                Mν β γ * (if α.1 = γ.1 then (1 : ℝ) else 0)) * c α) := by rw [hθ]; ring
          _ = ∑ γ : BoundedDegreeIndex (Fin n) l,
                w β * (Mν β γ * ((if α.1 = γ.1 then (1 : ℝ) else 0) * c α)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hrow, Finset.sum_comm]
    have hint23 :
        Integrable (fun x ↦
          dotProduct w (monomialVec l x) * dotProduct c (monomialVec k (f x)) -
            dotProduct w (monomialVec l x) * dotProduct c (monomialVec k x))
          (ν : Measure (Fin n → ℝ)) := hint2_int.sub hint3_int
    have hint_all := integral_sub hint1_int hint23
    have hrew_integrand :
        (fun x ↦ dotProduct w (monomialVec l x) *
          (dotProduct c (Llim.mulVec (monomialVec l x)) -
            (dotProduct c (monomialVec k (f x)) - dotProduct c (monomialVec k x)))) =
        fun x ↦ dotProduct w (monomialVec l x) * dotProduct c (Llim.mulVec (monomialVec l x)) -
          (dotProduct w (monomialVec l x) * dotProduct c (monomialVec k (f x)) -
            dotProduct w (monomialVec l x) * dotProduct c (monomialVec k x)) := by
      ext x; ring
    rw [hrew_integrand, hint_all,
      integral_sub hint2_int hint3_int, hint1, hint2, hint3, hlin_alg, dotProduct_sub, sub_self]
  · filter_upwards [ae_tendsto_edmdGramMatrixP hX ν hνX l,
      ae_tendsto_edmdCrossMatrixQP_of_continuousOn hX hf ν hνX k l,
      ae_eventually_rank_edmdDataMatrixP hX ν hνX hν l] with ω hP_lim hQP_lim hrank
    have hdet_ne : Mν.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Mν).mp hM_unit).ne_zero
    have hinv_cont : ContinuousAt Inv.inv Mν := by
      refine continuousAt_matrix_inv Mν ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet_ne
    have hprod_lim :
        Tendsto
          (fun m : ℕ ↦
            ((m : ℝ)⁻¹ •
              (edmdDataMatrixQ k m (fun i ↦ f (ω i)) *
                (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ)) *
            ((m : ℝ)⁻¹ •
              (edmdDataMatrixP l m (fun i ↦ ω i) *
                (edmdDataMatrixP l m (fun i ↦ ω i))ᵀ))⁻¹)
          atTop (𝓝 (Hkℓ * Mν⁻¹)) :=
      ((continuous_fst.matrix_mul continuous_snd).tendsto (Hkℓ, Mν⁻¹)).comp
        (hQP_lim.prodMk_nhds (hinv_cont.tendsto.comp hP_lim))
    have hK_lim :
        Tendsto
          (fun m : ℕ ↦ approxKoopmanMatrix k l m (fun i ↦ ω i) (fun i ↦ f (ω i)))
          atTop (𝓝 (Hkℓ * Mν⁻¹)) := by
      refine hprod_lim.congr' ?_
      filter_upwards [hrank, eventually_ge_atTop 1] with m hm hm1
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm1)
      set Pm := edmdDataMatrixP l m (fun i ↦ ω i)
      have hG_det : (Pm * Pmᵀ).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_rank_eq hm)).ne_zero
      have hinv_scale : ((m : ℝ)⁻¹ • (Pm * Pmᵀ))⁻¹ = (m : ℝ) • (Pm * Pmᵀ)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hm_ne, one_smul,
          Matrix.mul_nonsing_inv _ hG_det.isUnit]
      rw [approxKoopmanMatrix_def, pinv_eq_transpose_mul_inv_of_rank_eq hm, hinv_scale,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hm_ne, one_smul,
        Matrix.mul_assoc]
    have hL_lim :
        Tendsto
          (fun m : ℕ ↦ approxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ f (ω i)))
          atTop (𝓝 Llim) := by
      simpa only [approxLieMatrix_def, Llim] using hK_lim.sub tendsto_const_nhds
    refine ⟨hL_lim, fun c pt ↦ ?_⟩
    simp_rw [approxLieOp_apply]
    have hcont_eval : Continuous fun A : Matrix (BoundedDegreeIndex (Fin n) k)
        (BoundedDegreeIndex (Fin n) l) ℝ ↦ dotProduct c (A.mulVec (monomialVec l pt)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum' fun α _ ↦
        continuous_const.mul (continuous_finsetSum' fun β _ ↦
          ((continuous_apply_apply α β).mul continuous_const))
    exact (hcont_eval.tendsto Llim).comp hL_lim

/-- Polynomial specialization of Theorem 4.2 (`ae_tendsto_approxLieOp_and_l2_orthogonality`),
expressing the limit matrix in terms of `crossMomentMatrix F k l ν`. -/
theorem ae_tendsto_approxLieOp_and_l2_orthogonality_poly {n d : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) (F : PolyMapData n d) (ν : ProbabilityMeasure (Fin n → ℝ))
    (hνX : (ν : Measure (Fin n → ℝ)) Xᶜ = 0)
    (hν : HasNonAlgebraicSupport (ν : Measure (Fin n → ℝ))) {k l : ℕ} (hkl : k ≤ l) :
    let Mν := momentMatrix l (measureRieszFunctional (ν : Measure (Fin n → ℝ)))
    let Hkℓ := crossMomentMatrix F k l (ν : Measure (Fin n → ℝ))
    let Llim := Hkℓ * Mν⁻¹ - monomialProjectionMatrix k l
    (∀ (c : BoundedDegreeIndex (Fin n) k → ℝ) (w : BoundedDegreeIndex (Fin n) l → ℝ),
      ∫ x, dotProduct w (monomialVec l x) *
        (dotProduct c (Llim.mulVec (monomialVec l x)) -
          (dotProduct c (monomialVec k (F.evalMap x)) - dotProduct c (monomialVec k x)))
        ∂(ν : Measure (Fin n → ℝ)) = 0) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      Tendsto
        (fun m : ℕ ↦
          approxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)))
        atTop (𝓝 Llim) ∧
      ∀ (c : BoundedDegreeIndex (Fin n) k → ℝ) (pt : Fin n → ℝ),
        Tendsto
          (fun m : ℕ ↦
            approxLieOp k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)) c pt)
          atTop (𝓝 (dotProduct c (Llim.mulVec (monomialVec l pt)))) := by
  have hcm := mapCrossMomentMatrix_evalMap_eq_crossMomentMatrix hX F k l hνX
  simpa only [hcm] using
    ae_tendsto_approxLieOp_and_l2_orthogonality hX F.continuous_evalMap.continuousOn ν hνX hν hkl

/-- When `d * k ≤ l`, almost surely `approxLieMatrix k l m` is eventually equal to (and hence
converges entrywise to) `extendedInvarianceMatrix F k l`. -/
theorem ae_eventually_eq_approxLieMatrix_of_le {n d : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    (F : PolyMapData n d) (ν : ProbabilityMeasure (Fin n → ℝ))
    (hνX : (ν : Measure (Fin n → ℝ)) Xᶜ = 0)
    (hν : HasNonAlgebraicSupport (ν : Measure (Fin n → ℝ))) {k l : ℕ} (hkl : d * k ≤ l) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      (∀ᶠ m in atTop,
        approxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)) =
          extendedInvarianceMatrix F k l) ∧
      Tendsto
        (fun m : ℕ ↦ approxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)))
        atTop (𝓝 (extendedInvarianceMatrix F k l)) := by
  filter_upwards [ae_eventually_rank_edmdDataMatrixP hX ν hνX hν l] with ω hrank
  have hev : ∀ᶠ m in atTop,
      approxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)) =
        extendedInvarianceMatrix F k l :=
    hrank.mono fun m hm ↦
      approxLieMatrix_eq_extendedInvarianceMatrix_of_rank_eq F hkl (fun _ ↦ rfl) hm
  exact ⟨hev, tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)⟩

end StrongLawEDMD

end Papers.arxiv_2308_15318
