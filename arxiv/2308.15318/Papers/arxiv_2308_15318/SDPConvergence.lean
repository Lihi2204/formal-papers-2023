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

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Papers.arxiv_2308_15318.MomentSDP

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Sequences

/-!
# Convergence of Moment-SDP Relaxations for Invariant Measures

This module formalizes the convergence theory for finite-dimensional semidefinite programming
relaxations of the invariant-measure linear program (`MeasureLP`) from Bramburger and Fantuzzi
(`arXiv:2308.15318v2`, Theorem 2.1 `[Korda2021invariant, Theorem 2]` and Theorem 4.1):

1. **Uniform moment bounds from Archimedean certificates**: `exists_archimedean_degree_bound`
   extracts a threshold `D₀ : ℕ` from `S.archimedean_mem` such that every normalized vector `y`
   with positive semidefinite localizing moment matrices `M(σⱼ y) ⪰ 0` satisfies
   `0 ≤ y_{2α} ≤ R^{2|α|}` and `|y_α| ≤ R^{|α|}` whenever `2|α| + D₀ ≤ m`.
2. **Closedness, compactness, and optimal solution attainment**: `isClosed_measureSDPFeasible`,
   `isClosed_measureSDPExtendedFeasible`, `isCompact_measureSDPFeasible`,
   `isCompact_measureSDPExtendedFeasible`, and attainment of continuous objectives on nonempty
   compact feasible sets (`exists_isMeasureSDPOptimal_of_isCompact`,
   `exists_isMeasureSDPExtendedOptimal_of_isCompact`).
3. **Moment-limit Riesz–Markov representation**: `measure_of_moment_limits` and
   `measure_of_moment_limits_of_tendsto` combine Putinar's Positivstellensatz, Stone–Weierstrass
   polynomial approximation, and the Riesz–Markov–Kakutani representation theorem to realize any
   pointwise limit of localizing-PSD moment sequences as the moments of a Borel probability
   measure supported on `S.domain`.
4. **Subsequence and unique-optimizer convergence of `MeasureSDPExtended` and `MeasureSDP`**:
   `tendsto_subseq_measureSDPExtended_optimal` (Theorem 4.1),
   `tendsto_subseq_measureSDP_optimal` (Theorem 2.1), and
   `tendsto_measureSDPExtended_optimal_of_unique` / `tendsto_measureSDP_optimal_of_unique`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open CompactlySupportedContinuousMap Filter MeasureTheory MvPolynomial
open Optimization.SumOfSquares Set Topology
open scoped BoundedContinuousFunction CompactlySupported Matrix

namespace Papers.arxiv_2308_15318

/-! ### Zero-extension of truncated moment vectors -/

section ExtendMoments

/-- Zero-extension of a degree-`≤ m` moment vector `z` to all multi-indices `α : Fin n →₀ ℕ`. -/
@[nolint defsWithUnderscore]
def extendMomentsZero {n m : ℕ} (z : BoundedDegreeIndex (Fin n) m → ℝ) (α : Fin n →₀ ℕ) : ℝ :=
  if h : α.degree ≤ m then z ⟨α, h⟩ else 0

/-- Explicit definitional formula for `extendMomentsZero`. -/
theorem extendMomentsZero_def {n m : ℕ} (z : BoundedDegreeIndex (Fin n) m → ℝ) :
    extendMomentsZero z = fun α : Fin n →₀ ℕ ↦ if h : α.degree ≤ m then z ⟨α, h⟩ else 0 := by
  unfold extendMomentsZero
  rfl

/-- Evaluation of `extendMomentsZero z` at a multi-index of degree at most `m`. -/
@[simp, grind =] lemma extendMomentsZero_apply_of_le {n m : ℕ}
    (z : BoundedDegreeIndex (Fin n) m → ℝ) {α : Fin n →₀ ℕ} (hα : α.degree ≤ m) :
    extendMomentsZero z α = z ⟨α, hα⟩ := by
  simp only [extendMomentsZero_def, hα, ↓reduceDIte]

/-- Evaluation of `extendMomentsZero z` at a multi-index of degree greater than `m`. -/
@[simp, grind =] lemma extendMomentsZero_apply_of_gt {n m : ℕ}
    (z : BoundedDegreeIndex (Fin n) m → ℝ) {α : Fin n →₀ ℕ} (hα : m < α.degree) :
    extendMomentsZero z α = 0 := by
  simp only [extendMomentsZero_def, not_le.mpr hα, ↓reduceDIte]

/-- `truncatedRieszFunctional z` agrees with `rieszFunctional (extendMomentsZero z)`. -/
theorem truncatedRieszFunctional_eq_rieszFunctional_extendMomentsZero {n m : ℕ}
    (z : BoundedDegreeIndex (Fin n) m → ℝ) :
    truncatedRieszFunctional z = rieszFunctional (extendMomentsZero z) := by
  rw [truncatedRieszFunctional_def, extendMomentsZero_def]

end ExtendMoments

/-! ### Uniform moment bounds from Archimedean certificates -/

section ArchimedeanMomentBounds

/-- Doubling a multi-index of degree `≤ m / 2` yields a multi-index of degree `≤ m`. -/
lemma degree_two_nsmul_le {n m : ℕ} {α : Fin n →₀ ℕ} (h : 2 * α.degree ≤ m) :
    (2 • α).degree ≤ m := by
  simp only [map_nsmul, smul_eq_mul]
  exact h

private lemma degree_two_nsmul_add_single_le {n m : ℕ} {α' : Fin n →₀ ℕ} (j : Fin n)
    (h : 2 * α'.degree + 2 ≤ m) :
    (2 • (α' + Finsupp.single j 1)).degree ≤ m := by
  simp only [map_nsmul, map_add, Finsupp.degree_single, smul_eq_mul]
  omega

private def HasDegreeBoundCert {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (D : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ (q : MvPolynomial (Fin n) ℝ) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ),
    (∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      (S.sigmaExt j).totalDegree + 2 * s.totalDegree ≤ D + 2 * q.totalDegree →
      0 ≤ L (S.sigmaExt j * s ^ 2)) →
    0 ≤ L (p * q ^ 2)

private lemma exists_hasDegreeBoundCert_of_mem_quadraticModuleClosure {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure (Set.range S.sigma)) :
    ∃ D : ℕ, HasDegreeBoundCert S D p := by
  rw [AddSubmonoid.quadraticModuleClosure_def] at hp
  induction hp using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, g, ⟨j, rfl⟩, rfl⟩
    · refine ⟨2 * a.totalDegree, fun q L hL ↦ ?_⟩
      have hdeg : (S.sigmaExt 0).totalDegree + 2 * (a * q).totalDegree ≤
          2 * a.totalDegree + 2 * q.totalDegree := by
        simp only [S.sigmaExt_zero, totalDegree_one, zero_add]
        have hmul := totalDegree_mul a q
        omega
      have heq : a ^ 2 * q ^ 2 = S.sigmaExt 0 * (a * q) ^ 2 := by
        simp only [S.sigmaExt_zero, one_mul]
        ring
      rw [heq]
      exact hL 0 (a * q) hdeg
    · refine ⟨(S.sigma j).totalDegree + 2 * a.totalDegree, fun q L hL ↦ ?_⟩
      have hdeg : (S.sigmaExt j.succ).totalDegree + 2 * (a * q).totalDegree ≤
          (S.sigma j).totalDegree + 2 * a.totalDegree + 2 * q.totalDegree := by
        rw [S.sigmaExt_succ]
        have hmul := totalDegree_mul a q
        omega
      have heq : a ^ 2 * S.sigma j * q ^ 2 = S.sigmaExt j.succ * (a * q) ^ 2 := by
        rw [S.sigmaExt_succ]
        ring
      rw [heq]
      exact hL j.succ (a * q) hdeg
  | zero =>
    exact ⟨0, fun q L _ ↦ by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨D₁, hD₁⟩ := ihx
    obtain ⟨D₂, hD₂⟩ := ihy
    refine ⟨max D₁ D₂, fun q L hL ↦ ?_⟩
    rw [add_mul, map_add]
    exact add_nonneg
      (hD₁ q L fun j s hs ↦ hL j s (hs.trans (by omega)))
      (hD₂ q L fun j s hs ↦ hL j s (hs.trans (by omega)))

private lemma truncatedRieszFunctional_sigmaExt_mul_sq_nonneg {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {m : ℕ}
    {y : BoundedDegreeIndex (Fin n) m → ℝ}
    (hy_psd : ∀ j : Fin (J + 1), (localizingMomentMatrix S m y j).PosSemidef)
    (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ)
    (hs : (S.sigmaExt j).totalDegree + 2 * s.totalDegree ≤ m) :
    0 ≤ truncatedRieszFunctional y (S.sigmaExt j * s ^ 2) := by
  have hs_half : s.totalDegree ≤ (m - (S.sigmaExt j).totalDegree) / 2 := by omega
  have hpos := (posSemidef_momentMatrix_iff.mp
    (localizingMomentMatrix_def S m y j ▸ hy_psd j)) (s ^ 2) (isBoundedDegreeSOS_sq hs_half)
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using hpos

private lemma diag_nonneg_of_posSemidef_localizing_zero {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {m : ℕ}
    {y : BoundedDegreeIndex (Fin n) m → ℝ}
    (h0 : (localizingMomentMatrix S m y 0).PosSemidef)
    {β : Fin n →₀ ℕ} (hβ : 2 * β.degree ≤ m) :
    0 ≤ y ⟨2 • β, degree_two_nsmul_le hβ⟩ := by
  have hβ_half : β.degree ≤ (m - (S.sigmaExt 0).totalDegree) / 2 := by
    simp only [S.sigmaExt_zero, totalDegree_one, Nat.sub_zero]
    omega
  let idx : BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt 0).totalDegree) / 2) := ⟨β, hβ_half⟩
  have hdiag : 0 ≤ localizingMomentMatrix S m y 0 idx idx := h0.diag_nonneg
  rw [localizingMomentMatrix_apply] at hdiag
  change 0 ≤ truncatedRieszFunctional y (S.sigmaExt 0 * monomial (β + β) 1) at hdiag
  rw [S.sigmaExt_zero, one_mul, ← two_nsmul,
    truncatedRieszFunctional_monomial_of_le _ (degree_two_nsmul_le hβ), one_mul] at hdiag
  exact hdiag

private lemma sq_le_double_of_posSemidef_localizing_zero {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {m : ℕ}
    {y : BoundedDegreeIndex (Fin n) m → ℝ}
    (hy0 : y ⟨0, Nat.zero_le _⟩ = 1)
    (h0 : (localizingMomentMatrix S m y 0).PosSemidef)
    {α : Fin n →₀ ℕ} (h2α : 2 * α.degree ≤ m) :
    (y ⟨α, by omega⟩) ^ 2 ≤ y ⟨2 • α, degree_two_nsmul_le h2α⟩ := by
  by_cases hα0 : α = 0
  · subst hα0
    have hy00 : y ⟨2 • (0 : Fin n →₀ ℕ), degree_two_nsmul_le h2α⟩ = 1 := by
      simpa only [nsmul_zero] using hy0
    rw [hy0, hy00, one_pow]
  · have hα_half : α.degree ≤ (m - (S.sigmaExt 0).totalDegree) / 2 := by
      simp only [S.sigmaExt_zero, totalDegree_one, Nat.sub_zero]
      omega
    let i₀ : BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt 0).totalDegree) / 2) :=
      ⟨0, Nat.zero_le _⟩
    let i₁ : BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt 0).totalDegree) / 2) := ⟨α, hα_half⟩
    have hne : i₀ ≠ i₁ := fun h ↦ hα0 (congrArg Subtype.val h).symm
    have hM00 : localizingMomentMatrix S m y 0 i₀ i₀ = 1 := by
      rw [localizingMomentMatrix_apply]
      change truncatedRieszFunctional y (S.sigmaExt 0 * monomial (0 + 0) 1) = 1
      rw [S.sigmaExt_zero, one_mul, add_zero,
        truncatedRieszFunctional_monomial_of_le _ (Nat.zero_le _), one_mul, hy0]
    have hM01 : localizingMomentMatrix S m y 0 i₀ i₁ = y ⟨α, by omega⟩ := by
      rw [localizingMomentMatrix_apply]
      change truncatedRieszFunctional y (S.sigmaExt 0 * monomial (0 + α) 1) = y ⟨α, by omega⟩
      rw [S.sigmaExt_zero, one_mul, zero_add,
        truncatedRieszFunctional_monomial_of_le _ (by omega), one_mul]
    have hM10 : localizingMomentMatrix S m y 0 i₁ i₀ = y ⟨α, by omega⟩ := by
      rw [localizingMomentMatrix_apply]
      change truncatedRieszFunctional y (S.sigmaExt 0 * monomial (α + 0) 1) = y ⟨α, by omega⟩
      rw [S.sigmaExt_zero, one_mul, add_zero,
        truncatedRieszFunctional_monomial_of_le _ (by omega), one_mul]
    have hM11 : localizingMomentMatrix S m y 0 i₁ i₁ = y ⟨2 • α, degree_two_nsmul_le h2α⟩ := by
      rw [localizingMomentMatrix_apply]
      change truncatedRieszFunctional y (S.sigmaExt 0 * monomial (α + α) 1) =
        y ⟨2 • α, degree_two_nsmul_le h2α⟩
      rw [S.sigmaExt_zero, one_mul, ← two_nsmul,
        truncatedRieszFunctional_monomial_of_le _ (degree_two_nsmul_le h2α), one_mul]
    let t : ℝ := -y ⟨α, by omega⟩
    let w : BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt 0).totalDegree) / 2) → ℝ :=
      fun idx ↦ if idx = i₀ then t else if idx = i₁ then 1 else 0
    have hquad := h0.dotProduct_mulVec_nonneg w
    simp only [dotProduct, Matrix.mulVec, star_trivial] at hquad
    have hsum_w : ∀ f : BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt 0).totalDegree) / 2) → ℝ,
        ∑ idx, w idx * f idx = t * f i₀ + f i₁ := by
      intro f
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset _))]
      · rw [Finset.sum_pair hne]
        simp [w, hne.symm]
      · intro idx _ hidx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hidx
        simp [w, hidx.1, hidx.2]
    simp_rw [hsum_w] at hquad
    simp_rw [mul_comm _ (w _), hsum_w] at hquad
    simp only [hM00, hM01, hM10, hM11, t] at hquad
    nlinarith

/-- **Uniform Moment Bounds from Archimedean Certificate**: there exists a degree threshold
`D₀ : ℕ` (depending only on `S`) such that for every relaxation order `m ≥ D₀` and every normalized
vector `y` with positive semidefinite localizing moment matrices `M(σⱼ y) ⪰ 0`, all moments of
degree `2|α| + D₀ ≤ m` satisfy `0 ≤ y_{2α} ≤ R^{2|α|}` and `|y_α| ≤ R^{|α|}`. -/
theorem exists_archimedean_degree_bound {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) :
    ∃ D₀ : ℕ, ∀ (m : ℕ) (y : BoundedDegreeIndex (Fin n) m → ℝ),
      y ⟨0, Nat.zero_le _⟩ = 1 →
      (∀ j : Fin (J + 1), (localizingMomentMatrix S m y j).PosSemidef) →
      ∀ (α : Fin n →₀ ℕ) (hα : 2 * α.degree + D₀ ≤ m),
        0 ≤ y ⟨2 • α, degree_two_nsmul_le (by omega)⟩ ∧
          y ⟨2 • α, degree_two_nsmul_le (by omega)⟩ ≤ (S.R : ℝ) ^ (2 * α.degree) ∧
          |y ⟨α, by omega⟩| ≤ (S.R : ℝ) ^ α.degree := by
  obtain ⟨D_arch, hD_arch⟩ :=
    exists_hasDegreeBoundCert_of_mem_quadraticModuleClosure S S.archimedean_mem
  refine ⟨max D_arch 2, fun m y hy0 hy_psd ↦ ?_⟩
  let D₀ := max D_arch 2
  have hmain : ∀ (k : ℕ) (α : Fin n →₀ ℕ), α.degree = k → ∀ (hα : 2 * α.degree + D₀ ≤ m),
      0 ≤ y ⟨2 • α, degree_two_nsmul_le (by omega)⟩ ∧
        y ⟨2 • α, degree_two_nsmul_le (by omega)⟩ ≤ (S.R : ℝ) ^ (2 * α.degree) := by
    intro k
    induction k with
    | zero =>
      intro α hk hα
      have hα0 : α = 0 := by
        ext j
        by_contra hj
        have hmem : j ∈ α.support := Finsupp.mem_support_iff.mpr hj
        have hpos : 0 < α j := Nat.pos_of_ne_zero hj
        have hle : α j ≤ α.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      subst hα0
      have hy00 : y ⟨2 • (0 : Fin n →₀ ℕ), by simp⟩ = 1 := by
        simpa only [nsmul_zero] using hy0
      rw [hy00, map_zero, mul_zero, pow_zero]
      exact ⟨zero_le_one, le_rfl⟩
    | succ k ih =>
      intro α hk hα
      have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hk
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα_ne
      have hi_pos : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      let α' : Fin n →₀ ℕ := α - Finsupp.single i 1
      have hα_eq : α = α' + Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [α', Nat.sub_add_cancel hi_pos]
        · simp [α', hj]
      have hα'_deg : α'.degree = k := by
        have hsum := congrArg Finsupp.degree hα_eq
        rw [map_add, Finsupp.degree_single] at hsum
        omega
      have hD0_ge : 2 ≤ D₀ := le_max_right _ _
      have hα' : 2 * α'.degree + D₀ ≤ m := by omega
      have hα'_step : 2 * α'.degree + 2 ≤ m := by omega
      obtain ⟨hnonneg', hle'⟩ := ih α' hα'_deg hα'
      have hnonneg : 0 ≤ y ⟨2 • α, degree_two_nsmul_le (by omega)⟩ :=
        diag_nonneg_of_posSemidef_localizing_zero S (hy_psd 0) (by omega)
      refine ⟨hnonneg, ?_⟩
      let q : MvPolynomial (Fin n) ℝ := monomial α' 1
      have hq_deg : q.totalDegree ≤ α'.degree := totalDegree_monomial_le α' 1
      have harch_nonneg : 0 ≤ truncatedRieszFunctional y
          (((S.R : MvPolynomial (Fin n) ℝ) ^ 2 - ∑ j : Fin n, X j ^ 2) * q ^ 2) := by
        refine hD_arch q (truncatedRieszFunctional y) fun j s hs ↦ ?_
        refine truncatedRieszFunctional_sigmaExt_mul_sq_nonneg S hy_psd j s ?_
        have : D_arch ≤ D₀ := le_max_left _ _
        omega
      have hq_sq : q ^ 2 = monomial (2 • α') (1 : ℝ) := by
        dsimp [q]
        rw [sq, monomial_mul_monomial, mul_one, two_nsmul]
      have hR_term : truncatedRieszFunctional y
          ((S.R : MvPolynomial (Fin n) ℝ) ^ 2 * q ^ 2) =
          (S.R : ℝ) ^ 2 * y ⟨2 • α', degree_two_nsmul_le (by omega)⟩ := by
        rw [hq_sq, ← map_natCast C S.R, ← map_pow, C_mul_monomial, mul_one,
          truncatedRieszFunctional_monomial_of_le _ (degree_two_nsmul_le (by omega))]
      have hsum_term : truncatedRieszFunctional y
          ((∑ j : Fin n, X j ^ 2) * q ^ 2) =
          ∑ j : Fin n, y ⟨2 • (α' + Finsupp.single j 1),
            degree_two_nsmul_add_single_le j hα'_step⟩ := by
        rw [hq_sq, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hXj : (X j : MvPolynomial (Fin n) ℝ) ^ 2 * monomial (2 • α') 1 =
            monomial (2 • (α' + Finsupp.single j 1)) (1 : ℝ) := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, two_nsmul, two_nsmul]
          congr 2
          ext r
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        rw [hXj, truncatedRieszFunctional_monomial_of_le _
          (degree_two_nsmul_add_single_le j hα'_step), one_mul]
      rw [sub_mul, map_sub, hR_term, hsum_term] at harch_nonneg
      have hsingle_le : y ⟨2 • α, degree_two_nsmul_le (by omega)⟩ ≤
          ∑ j : Fin n, y ⟨2 • (α' + Finsupp.single j 1),
            degree_two_nsmul_add_single_le j hα'_step⟩ := by
        have hterm_eq : y ⟨2 • α, degree_two_nsmul_le (by omega)⟩ =
            y ⟨2 • (α' + Finsupp.single i 1),
              degree_two_nsmul_add_single_le i hα'_step⟩ := by
          congr 1
          exact Subtype.ext (congrArg (2 • ·) hα_eq)
        rw [hterm_eq]
        refine Finset.single_le_sum
          (f := fun j : Fin n ↦ y ⟨2 • (α' + Finsupp.single j 1),
            degree_two_nsmul_add_single_le j hα'_step⟩)
          (fun j _ ↦ ?_) (Finset.mem_univ i)
        exact diag_nonneg_of_posSemidef_localizing_zero S (hy_psd 0)
          (by simp only [map_add, Finsupp.degree_single]; omega)
      have hR2_nonneg : (0 : ℝ) ≤ (S.R : ℝ) ^ 2 := sq_nonneg _
      calc y ⟨2 • α, degree_two_nsmul_le (by omega)⟩
          ≤ ∑ j : Fin n, y ⟨2 • (α' + Finsupp.single j 1),
              degree_two_nsmul_add_single_le j hα'_step⟩ := hsingle_le
        _ ≤ (S.R : ℝ) ^ 2 * y ⟨2 • α', degree_two_nsmul_le (by omega)⟩ := by linarith
        _ ≤ (S.R : ℝ) ^ 2 * (S.R : ℝ) ^ (2 * α'.degree) :=
            mul_le_mul_of_nonneg_left hle' hR2_nonneg
        _ = (S.R : ℝ) ^ (2 * α.degree) := by
            rw [← pow_add]
            congr 1
            omega
  intro α hα
  obtain ⟨hnonneg, hle⟩ := hmain α.degree α rfl hα
  refine ⟨hnonneg, hle, ?_⟩
  have hsq := sq_le_double_of_posSemidef_localizing_zero S (α := α) hy0 (hy_psd 0) (by omega)
  have hpow : (S.R : ℝ) ^ (2 * α.degree) = ((S.R : ℝ) ^ α.degree) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have habs_le : |y ⟨α, by omega⟩| ≤ |(S.R : ℝ) ^ α.degree| :=
    sq_le_sq.mp (hsq.trans (hle.trans_eq hpow))
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.R : ℝ) ^ α.degree)] at habs_le

end ArchimedeanMomentBounds

/-! ### Closedness, compactness, and attainment for `MeasureSDP` and `MeasureSDPExtended` -/

section SDPCompactnessAndAttainment

private lemma continuous_truncatedRieszFunctional_eval {n m : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun y : BoundedDegreeIndex (Fin n) m → ℝ ↦ truncatedRieszFunctional y p := by
  have heq : (fun y : BoundedDegreeIndex (Fin n) m → ℝ ↦ truncatedRieszFunctional y p) =
      fun y ↦ ∑ s ∈ p.support, p.coeff s *
        if h : s.degree ≤ m then y ⟨s, h⟩ else 0 := by
    ext y
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [truncatedRieszFunctional_def, rieszFunctional_monomial]
  rw [heq]
  refine continuous_multiset_sum p.support.val fun s _ ↦ continuous_const.mul ?_
  by_cases hs : s.degree ≤ m
  · have hleft : (fun y : BoundedDegreeIndex (Fin n) m → ℝ ↦
        if h : s.degree ≤ m then y ⟨s, h⟩ else 0) = fun y ↦ y ⟨s, hs⟩ :=
      funext fun _ ↦ by simp only [hs, ↓reduceDIte]
    rw [hleft]
    exact continuous_apply (⟨s, hs⟩ : BoundedDegreeIndex (Fin n) m)
  · have hright : (fun y : BoundedDegreeIndex (Fin n) m → ℝ ↦
        if h : s.degree ≤ m then y ⟨s, h⟩ else 0) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp only [hs, ↓reduceDIte]
    rw [hright]
    exact continuous_const

private lemma isClosed_posSemidef_localizingMomentMatrix {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (m : ℕ) (j : Fin (J + 1)) :
    IsClosed {y : BoundedDegreeIndex (Fin n) m → ℝ |
      (localizingMomentMatrix S m y j).PosSemidef} := by
  let h := (m - (S.sigmaExt j).totalDegree) / 2
  have hset : {y : BoundedDegreeIndex (Fin n) m → ℝ |
      (localizingMomentMatrix S m y j).PosSemidef} =
      ⋂ c : BoundedDegreeIndex (Fin n) h → ℝ,
        {y | 0 ≤ dotProduct c ((localizingMomentMatrix S m y j).mulVec c)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun hpsd c ↦ ?_, fun hquad ↦ ?_⟩
    · simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg c
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
      · rw [localizingMomentMatrix_def]
        exact momentMatrix_isHermitian _ _
      · simpa only [star_trivial] using hquad c
  rw [hset]
  refine isClosed_iInter fun c ↦ isClosed_le continuous_const ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine continuous_multiset_sum Finset.univ.val fun α _ ↦
    continuous_multiset_sum Finset.univ.val fun β _ ↦ ?_
  simp only [localizingMomentMatrix_apply]
  exact continuous_const.mul ((continuous_truncatedRieszFunctional_eval _).mul continuous_const)

/-- The feasible set of `MeasureSDPExtended` is closed in `BoundedDegreeIndex (Fin n) l → ℝ`. -/
theorem isClosed_measureSDPExtendedFeasible {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k l : ℕ) :
    IsClosed {y : BoundedDegreeIndex (Fin n) l → ℝ | MeasureSDPExtendedFeasible S F k l y} := by
  have heq : {y : BoundedDegreeIndex (Fin n) l → ℝ | MeasureSDPExtendedFeasible S F k l y} =
      (⋂ α : BoundedDegreeIndex (Fin n) k,
        {y | ((extendedInvarianceMatrix F k l).mulVec y) α = 0}) ∩
      {y | y ⟨0, Nat.zero_le _⟩ = 1} ∩
      (⋂ j : Fin (J + 1), {y | (localizingMomentMatrix S l y j).PosSemidef}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      measureSDPExtendedFeasible_iff, funext_iff, Pi.zero_apply, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun α ↦ isClosed_eq ?_ continuous_const).inter
    (isClosed_eq (continuous_apply _) continuous_const)).inter
    (isClosed_iInter fun j ↦ isClosed_posSemidef_localizingMomentMatrix S l j)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_multiset_sum Finset.univ.val fun β _ ↦
    continuous_const.mul (continuous_apply β)

/-- The feasible set of `MeasureSDP` is closed in `BoundedDegreeIndex (Fin n) (d * k) → ℝ`. -/
theorem isClosed_measureSDPFeasible {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k : ℕ) :
    IsClosed {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ | MeasureSDPFeasible S F k y} := by
  have heq : {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ | MeasureSDPFeasible S F k y} =
      {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ |
        MeasureSDPExtendedFeasible S F k (d * k) y} := by
    ext y
    simp only [Set.mem_ofPred_eq, measureSDPFeasible_iff, measureSDPExtendedFeasible_iff,
      extendedInvarianceMatrix_mulVec_eq F (le_refl (d * k))]
  rw [heq]
  exact isClosed_measureSDPExtendedFeasible S F k (d * k)

/-- If every moment coordinate `β` is bounded on the feasible set of `MeasureSDPExtended`, then
the feasible set is compact in `BoundedDegreeIndex (Fin n) l → ℝ`. -/
theorem isCompact_measureSDPExtendedFeasible {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k l : ℕ)
    (hbdd : ∀ β : BoundedDegreeIndex (Fin n) l,
      ∃ B : ℝ, ∀ y, MeasureSDPExtendedFeasible S F k l y → |y β| ≤ B) :
    IsCompact {y : BoundedDegreeIndex (Fin n) l → ℝ | MeasureSDPExtendedFeasible S F k l y} := by
  choose B hB using hbdd
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun β ↦ isCompact_Icc (a := -B β) (b := B β))
    (isClosed_measureSDPExtendedFeasible S F k l) fun y hy β _ ↦ ?_
  exact abs_le.mp (hB β y hy)

/-- If every moment coordinate `β` is bounded on the feasible set of `MeasureSDP`, then the
feasible set is compact in `BoundedDegreeIndex (Fin n) (d * k) → ℝ`. -/
theorem isCompact_measureSDPFeasible {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k : ℕ)
    (hbdd : ∀ β : BoundedDegreeIndex (Fin n) (d * k),
      ∃ B : ℝ, ∀ y, MeasureSDPFeasible S F k y → |y β| ≤ B) :
    IsCompact {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ | MeasureSDPFeasible S F k y} := by
  choose B hB using hbdd
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun β ↦ isCompact_Icc (a := -B β) (b := B β))
    (isClosed_measureSDPFeasible S F k) fun y hy β _ ↦ ?_
  exact abs_le.mp (hB β y hy)

/-- Any continuous objective `cost` attains its minimum on a nonempty compact `MeasureSDPExtended`
feasible set. -/
theorem exists_isMeasureSDPExtendedOptimal_of_isCompact {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k l : ℕ)
    (hcomp : IsCompact {y : BoundedDegreeIndex (Fin n) l → ℝ |
      MeasureSDPExtendedFeasible S F k l y})
    (hne : ∃ y, MeasureSDPExtendedFeasible S F k l y)
    {cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ} (hcost : Continuous cost) :
    ∃ y, IsMeasureSDPExtendedOptimal S F k l cost y := by
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn hne hcost.continuousOn
  exact ⟨y, isMeasureSDPExtendedOptimal_iff.mpr ⟨hy, fun z hz ↦ hmin hz⟩⟩

/-- Any continuous objective `cost` attains its minimum on a nonempty compact `MeasureSDP`
feasible set. -/
theorem exists_isMeasureSDPOptimal_of_isCompact {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k : ℕ)
    (hcomp : IsCompact {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ | MeasureSDPFeasible S F k y})
    (hne : ∃ y, MeasureSDPFeasible S F k y)
    {cost : (BoundedDegreeIndex (Fin n) (d * k) → ℝ) → ℝ} (hcost : Continuous cost) :
    ∃ y, IsMeasureSDPOptimal S F k cost y := by
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn hne hcost.continuousOn
  exact ⟨y, isMeasureSDPOptimal_iff.mpr ⟨hy, fun z hz ↦ hmin hz⟩⟩

end SDPCompactnessAndAttainment

/-! ### Riesz–Markov representation of moment-sequence limits -/

section RieszMarkovRepresentation

private lemma rieszFunctional_nonneg_of_mem_quadraticModuleClosure {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {y : (Fin n →₀ ℕ) → ℝ}
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional y (S.sigmaExt j * s ^ 2))
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure (Set.range S.sigma)) :
    0 ≤ rieszFunctional y p := by
  rw [AddSubmonoid.quadraticModuleClosure_def] at hp
  induction hp using AddSubmonoid.closure_induction with
  | mem q hq =>
    rcases hq with ⟨a, rfl⟩ | ⟨a, g, ⟨j, rfl⟩, rfl⟩
    · simpa only [S.sigmaExt_zero, one_mul] using hy_psd 0 a
    · have heq : a ^ 2 * S.sigma j = S.sigmaExt j.succ * a ^ 2 := by
        rw [S.sigmaExt_succ, mul_comm]
      rw [heq]
      exact hy_psd j.succ a
  | zero => simp
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    rw [map_add]
    exact add_nonneg ih₁ ih₂

private lemma rieszFunctional_nonneg_of_forall_eval_nonneg {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {y : (Fin n →₀ ℕ) → ℝ}
    (hy0 : y 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional y (S.sigmaExt j * s ^ 2))
    {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ x ∈ S.domain, 0 ≤ eval x p) :
    0 ≤ rieszFunctional y p := by
  let M := AddSubmonoid.quadraticModuleClosure (Set.range S.sigma)
  have harch : M.IsArchimedeanQuadraticModule :=
    AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
      ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _,
        ⟨S.R ^ 2, by simpa only [Nat.cast_pow] using S.archimedean_mem⟩⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hpos : ∀ x ∈ basicClosedSet (M : Set (MvPolynomial (Fin n) ℝ)), 0 < eval x (p + C ε) := by
    intro x hx
    rw [basicClosedSet_quadraticModuleClosure, ← S.domain_def] at hx
    simp only [map_add, eval_C]
    linarith [hp x hx]
  have hmem : p + C ε ∈ M :=
    MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch hpos
  have hge := rieszFunctional_nonneg_of_mem_quadraticModuleClosure S hy_psd hmem
  rw [map_add, ← monomial_zero', rieszFunctional_monomial, hy0, mul_one] at hge
  linarith

private lemma abs_rieszFunctional_le_of_forall_abs_eval_le {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {y : (Fin n →₀ ℕ) → ℝ}
    (hy0 : y 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional y (S.sigmaExt j * s ^ 2))
    (p : MvPolynomial (Fin n) ℝ) {B : ℝ}
    (hB : ∀ x ∈ S.domain, |eval x p| ≤ B) :
    |rieszFunctional y p| ≤ B := by
  have h1 : 0 ≤ rieszFunctional y (C B - p) :=
    rieszFunctional_nonneg_of_forall_eval_nonneg S hy0 hy_psd fun x hx ↦ by
      simp only [map_sub, eval_C]
      linarith [(abs_le.mp (hB x hx)).2]
  have h2 : 0 ≤ rieszFunctional y (p + C B) :=
    rieszFunctional_nonneg_of_forall_eval_nonneg S hy0 hy_psd fun x hx ↦ by
      simp only [map_add, eval_C]
      linarith [(abs_le.mp (hB x hx)).1]
  have hCB : rieszFunctional y (C B) = B := by
    rw [← monomial_zero', rieszFunctional_monomial, hy0, mul_one]
  rw [map_sub, hCB] at h1
  rw [map_add, hCB] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_mvPolynomial_approx_on_domain {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (g : C(S.domain, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : S.domain, |eval x.1 p - g x| < ε := by
  have : CompactSpace S.domain := isCompact_iff_compactSpace.mp S.isCompact_domain
  let φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(S.domain, ℝ) :=
    { toFun := fun p ↦ ⟨fun x : S.domain ↦ eval x.1 p,
        (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun p q ↦ by ext; simp
      commutes' := fun r ↦ by ext; simp }
  have hsep : φ.range.SeparatesPoints := by
    intro x y hxy
    have hne : (x : Fin n → ℝ) ≠ y := Subtype.coe_ne_coe.mpr hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨φ (X i), ⟨φ (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
    simpa [φ] using hi
  have hcl : φ.range.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints φ.range hsep
  have hg : g ∈ closure (φ.range : Set C(S.domain, ℝ)) := by
    change g ∈ φ.range.topologicalClosure
    rw [hcl]
    trivial
  obtain ⟨f, ⟨p, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp hg ε hε
  refine ⟨p, fun x ↦ ?_⟩
  have hdist : dist (g x) (φ p x) ≤ dist g (φ p) := ContinuousMap.dist_apply_le_dist x
  rw [Real.dist_eq, abs_sub_comm] at hdist
  exact lt_of_le_of_lt hdist (by simpa [dist_comm] using hf)

private noncomputable def rieszDomainApprox {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (g : C(S.domain, ℝ)) (m : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  (exists_mvPolynomial_approx_on_domain S g (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).choose

private lemma rieszDomainApprox_spec {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (g : C(S.domain, ℝ)) (m : ℕ) (x : S.domain) :
    |eval x.1 (rieszDomainApprox S g m) - g x| < 1 / ((m : ℝ) + 1) :=
  (exists_mvPolynomial_approx_on_domain S g
    (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).choose_spec x

private lemma rieszDomainApprox_cauchySeq {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {y : (Fin n →₀ ℕ) → ℝ}
    (hy0 : y 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional y (S.sigmaExt j * s ^ 2))
    (g : C(S.domain, ℝ)) :
    CauchySeq (fun m ↦ rieszFunctional y (rieszDomainApprox S g m)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  rw [Real.dist_eq, ← map_sub]
  have hbound : ∀ x ∈ S.domain, |eval x (rieszDomainApprox S g m - rieszDomainApprox S g k)| ≤
      1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
    intro x hx
    rw [map_sub]
    calc |eval x (rieszDomainApprox S g m) - eval x (rieszDomainApprox S g k)|
        ≤ |eval x (rieszDomainApprox S g m) - g ⟨x, hx⟩| +
            |g ⟨x, hx⟩ - eval x (rieszDomainApprox S g k)| := abs_sub_le _ _ _
      _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
          rw [abs_sub_comm (g ⟨x, hx⟩)]
          exact add_le_add (rieszDomainApprox_spec S g m ⟨x, hx⟩).le
            (rieszDomainApprox_spec S g k ⟨x, hx⟩).le
  have habs := abs_rieszFunctional_le_of_forall_abs_eval_le S hy0 hy_psd _ hbound
  have hm1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hm_le : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have h2 : 2 < ε * (N : ℝ) := by
      have h2' := (div_lt_iff₀ hε).mp hN
      linarith [mul_comm (N : ℝ) ε]
    nlinarith
  have hk1 : 1 / ((k : ℝ) + 1) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk_le : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h2 : 2 < ε * (N : ℝ) := by
      have h2' := (div_lt_iff₀ hε).mp hN
      linarith [mul_comm (N : ℝ) ε]
    nlinarith
  linarith

private noncomputable def rieszDomainExtFun {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (y : (Fin n →₀ ℕ) → ℝ)
    (g : C(S.domain, ℝ)) : ℝ :=
  limUnder atTop (fun m ↦ rieszFunctional y (rieszDomainApprox S g m))

private lemma abs_rieszFunctional_sub_rieszDomainExtFun_le {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {y : (Fin n →₀ ℕ) → ℝ}
    (hy0 : y 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional y (S.sigmaExt j * s ^ 2))
    (g : C(S.domain, ℝ)) (p : MvPolynomial (Fin n) ℝ) {δ : ℝ}
    (hp : ∀ x : S.domain, |eval x.1 p - g x| ≤ δ) :
    |rieszFunctional y p - rieszDomainExtFun S y g| ≤ δ := by
  have htend : Tendsto (fun m ↦ rieszFunctional y (rieszDomainApprox S g m)) atTop
      (𝓝 (rieszDomainExtFun S y g)) :=
    (rieszDomainApprox_cauchySeq S hy0 hy_psd g).tendsto_limUnder
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (η / 2) (half_pos hη)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / η)
  let k := max N M
  have hk_approx :
      |rieszFunctional y (rieszDomainApprox S g k) - rieszDomainExtFun S y g| < η / 2 := by
    simpa [Real.dist_eq] using hN k (le_max_left N M)
  have hdiff_bound : ∀ x ∈ S.domain, |eval x (p - rieszDomainApprox S g k)| ≤
      δ + 1 / ((k : ℝ) + 1) := by
    intro x hx
    rw [map_sub]
    calc |eval x p - eval x (rieszDomainApprox S g k)|
        ≤ |eval x p - g ⟨x, hx⟩| + |g ⟨x, hx⟩ - eval x (rieszDomainApprox S g k)| :=
          abs_sub_le _ _ _
      _ ≤ δ + 1 / ((k : ℝ) + 1) := by
          rw [abs_sub_comm (g ⟨x, hx⟩)]
          exact add_le_add (hp ⟨x, hx⟩) (rieszDomainApprox_spec S g k ⟨x, hx⟩).le
  have hp_diff := abs_rieszFunctional_le_of_forall_abs_eval_le S hy0 hy_psd _ hdiff_bound
  rw [map_sub] at hp_diff
  have hk_small : 1 / ((k : ℝ) + 1) < η / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hM_le : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right N M)
    have h2 : 2 < η * (M : ℝ) := by
      have h2' := (div_lt_iff₀ hη).mp hM
      linarith [mul_comm (M : ℝ) η]
    nlinarith
  calc |rieszFunctional y p - rieszDomainExtFun S y g|
      ≤ |rieszFunctional y p - rieszFunctional y (rieszDomainApprox S g k)| +
          |rieszFunctional y (rieszDomainApprox S g k) - rieszDomainExtFun S y g| :=
        abs_sub_le _ _ _
    _ ≤ (δ + 1 / ((k : ℝ) + 1)) + η / 2 := add_le_add hp_diff hk_approx.le
    _ ≤ δ + η := by linarith

private noncomputable def rieszDomainExtension {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {y : (Fin n →₀ ℕ) → ℝ}
    (hy0 : y 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional y (S.sigmaExt j * s ^ 2)) :
    C_c(S.domain, ℝ) →ₚ[ℝ] ℝ where
  toFun f := rieszDomainExtFun S y f.toContinuousMap
  map_add' f g := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨p₁, hp₁⟩ := exists_mvPolynomial_approx_on_domain S f.toContinuousMap
      (by positivity : (0 : ℝ) < ε / 4)
    obtain ⟨p₂, hp₂⟩ := exists_mvPolynomial_approx_on_domain S g.toContinuousMap
      (by positivity : (0 : ℝ) < ε / 4)
    have hp12 : ∀ x : S.domain, |eval x.1 (p₁ + p₂) - (f + g).toContinuousMap x| ≤ ε / 2 := by
      intro x
      simp only [map_add, CompactlySupportedContinuousMap.coe_toContinuousMap,
        CompactlySupportedContinuousMap.add_apply]
      calc |eval x.1 p₁ + eval x.1 p₂ - (f x + g x)|
          ≤ |eval x.1 p₁ - f x| + |eval x.1 p₂ - g x| := by
            simpa [sub_add_sub_comm] using abs_add_le (eval x.1 p₁ - f x) (eval x.1 p₂ - g x)
        _ ≤ ε / 4 + ε / 4 := add_le_add (hp₁ x).le (hp₂ x).le
        _ = ε / 2 := by ring
    have h1 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd f.toContinuousMap p₁
      fun x ↦ (hp₁ x).le
    have h2 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd g.toContinuousMap p₂
      fun x ↦ (hp₂ x).le
    have h3 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd (f + g).toContinuousMap
      (p₁ + p₂) hp12
    rw [map_add] at h3
    rw [Real.dist_eq]
    calc |rieszDomainExtFun S y (f + g).toContinuousMap -
            (rieszDomainExtFun S y f.toContinuousMap + rieszDomainExtFun S y g.toContinuousMap)|
        ≤ |rieszDomainExtFun S y (f + g).toContinuousMap -
              (rieszFunctional y p₁ + rieszFunctional y p₂)| +
            |(rieszFunctional y p₁ - rieszDomainExtFun S y f.toContinuousMap) +
              (rieszFunctional y p₂ - rieszDomainExtFun S y g.toContinuousMap)| := by
          simpa only [sub_add_sub_comm, sub_add_cancel] using
            abs_sub_le (rieszDomainExtFun S y (f + g).toContinuousMap)
              (rieszFunctional y p₁ + rieszFunctional y p₂)
              (rieszDomainExtFun S y f.toContinuousMap + rieszDomainExtFun S y g.toContinuousMap)
      _ ≤ |(rieszFunctional y p₁ + rieszFunctional y p₂) -
              rieszDomainExtFun S y (f + g).toContinuousMap| +
            (|rieszFunctional y p₁ - rieszDomainExtFun S y f.toContinuousMap| +
              |rieszFunctional y p₂ - rieszDomainExtFun S y g.toContinuousMap|) := by
          rw [abs_sub_comm (rieszDomainExtFun S y (f + g).toContinuousMap)]
          exact add_le_add_right (abs_add_le _ _) _
      _ ≤ ε / 2 + (ε / 4 + ε / 4) := add_le_add h3 (add_le_add h1 h2)
      _ = ε := by ring
  map_smul' c f := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc
    · have hp0 : ∀ x : S.domain,
          |eval x.1 (0 : MvPolynomial (Fin n) ℝ) - (0 : C_c(S.domain, ℝ)).toContinuousMap x| ≤ 0 :=
        fun x ↦ by simp
      have h0 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd
        (0 : C_c(S.domain, ℝ)).toContinuousMap 0 hp0
      simp only [map_zero, zero_sub, abs_neg, abs_nonpos_iff] at h0
      simp only [zero_smul, RingHom.id_apply, h0, dist_self, hε.le]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨p, hp⟩ := exists_mvPolynomial_approx_on_domain S f.toContinuousMap
        (div_pos hε (mul_pos two_pos hc_pos))
      have hcp : ∀ x : S.domain, |eval x.1 (C c * p) - (c • f).toContinuousMap x| ≤ ε / 2 := by
        intro x
        simp only [map_mul, eval_C, CompactlySupportedContinuousMap.coe_toContinuousMap,
          CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul]
        calc |c| * |eval x.1 p - f x|
            ≤ |c| * (ε / (2 * |c|)) := mul_le_mul_of_nonneg_left (hp x).le hc_pos.le
          _ = ε / 2 := by field_simp [hc_pos.ne']
      have h1 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd f.toContinuousMap p
        fun x ↦ (hp x).le
      have h2 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd (c • f).toContinuousMap
        (C c * p) hcp
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul] at h2
      rw [Real.dist_eq, RingHom.id_apply, smul_eq_mul]
      have hmul_abs :
          |c * rieszFunctional y p - c * rieszDomainExtFun S y f.toContinuousMap| ≤ ε / 2 := by
        rw [← mul_sub, abs_mul]
        calc |c| * |rieszFunctional y p - rieszDomainExtFun S y f.toContinuousMap|
            ≤ |c| * (ε / (2 * |c|)) := mul_le_mul_of_nonneg_left h1 hc_pos.le
          _ = ε / 2 := by field_simp [hc_pos.ne']
      calc |rieszDomainExtFun S y (c • f).toContinuousMap -
              c * rieszDomainExtFun S y f.toContinuousMap|
          ≤ |rieszDomainExtFun S y (c • f).toContinuousMap - c * rieszFunctional y p| +
              |c * rieszFunctional y p - c * rieszDomainExtFun S y f.toContinuousMap| :=
            abs_sub_le _ _ _
        _ ≤ |c * rieszFunctional y p - rieszDomainExtFun S y (c • f).toContinuousMap| +
              |c * rieszFunctional y p - c * rieszDomainExtFun S y f.toContinuousMap| := by
            rw [abs_sub_comm (rieszDomainExtFun S y (c • f).toContinuousMap)]
        _ ≤ ε / 2 + ε / 2 := add_le_add h2 hmul_abs
        _ = ε := add_halves ε
  monotone' f g hfg := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p₁, hp₁⟩ := exists_mvPolynomial_approx_on_domain S f.toContinuousMap
      (by positivity : (0 : ℝ) < ε / 4)
    obtain ⟨p₂, hp₂⟩ := exists_mvPolynomial_approx_on_domain S g.toContinuousMap
      (by positivity : (0 : ℝ) < ε / 4)
    have hpos : ∀ x ∈ S.domain, 0 ≤ eval x (p₂ - p₁ + C (ε / 2)) := by
      intro x hx
      simp only [map_add, map_sub, eval_C]
      have h1 := (abs_le.mp (hp₁ ⟨x, hx⟩).le).2
      have h2 := (abs_le.mp (hp₂ ⟨x, hx⟩).le).1
      have h3 : f ⟨x, hx⟩ ≤ g ⟨x, hx⟩ := hfg ⟨x, hx⟩
      dsimp only [CompactlySupportedContinuousMap.coe_toContinuousMap] at h1 h2
      linarith
    have hge := rieszFunctional_nonneg_of_forall_eval_nonneg S hy0 hy_psd hpos
    have hC : rieszFunctional y (C (ε / 2)) = ε / 2 := by
      rw [← monomial_zero', rieszFunctional_monomial, hy0, mul_one]
    rw [map_add, map_sub, hC] at hge
    have hc1 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd f.toContinuousMap p₁
      fun x ↦ (hp₁ x).le
    have hc2 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd g.toContinuousMap p₂
      fun x ↦ (hp₂ x).le
    have ha1 := (abs_le.mp hc1).1
    have ha2 := (abs_le.mp hc2).2
    dsimp only
    linarith

private lemma rieszDomainExtension_poly {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) [CompactSpace S.domain]
    {y : (Fin n →₀ ℕ) → ℝ}
    (hy0 : y 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional y (S.sigmaExt j * s ^ 2))
    (p : MvPolynomial (Fin n) ℝ) :
    rieszDomainExtension S hy0 hy_psd
      ⟨⟨fun x : S.domain ↦ eval x.1 p,
          (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩,
        HasCompactSupport.of_compactSpace _⟩ = rieszFunctional y p := by
  have h0 := abs_rieszFunctional_sub_rieszDomainExtFun_le S hy0 hy_psd
    ⟨fun x : S.domain ↦ eval x.1 p, (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
    p (δ := 0) (fun x ↦ by simp)
  rw [abs_nonpos_iff, sub_eq_zero] at h0
  exact h0.symm

/-- **Riesz–Markov Representation of Moment Limits**: any normalized real sequence
`yLim : (Fin n →₀ ℕ) → ℝ` satisfying `0 ≤ rieszFunctional yLim (S.sigmaExt j * s ^ 2)` for all
`j` and `s` is the moment sequence of a Borel probability measure `μ` supported on `S.domain`. -/
theorem measure_of_moment_limits {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {yLim : (Fin n →₀ ℕ) → ℝ}
    (hy0 : yLim 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      0 ≤ rieszFunctional yLim (S.sigmaExt j * s ^ 2)) :
    ∃ μ : Measure (Fin n → ℝ),
      IsProbabilityMeasure μ ∧ μ S.domainᶜ = 0 ∧ ∀ α : Fin n →₀ ℕ, measureMoment μ α = yLim α := by
  have : CompactSpace S.domain := isCompact_iff_compactSpace.mp S.isCompact_domain
  let Λ : C_c(S.domain, ℝ) →ₚ[ℝ] ℝ := rieszDomainExtension S hy0 hy_psd
  let μ₀ : Measure S.domain := RealRMK.rieszMeasure Λ
  let μ : Measure (Fin n → ℝ) := Measure.map Subtype.val μ₀
  have hmom : ∀ α : Fin n →₀ ℕ, measureMoment μ α = yLim α := by
    intro α
    rw [measureMoment_eq_integral_monomial,
      integral_map continuous_subtype_val.aemeasurable
        (MvPolynomial.continuous_eval (monomial α 1)).aestronglyMeasurable]
    let fα : C_c(S.domain, ℝ) :=
      ⟨⟨fun x : S.domain ↦ eval x.1 (monomial α 1),
          (MvPolynomial.continuous_eval (monomial α 1)).comp continuous_subtype_val⟩,
        HasCompactSupport.of_compactSpace _⟩
    have hint : ∫ x : S.domain, eval x.1 (monomial α 1) ∂μ₀ = ∫ x : S.domain, fα x ∂μ₀ := rfl
    rw [hint, RealRMK.integral_rieszMeasure Λ fα, rieszDomainExtension_poly S hy0 hy_psd,
      rieszFunctional_monomial, one_mul]
  have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μ₀ Subtype.val
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h0 := hmom 0
    rw [measureMoment_def, hy0] at h0
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      integral_const, smul_eq_mul, mul_one, measureReal_def] at h0
    exact (ENNReal.toReal_eq_one_iff (μ Set.univ)).mp h0
  refine ⟨μ, hprob, ?_, hmom⟩
  rw [Measure.map_apply continuous_subtype_val.measurable S.measurableSet_domain.compl]
  simp

/-- Pointwise limit version of `measure_of_moment_limits`: if `ySeq m → yLim` entrywise and
`0 ≤ rieszFunctional (ySeq m) (S.sigmaExt j * s ^ 2)` eventually for each `j, s`, then `yLim` is
the moment sequence of a Borel probability measure supported on `S.domain`. -/
theorem measure_of_moment_limits_of_tendsto {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {ySeq : ℕ → (Fin n →₀ ℕ) → ℝ}
    {yLim : (Fin n →₀ ℕ) → ℝ}
    (htend : ∀ α : Fin n →₀ ℕ, Tendsto (fun m ↦ ySeq m α) atTop (𝓝 (yLim α)))
    (hy0 : yLim 0 = 1)
    (hy_psd : ∀ (j : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      ∀ᶠ m in atTop, 0 ≤ rieszFunctional (ySeq m) (S.sigmaExt j * s ^ 2)) :
    ∃ μ : Measure (Fin n → ℝ),
      IsProbabilityMeasure μ ∧ μ S.domainᶜ = 0 ∧ ∀ α : Fin n →₀ ℕ, measureMoment μ α = yLim α := by
  refine measure_of_moment_limits S hy0 fun j s ↦ ?_
  have hp_tend : Tendsto (fun m ↦ rieszFunctional (ySeq m) (S.sigmaExt j * s ^ 2)) atTop
      (𝓝 (rieszFunctional yLim (S.sigmaExt j * s ^ 2))) := by
    set p := S.sigmaExt j * s ^ 2
    have h1 : Tendsto (fun m ↦ ∑ α ∈ p.support, p.coeff α * ySeq m α) atTop
        (𝓝 (∑ α ∈ p.support, p.coeff α * yLim α)) :=
      tendsto_finsetSum p.support fun α _ ↦ (htend α).const_mul (p.coeff α)
    have heq (z : (Fin n →₀ ℕ) → ℝ) : rieszFunctional z p = ∑ α ∈ p.support, p.coeff α * z α := by
      conv_lhs => rw [p.as_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [rieszFunctional_monomial]
    simpa only [heq] using h1
  exact ge_of_tendsto hp_tend (hy_psd j s)

end RieszMarkovRepresentation

/-! ### Convergence of `MeasureSDPExtended` (Theorem 4.1) and `MeasureSDP` (Theorem 2.1) -/

section SDPConvergenceTheorems

/-- **Compactness / Diagonal Subsequence Extraction for Archimedean Moment Sequences**:
given relaxation orders `m j → ∞` and truncated moment vectors `y j` that eventually satisfy
unit-mass normalization `y_0 = 1` and positive semidefiniteness of all localizing moment matrices
`M(σᵢ y j) ⪰ 0`, there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a Borel
probability measure `μ` supported on `S.domain` such that `(y (φ j))_α → ∫ x^α dμ` as `j → ∞`
for every multi-index `α ∈ ℕ₀ⁿ`. -/
theorem exists_subseq_tendsto_moments_of_archimedean {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (y : ∀ j, BoundedDegreeIndex (Fin n) (m j) → ℝ)
    (hy0 : ∀ᶠ j in atTop, y j ⟨0, Nat.zero_le _⟩ = 1)
    (hy_psd : ∀ᶠ j in atTop,
      ∀ i : Fin (J + 1), (localizingMomentMatrix S (m j) (y j) i).PosSemidef) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (Fin n → ℝ)),
      StrictMono φ ∧ IsProbabilityMeasure μ ∧ μ S.domainᶜ = 0 ∧
        ∀ α : Fin n →₀ ℕ,
          Tendsto (fun j ↦ extendMomentsZero (y (φ j)) α) atTop (𝓝 (measureMoment μ α)) := by
  obtain ⟨D₀, hD₀⟩ := exists_archimedean_degree_bound S
  have hbdd : ∀ α : Fin n →₀ ℕ, ∃ B : ℝ, ∀ j : ℕ, |extendMomentsZero (y j) α| ≤ B := by
    intro α
    have hev : ∀ᶠ j in atTop, |extendMomentsZero (y j) α| ≤ (S.R : ℝ) ^ α.degree := by
      filter_upwards [hm.eventually_ge_atTop (2 * α.degree + D₀), hy0, hy_psd] with j hmj hj0 hjpsd
      have hαm : α.degree ≤ m j := by omega
      rw [extendMomentsZero_apply_of_le _ hαm]
      exact (hD₀ (m j) (y j) hj0 hjpsd α hmj).2.2
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨(S.R : ℝ) ^ α.degree + ∑ j ∈ Finset.range N, |extendMomentsZero (y j) α|, fun j ↦ ?_⟩
    by_cases hj : N ≤ j
    · have hsum0 : 0 ≤ ∑ i ∈ Finset.range N, |extendMomentsZero (y i) α| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [hN j hj]
    · push Not at hj
      have hmem : j ∈ Finset.range N := Finset.mem_range.mpr hj
      have hle : |extendMomentsZero (y j) α| ≤
          ∑ i ∈ Finset.range N, |extendMomentsZero (y i) α| :=
        Finset.single_le_sum (f := fun i ↦ |extendMomentsZero (y i) α|)
          (fun _ _ ↦ abs_nonneg _) hmem
      have hR0 : (0 : ℝ) ≤ (S.R : ℝ) ^ α.degree := by positivity
      linarith
  choose B hB using hbdd
  let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  let K : Set ((Fin n → ℕ) → ℝ) := Set.pi Set.univ fun β ↦ Icc (-B (e.symm β)) (B (e.symm β))
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let xSeq : ℕ → (Fin n → ℕ) → ℝ := fun j β ↦ extendMomentsZero (y j) (e.symm β)
  have hxK : ∀ j : ℕ, xSeq j ∈ K := fun j β _ ↦ abs_le.mp (hB (e.symm β) j)
  obtain ⟨xLim, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hxK
  let yLim : (Fin n →₀ ℕ) → ℝ := fun α ↦ xLim (e α)
  have htend_lim : ∀ α : Fin n →₀ ℕ,
      Tendsto (fun j ↦ extendMomentsZero (y (φ j)) α) atTop (𝓝 (yLim α)) := by
    intro α
    have hcoord := tendsto_pi_nhds.mp hφ_tend (e α)
    simpa only [Function.comp_apply, xSeq, Equiv.symm_apply_apply, yLim] using hcoord
  have hy0_sub : ∀ᶠ j in atTop, extendMomentsZero (y (φ j)) 0 = 1 := by
    filter_upwards [hφ_mono.tendsto_atTop.eventually hy0] with j hj
    rw [extendMomentsZero_apply_of_le _ (Nat.zero_le _)]
    exact hj
  have hyLim0 : yLim 0 = 1 :=
    tendsto_nhds_unique (htend_lim 0) (tendsto_const_nhds.congr' (hy0_sub.mono fun _ h ↦ h.symm))
  have hyLim_psd : ∀ (i : Fin (J + 1)) (s : MvPolynomial (Fin n) ℝ),
      ∀ᶠ j in atTop, 0 ≤ rieszFunctional (extendMomentsZero (y (φ j))) (S.sigmaExt i * s ^ 2) := by
    intro i s
    filter_upwards [(hm.comp hφ_mono.tendsto_atTop).eventually_ge_atTop
        ((S.sigmaExt i).totalDegree + 2 * s.totalDegree),
      hφ_mono.tendsto_atTop.eventually hy_psd] with j hmj hjpsd
    rw [← truncatedRieszFunctional_eq_rieszFunctional_extendMomentsZero]
    exact truncatedRieszFunctional_sigmaExt_mul_sq_nonneg S hjpsd i s hmj
  obtain ⟨μ, hprob, hsupp, hmom⟩ := measure_of_moment_limits_of_tendsto S htend_lim hyLim0 hyLim_psd
  exact ⟨φ, μ, hφ_mono, hprob, hsupp, fun α ↦ by simpa only [hmom α] using htend_lim α⟩

private lemma rieszFunctional_extendMomentsZero_pullback_sub_eq_zero {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d}
    {k l : ℕ} (hkl : d * k ≤ l) {z : BoundedDegreeIndex (Fin n) l → ℝ}
    (hfeas : MeasureSDPExtendedFeasible S F k l z)
    {α : Fin n →₀ ℕ} (hα : α.degree ≤ k) :
    rieszFunctional (extendMomentsZero z) (F.pullbackPoly (monomial α 1) - monomial α 1) = 0 := by
  set p := F.pullbackPoly (monomial α 1) - monomial α 1
  have hpdeg : p.totalDegree ≤ l := by
    refine ((totalDegree_sub _ _).trans (max_le ?_ ?_)).trans hkl
    · exact (F.totalDegree_pullbackPoly_le _).trans
        (Nat.mul_le_mul_left d ((totalDegree_monomial_le _ _).trans hα))
    · exact (totalDegree_monomial_le _ _).trans
        (hα.trans (Nat.le_mul_of_pos_left k F.d_pos))
  let zRestr : BoundedDegreeIndex (Fin n) (d * k) → ℝ := fun β ↦ z ⟨β.1, β.2.trans hkl⟩
  have hinv_row : ((invarianceMatrix F k).mulVec zRestr) ⟨α, hα⟩ = 0 := by
    have hmul := congrFun (extendedInvarianceMatrix_mulVec_eq F hkl z) ⟨α, hα⟩
    rw [(measureSDPExtendedFeasible_iff.mp hfeas).1, Pi.zero_apply] at hmul
    exact hmul.symm
  rw [invarianceMatrix_mulVec_apply] at hinv_row
  have heq_func : rieszFunctional (extendMomentsZero z) p = truncatedRieszFunctional zRestr p := by
    rw [p.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsdeg_l : s.degree ≤ l := (le_totalDegree hs).trans hpdeg
    have hsdeg_dk : s.degree ≤ d * k := by
      have hpdeg_dk : p.totalDegree ≤ d * k := by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (F.totalDegree_pullbackPoly_le _).trans
            (Nat.mul_le_mul_left d ((totalDegree_monomial_le _ _).trans hα))
        · exact (totalDegree_monomial_le _ _).trans
            (hα.trans (Nat.le_mul_of_pos_left k F.d_pos))
      exact (le_totalDegree hs).trans hpdeg_dk
    rw [rieszFunctional_monomial, extendMomentsZero_apply_of_le _ hsdeg_l,
      truncatedRieszFunctional_monomial_of_le _ hsdeg_dk]
  rw [heq_func, hinv_row]

private lemma tendsto_subseq_measureSDPExtended_along {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain)
    {k l : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hl : ∀ j, d * k j ≤ l j)
    {cost : ((Fin n →₀ ℕ) → ℝ) → ℝ} (hcost : Continuous cost)
    (yOpt : ∀ j, BoundedDegreeIndex (Fin n) (l j) → ℝ)
    (hyOpt : ∀ᶠ j in atTop,
      IsMeasureSDPExtendedOptimal S F (k j) (l j) (fun z ↦ cost (extendMomentsZero z)) (yOpt j)) :
    ∃ (φ : ℕ → ℕ) (μStar : Measure (Fin n → ℝ)),
      StrictMono φ ∧ IsMeasureLPOptimal S.domain F cost μStar ∧
        ∀ α : Fin n →₀ ℕ,
          Tendsto (fun j ↦ extendMomentsZero (yOpt (φ j)) α) atTop (𝓝 (measureMoment μStar α)) := by
  have hl_tend : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_mul_of_pos_left (k j) F.d_pos).trans (hl j)) hk
  have hy0 : ∀ᶠ j in atTop, yOpt j ⟨0, Nat.zero_le _⟩ = 1 :=
    hyOpt.mono fun _ hj ↦
      (measureSDPExtendedFeasible_iff.mp (isMeasureSDPExtendedOptimal_iff.mp hj).1).2.1
  have hy_psd : ∀ᶠ j in atTop,
      ∀ i : Fin (J + 1), (localizingMomentMatrix S (l j) (yOpt j) i).PosSemidef :=
    hyOpt.mono fun _ hj ↦
      (measureSDPExtendedFeasible_iff.mp (isMeasureSDPExtendedOptimal_iff.mp hj).1).2.2
  obtain ⟨φ, μStar, hφ_mono, hprob, hsupp, htend⟩ :=
    exists_subseq_tendsto_moments_of_archimedean S hl_tend yOpt hy0 hy_psd
  have hinv : MeasurePreserving F.evalMap μStar μStar := by
    refine (isInvariant_iff_momentInvarianceSystem S.isCompact_domain hFS hsupp).mpr
      (momentInvarianceSystem_iff.mpr ⟨?_, fun α ↦ ?_⟩)
    · simp [measureMoment_def]
    · set p := F.pullbackPoly (monomial α 1) - monomial α 1
      have hp_tend : Tendsto (fun j ↦ rieszFunctional (extendMomentsZero (yOpt (φ j))) p) atTop
          (𝓝 (rieszFunctional (measureMoment μStar) p)) := by
        have h1 : Tendsto (fun j ↦ ∑ s ∈ p.support, p.coeff s * extendMomentsZero (yOpt (φ j)) s)
            atTop (𝓝 (∑ s ∈ p.support, p.coeff s * measureMoment μStar s)) :=
          tendsto_finsetSum p.support fun s _ ↦ (htend s).const_mul (p.coeff s)
        have heq (z : (Fin n →₀ ℕ) → ℝ) :
            rieszFunctional z p = ∑ s ∈ p.support, p.coeff s * z s := by
          conv_lhs => rw [p.as_sum, map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [rieszFunctional_monomial]
        simpa only [heq] using h1
      have hp_zero : ∀ᶠ j in atTop, rieszFunctional (extendMomentsZero (yOpt (φ j))) p = 0 := by
        filter_upwards [(hk.comp hφ_mono.tendsto_atTop).eventually_ge_atTop α.degree,
          hφ_mono.tendsto_atTop.eventually hyOpt] with j hαj hjOpt
        exact rieszFunctional_extendMomentsZero_pullback_sub_eq_zero (hl (φ j))
          (isMeasureSDPExtendedOptimal_iff.mp hjOpt).1 hαj
      exact tendsto_nhds_unique hp_tend (tendsto_const_nhds.congr' (hp_zero.mono fun _ h ↦ h.symm))
  have hfeasStar : MeasureLPFeasible S.domain F μStar :=
    measureLPFeasible_iff.mpr ⟨hprob, hsupp, hinv⟩
  have hoptStar : IsMeasureLPOptimal S.domain F cost μStar := by
    refine isMeasureLPOptimal_iff.mpr ⟨hfeasStar, fun ν hν ↦ ?_⟩
    have hcost_lhs : Tendsto (fun j ↦ cost (extendMomentsZero (yOpt (φ j)))) atTop
        (𝓝 (cost (measureMoment μStar))) :=
      hcost.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr htend)
    have htrunc_tend : ∀ α : Fin n →₀ ℕ,
        Tendsto (fun j ↦ extendMomentsZero (truncateMoments (l (φ j)) (measureMoment ν)) α) atTop
          (𝓝 (measureMoment ν α)) := by
      intro α
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hl_tend.comp hφ_mono.tendsto_atTop).eventually_ge_atTop α.degree] with j hαj
      rw [extendMomentsZero_apply_of_le _ hαj, truncateMoments_apply]
    have hcost_rhs :
        Tendsto (fun j ↦ cost (extendMomentsZero (truncateMoments (l (φ j)) (measureMoment ν))))
          atTop (𝓝 (cost (measureMoment ν))) :=
      hcost.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr htrunc_tend)
    have hle_ev : ∀ᶠ j in atTop,
        cost (extendMomentsZero (yOpt (φ j))) ≤
          cost (extendMomentsZero (truncateMoments (l (φ j)) (measureMoment ν))) := by
      filter_upwards [(hk.comp hφ_mono.tendsto_atTop).eventually_ge_atTop 1,
        hφ_mono.tendsto_atTop.eventually hyOpt] with j h1j hjOpt
      exact (isMeasureSDPExtendedOptimal_iff.mp hjOpt).2 _
        (hν.truncation_feasible_sdpExtended hFS h1j (hl (φ j)))
    exact le_of_tendsto_of_tendsto hcost_lhs hcost_rhs hle_ev
  exact ⟨φ, μStar, hφ_mono, hoptStar, htend⟩

/-- **Theorem 4.1 (`th:convergence-extended`)**: for any relaxation degree sequence `l k ≥ d * k`,
any continuous moment objective `cost : ((Fin n →₀ ℕ) → ℝ) → ℝ`, and any sequence of optimal
solutions `yOpt k` of `MeasureSDPExtended` at degree pair `(k, l k)` (`k ≥ 1`), there exist a
strictly increasing subsequence `φ : ℕ → ℕ` and an optimal Borel probability measure `μStar` for
`MeasureLP` on `S.domain` such that `(yOpt (φ j))_α → ∫ x^α dμStar` as `j → ∞` for every
multi-index `α ∈ ℕ₀ⁿ`. -/
theorem tendsto_subseq_measureSDPExtended_optimal {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain)
    {l : ℕ → ℕ} (hl : ∀ k, d * k ≤ l k)
    {cost : ((Fin n →₀ ℕ) → ℝ) → ℝ} (hcost : Continuous cost)
    (yOpt : ∀ k, BoundedDegreeIndex (Fin n) (l k) → ℝ)
    (hyOpt : ∀ k, 1 ≤ k →
      IsMeasureSDPExtendedOptimal S F k (l k) (fun z ↦ cost (extendMomentsZero z)) (yOpt k)) :
    ∃ (φ : ℕ → ℕ) (μStar : Measure (Fin n → ℝ)),
      StrictMono φ ∧ IsMeasureLPOptimal S.domain F cost μStar ∧
        ∀ α : Fin n →₀ ℕ,
          Tendsto (fun j ↦ extendMomentsZero (yOpt (φ j)) α) atTop (𝓝 (measureMoment μStar α)) :=
  tendsto_subseq_measureSDPExtended_along S hFS tendsto_id hl hcost yOpt
    (eventually_atTop.mpr ⟨1, hyOpt⟩)

/-- **Unique-Optimizer Convergence for `MeasureSDPExtended`**: if `μOpt` is the unique optimal
measure for `MeasureLP` on `S.domain`, then the entire sequence of optimal `MeasureSDPExtended`
moment vectors `(yOpt k)_α` converges to `∫ x^α dμOpt` as `k → ∞` for every `α ∈ ℕ₀ⁿ`. -/
theorem tendsto_measureSDPExtended_optimal_of_unique {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain)
    {l : ℕ → ℕ} (hl : ∀ k, d * k ≤ l k)
    {cost : ((Fin n →₀ ℕ) → ℝ) → ℝ} (hcost : Continuous cost)
    (yOpt : ∀ k, BoundedDegreeIndex (Fin n) (l k) → ℝ)
    (hyOpt : ∀ k, 1 ≤ k →
      IsMeasureSDPExtendedOptimal S F k (l k) (fun z ↦ cost (extendMomentsZero z)) (yOpt k))
    (μOpt : Measure (Fin n → ℝ))
    (huniq : ∀ ν, IsMeasureLPOptimal S.domain F cost ν → ν = μOpt) :
    ∀ α : Fin n →₀ ℕ,
      Tendsto (fun k ↦ extendMomentsZero (yOpt k) α) atTop (𝓝 (measureMoment μOpt α)) := by
  intro α
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hyOpt_sub : ∀ᶠ j in atTop,
      IsMeasureSDPExtendedOptimal S F (ns j) (l (ns j))
        (fun z ↦ cost (extendMomentsZero z)) (yOpt (ns j)) :=
    hns.eventually (eventually_atTop.mpr ⟨1, hyOpt⟩)
  obtain ⟨ms, μStar, _, hoptStar, htend⟩ :=
    tendsto_subseq_measureSDPExtended_along S hFS hns (fun j ↦ hl (ns j)) hcost
      (fun j ↦ yOpt (ns j)) hyOpt_sub
  have heq : μStar = μOpt := huniq μStar hoptStar
  exact ⟨ms, by simpa only [heq] using htend α⟩

private lemma isMeasureSDPOptimal_iff_extended {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k : ℕ)
    (cost : (BoundedDegreeIndex (Fin n) (d * k) → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) :
    IsMeasureSDPOptimal S F k cost y ↔ IsMeasureSDPExtendedOptimal S F k (d * k) cost y := by
  have hfeas : ∀ z, MeasureSDPFeasible S F k z ↔ MeasureSDPExtendedFeasible S F k (d * k) z := by
    intro z
    simp only [measureSDPFeasible_iff, measureSDPExtendedFeasible_iff,
      extendedInvarianceMatrix_mulVec_eq F (le_refl (d * k))]
  simp only [isMeasureSDPOptimal_iff, isMeasureSDPExtendedOptimal_iff, hfeas]

/-- **Theorem 2.1 (`[Korda2021invariant, Theorem 2]`, `th:convergence`)**: for any continuous
moment objective `cost : ((Fin n →₀ ℕ) → ℝ) → ℝ` and any sequence of optimal solutions `yOpt k` of
the order-`k` relaxation `MeasureSDP` (`k ≥ 1`), there exist a strictly increasing subsequence
`φ : ℕ → ℕ` and an optimal Borel probability measure `μStar` for `MeasureLP` on `S.domain` such
that `(yOpt (φ j))_α → ∫ x^α dμStar` as `j → ∞` for every multi-index `α ∈ ℕ₀ⁿ`. -/
theorem tendsto_subseq_measureSDP_optimal {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain)
    {cost : ((Fin n →₀ ℕ) → ℝ) → ℝ} (hcost : Continuous cost)
    (yOpt : ∀ k, BoundedDegreeIndex (Fin n) (d * k) → ℝ)
    (hyOpt : ∀ k, 1 ≤ k →
      IsMeasureSDPOptimal S F k (fun z ↦ cost (extendMomentsZero z)) (yOpt k)) :
    ∃ (φ : ℕ → ℕ) (μStar : Measure (Fin n → ℝ)),
      StrictMono φ ∧ IsMeasureLPOptimal S.domain F cost μStar ∧
        ∀ α : Fin n →₀ ℕ,
          Tendsto (fun j ↦ extendMomentsZero (yOpt (φ j)) α) atTop (𝓝 (measureMoment μStar α)) :=
  tendsto_subseq_measureSDPExtended_optimal S hFS (fun _ ↦ le_rfl) hcost yOpt
    fun k hk ↦ (isMeasureSDPOptimal_iff_extended S F k _ (yOpt k)).mp (hyOpt k hk)

/-- **Unique-Optimizer Convergence for `MeasureSDP` (`[Korda2021invariant, Theorem 2]`)**: if `μOpt`
is the unique optimal measure for `MeasureLP` on `S.domain`, then the entire sequence of optimal
`MeasureSDP` moment vectors `(yOpt k)_α` converges to `∫ x^α dμOpt` as `k → ∞` for every
`α ∈ ℕ₀ⁿ`. -/
theorem tendsto_measureSDP_optimal_of_unique {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain)
    {cost : ((Fin n →₀ ℕ) → ℝ) → ℝ} (hcost : Continuous cost)
    (yOpt : ∀ k, BoundedDegreeIndex (Fin n) (d * k) → ℝ)
    (hyOpt : ∀ k, 1 ≤ k →
      IsMeasureSDPOptimal S F k (fun z ↦ cost (extendMomentsZero z)) (yOpt k))
    (μOpt : Measure (Fin n → ℝ))
    (huniq : ∀ ν, IsMeasureLPOptimal S.domain F cost ν → ν = μOpt) :
    ∀ α : Fin n →₀ ℕ,
      Tendsto (fun k ↦ extendMomentsZero (yOpt k) α) atTop (𝓝 (measureMoment μOpt α)) :=
  tendsto_measureSDPExtended_optimal_of_unique S hFS (fun _ ↦ le_rfl) hcost yOpt
    (fun k hk ↦ (isMeasureSDPOptimal_iff_extended S F k _ (yOpt k)).mp (hyOpt k hk))
    μOpt huniq

end SDPConvergenceTheorems

end Papers.arxiv_2308_15318
