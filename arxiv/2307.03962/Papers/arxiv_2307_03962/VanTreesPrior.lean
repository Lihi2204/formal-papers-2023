module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Zero-Sum Simplex Hyperplane, Product Box, and Polynomial van Trees Prior

This module sets up the orthonormal basis `tangentCoord` for the zero-sum simplex tangent
hyperplane in `EuclideanSpace ℝ (Fin v)`, the affine embedding `simplexCube` of
$[-\delta, \delta]^{v-1}$ into $\Delta_v$, the compactly supported quartic prior `prior1D` with
Fisher information $10/\delta^2$, and product-measure Fubini integration lemmas on
`boxMeasure`.

## Main declarations

- `Papers.arxiv_2307_03962.tangentCoord`, `Papers.arxiv_2307_03962.sum_tangentCoord_eq_zero`,
  `Papers.arxiv_2307_03962.sum_sq_sum_tangentCoord_mul`: orthonormal coordinates on the
  zero-sum hyperplane and Parseval identity.
- `Papers.arxiv_2307_03962.boxSet`, `Papers.arxiv_2307_03962.simplexCube`,
  `Papers.arxiv_2307_03962.isProbDist_simplexCube`: interior simplex cube in $\Delta_v$.
- `Papers.arxiv_2307_03962.priorPhi`, `Papers.arxiv_2307_03962.priorPsi`,
  `Papers.arxiv_2307_03962.prior1D`, `Papers.arxiv_2307_03962.boxMeasure`,
  `Papers.arxiv_2307_03962.integral_boxMeasure_erase_mul`: univariate quartic prior and
  coordinate-wise product integration.

## Source correspondence

From `block.tex`:

- Technical prior construction supporting the asymptotic minimax lower bound (`block.tex:185`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2307_03962

open MeasureTheory ProbabilityTheory


section ZeroSumHyperplane

private noncomputable def onesVec (v : ℕ) : EuclideanSpace ℝ (Fin v) :=
  (WithLp.equiv 2 (Fin v → ℝ)).symm fun _ ↦ 1

private noncomputable def zeroSumSubmodule (v : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin v)) :=
  (ℝ ∙ onesVec v)ᗮ

private lemma onesVec_ne_zero {v : ℕ} (hv : 2 ≤ v) : onesVec v ≠ 0 := by
  intro h0
  have hx : (WithLp.equiv 2 (Fin v → ℝ)) (onesVec v) ⟨0, by omega⟩ = 0 := by
    rw [h0]; rfl
  norm_num [onesVec] at hx

private lemma finrank_zeroSumSubmodule {v : ℕ} (hv : 2 ≤ v) :
    Module.finrank ℝ (zeroSumSubmodule v) = v - 1 := by
  have hadd := (ℝ ∙ onesVec v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (onesVec_ne_zero hv), finrank_euclideanSpace_fin] at hadd
  change 1 + Module.finrank ℝ (zeroSumSubmodule v) = v at hadd
  omega

private noncomputable def zeroSumBasis {v : ℕ} (hv : 2 ≤ v) :
    OrthonormalBasis (Fin (v - 1)) ℝ (zeroSumSubmodule v) :=
  (stdOrthonormalBasis ℝ (zeroSumSubmodule v)).reindex
    (finCongr (finrank_zeroSumSubmodule hv))

/-- $k$-th orthonormal tangent basis vector for the zero-sum simplex hyperplane
$\{q \in \mathbb{R}^v \mid \sum_x q_x = 0\}$. -/
noncomputable def tangentCoord {v : ℕ} (hv : 2 ≤ v) (k : Fin (v - 1)) : Fin v → ℝ :=
  WithLp.equiv 2 (Fin v → ℝ) (zeroSumBasis hv k : EuclideanSpace ℝ (Fin v))

private lemma euclidean_inner_eq_sum {v : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin v)) :
    ⟪w₁, w₂⟫ = ∑ x : Fin v,
      WithLp.equiv 2 (Fin v → ℝ) w₁ x * WithLp.equiv 2 (Fin v → ℝ) w₂ x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [mul_comm]

lemma sum_tangentCoord_eq_zero {v : ℕ} (hv : 2 ≤ v) (k : Fin (v - 1)) :
    ∑ x : Fin v, tangentCoord hv k x = 0 := by
  have hmem : (zeroSumBasis hv k : EuclideanSpace ℝ (Fin v)) ∈ (ℝ ∙ onesVec v)ᗮ :=
    (zeroSumBasis hv k).2
  have hinn : ⟪(zeroSumBasis hv k : EuclideanSpace ℝ (Fin v)), onesVec v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
  rw [euclidean_inner_eq_sum] at hinn
  simpa [tangentCoord, onesVec] using hinn

private lemma sum_tangentCoord_mul_eq_ite {v : ℕ} (hv : 2 ≤ v) (k j : Fin (v - 1)) :
    ∑ x : Fin v, tangentCoord hv k x * tangentCoord hv j x = if k = j then 1 else 0 := by
  have hinn : ⟪(zeroSumBasis hv k : EuclideanSpace ℝ (Fin v)),
      (zeroSumBasis hv j : EuclideanSpace ℝ (Fin v))⟫ = if k = j then 1 else 0 := by
    rw [← Submodule.coe_inner, (zeroSumBasis hv).inner_eq_ite]
  rwa [euclidean_inner_eq_sum] at hinn

lemma abs_tangentCoord_le_one {v : ℕ} (hv : 2 ≤ v) (k : Fin (v - 1)) (x : Fin v) :
    |tangentCoord hv k x| ≤ 1 := by
  have hsq : tangentCoord hv k x ^ 2 ≤ 1 := by
    have hsum := sum_tangentCoord_mul_eq_ite hv k k
    simp only [↓reduceIte, ← sq] at hsum
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ ↦ sq_nonneg (tangentCoord hv k y)) (Finset.mem_univ x)
  rwa [sq_le_one_iff_abs_le_one] at hsq

lemma sum_sq_sum_tangentCoord_mul {v : ℕ} (hv : 2 ≤ v) (q : Fin v → ℝ) :
    ∑ k : Fin (v - 1), (∑ x : Fin v, tangentCoord hv k x * q x) ^ 2 =
      (∑ x : Fin v, q x ^ 2) - (∑ x : Fin v, q x) ^ 2 / (v : ℝ) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  let qE : EuclideanSpace ℝ (Fin v) := (WithLp.equiv 2 (Fin v → ℝ)).symm q
  let c : ℝ := (∑ x : Fin v, q x) / (v : ℝ)
  let q₀ : EuclideanSpace ℝ (Fin v) := qE - c • onesVec v
  have hq₀_mem : q₀ ∈ zeroSumSubmodule v := by
    rw [zeroSumSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_left,
      euclidean_inner_eq_sum]
    have hcoord : ∀ x : Fin v,
        WithLp.equiv 2 (Fin v → ℝ) q₀ x * WithLp.equiv 2 (Fin v → ℝ) (onesVec v) x =
          q x - c := fun x ↦ by simp [q₀, qE, onesVec]
    simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [c]
    field_simp [hv_pos.ne']
    ring
  have hparseval := (zeroSumBasis hv).sum_sq_inner_right ⟨q₀, hq₀_mem⟩
  have hinn_k : ∀ k : Fin (v - 1),
      ⟪zeroSumBasis hv k, ⟨q₀, hq₀_mem⟩⟫ = ∑ x : Fin v, tangentCoord hv k x * q x := fun k ↦ by
    change ⟪(zeroSumBasis hv k : EuclideanSpace ℝ (Fin v)), qE - c • onesVec v⟫ = _
    have hmem : (zeroSumBasis hv k : EuclideanSpace ℝ (Fin v)) ∈ (ℝ ∙ onesVec v)ᗮ :=
      (zeroSumBasis hv k).2
    have h0 : ⟪(zeroSumBasis hv k : EuclideanSpace ℝ (Fin v)), onesVec v⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
    rw [inner_sub_right, inner_smul_right, h0, mul_zero, sub_zero, euclidean_inner_eq_sum]
    rfl
  have hnorm_sq : ‖(⟨q₀, hq₀_mem⟩ : zeroSumSubmodule v)‖ ^ 2 =
      (∑ x : Fin v, q x ^ 2) - (∑ x : Fin v, q x) ^ 2 / (v : ℝ) := by
    change ‖q₀‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ x : Fin v, (q₀ x) ^ 2 = q x ^ 2 - 2 * c * q x + c ^ 2 := fun x ↦ by
      change (q x - c * 1) ^ 2 = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [c]
    field_simp [hv_pos.ne']
    ring
  simp_rw [hinn_k] at hparseval
  exact hparseval.trans hnorm_sq

lemma sum_sq_sum_tangentCoord_mul_le {v : ℕ} (hv : 2 ≤ v) (q : Fin v → ℝ) :
    ∑ k : Fin (v - 1), (∑ x : Fin v, tangentCoord hv k x * q x) ^ 2 ≤
      ∑ x : Fin v, q x ^ 2 := by
  rw [sum_sq_sum_tangentCoord_mul hv q]
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ (∑ x : Fin v, q x) ^ 2 / (v : ℝ) := div_nonneg (sq_nonneg _) hv_pos.le
  linarith

end ZeroSumHyperplane

/-! ### Simplex cube, polynomial 1D prior, and product box measure -/

section PolynomialPriorAndBox

/-- Closed coordinate hypercube $[-\delta, \delta]^m \subseteq \mathbb{R}^m$. -/
def boxSet (m : ℕ) (δ : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-δ) δ

lemma measurableSet_boxSet (m : ℕ) (δ : ℝ) : MeasurableSet (boxSet m δ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma isCompact_boxSet (m : ℕ) (δ : ℝ) : IsCompact (boxSet m δ) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma mem_boxSet_iff {m : ℕ} {δ : ℝ} {θ : Fin m → ℝ} :
    θ ∈ boxSet m δ ↔ ∀ k : Fin m, θ k ∈ Set.Icc (-δ) δ :=
  ⟨fun h k ↦ h k trivial, fun h k _ ↦ h k⟩

lemma update_mem_boxSet {m : ℕ} {δ : ℝ} {θ : Fin m → ℝ} (hθ : θ ∈ boxSet m δ)
    (k : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (-δ) δ) :
    Function.update θ k t ∈ boxSet m δ := by
  rw [mem_boxSet_iff] at hθ ⊢
  intro j
  by_cases hjk : j = k
  · subst hjk; simpa using ht
  · simpa [hjk] using hθ j

/-- Affine embedding of parameter $\theta \in \mathbb{R}^{v-1}$ into the simplex hyperplane
centered at the uniform distribution $1/v$. -/
noncomputable def simplexCube {v : ℕ} (hv : 2 ≤ v) (θ : Fin (v - 1) → ℝ) (x : Fin v) :
    ℝ :=
  1 / (v : ℝ) + ∑ k : Fin (v - 1), θ k * tangentCoord hv k x

@[simp]
lemma simplexCube_apply {v : ℕ} (hv : 2 ≤ v) (θ : Fin (v - 1) → ℝ) (x : Fin v) :
    simplexCube hv θ x = 1 / (v : ℝ) + ∑ k : Fin (v - 1), θ k * tangentCoord hv k x := by rfl

lemma continuous_simplexCube {v : ℕ} (hv : 2 ≤ v) (x : Fin v) :
    Continuous (fun θ : Fin (v - 1) → ℝ ↦ simplexCube hv θ x) := by
  simp_rw [simplexCube_apply]; fun_prop

lemma sum_simplexCube_eq_one {v : ℕ} (hv : 2 ≤ v) (θ : Fin (v - 1) → ℝ) :
    ∑ x : Fin v, simplexCube hv θ x = 1 := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  simp only [simplexCube, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_tangentCoord_eq_zero hv, mul_zero, Finset.sum_const_zero,
    add_zero]
  field_simp [hv_pos.ne']

lemma one_sub_mul_delta_pos {v : ℕ} (hv : 2 ≤ v) {δ : ℝ}
    (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1))) :
    0 < 1 - (v : ℝ) * ((v : ℝ) - 1) * δ := by
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hprod_pos : 0 < (v : ℝ) * ((v : ℝ) - 1) := by nlinarith
  have hlt : δ * ((v : ℝ) * ((v : ℝ) - 1)) < 1 := (lt_div_iff₀ hprod_pos).mp hδ_ub
  linarith

lemma simplexCube_ge_of_mem_boxSet {v : ℕ} (hv : 2 ≤ v) {δ : ℝ} (hδ : 0 < δ)
    {θ : Fin (v - 1) → ℝ} (hθ : θ ∈ boxSet (v - 1) δ) (x : Fin v) :
    (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) / (v : ℝ) ≤ simplexCube hv θ x := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  rw [mem_boxSet_iff] at hθ
  have hterm : ∀ k : Fin (v - 1), -δ ≤ θ k * tangentCoord hv k x := fun k ↦ by
    have habs_θ : |θ k| ≤ δ := abs_le.mpr (hθ k)
    have habs_u : |tangentCoord hv k x| ≤ 1 := abs_tangentCoord_le_one hv k x
    have habs_mul : |θ k * tangentCoord hv k x| ≤ δ := by
      rw [abs_mul]
      calc |θ k| * |tangentCoord hv k x| ≤ δ * 1 :=
            mul_le_mul habs_θ habs_u (abs_nonneg _) hδ.le
        _ = δ := mul_one δ
    exact (abs_le.mp habs_mul).1
  have hsum : -(((v : ℝ) - 1) * δ) ≤ ∑ k : Fin (v - 1), θ k * tangentCoord hv k x := by
    calc -(((v : ℝ) - 1) * δ)
        = ∑ _k : Fin (v - 1), (-δ) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one]
            ring
      _ ≤ ∑ k : Fin (v - 1), θ k * tangentCoord hv k x :=
            Finset.sum_le_sum fun k _ ↦ hterm k
  have hlhs : (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) / (v : ℝ) =
      1 / (v : ℝ) - ((v : ℝ) - 1) * δ := by
    field_simp [hv_pos.ne']
  rw [hlhs, simplexCube]
  linarith

lemma isProbDist_simplexCube {v : ℕ} (hv : 2 ≤ v) {δ : ℝ} (hδ : 0 < δ)
    (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1))) {θ : Fin (v - 1) → ℝ}
    (hθ : θ ∈ boxSet (v - 1) δ) :
    IsProbDist (simplexCube hv θ) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hnum_pos := one_sub_mul_delta_pos hv hδ_ub
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, sum_simplexCube_eq_one hv θ⟩
  exact le_trans (div_pos hnum_pos hv_pos).le (simplexCube_ge_of_mem_boxSet hv hδ hθ x)

lemma sum_tangentCoord_mul_simplexCube {v : ℕ} (hv : 2 ≤ v) (θ : Fin (v - 1) → ℝ)
    (k : Fin (v - 1)) :
    ∑ x : Fin v, tangentCoord hv k x * simplexCube hv θ x = θ k := by
  simp only [simplexCube, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ x : Fin v, tangentCoord hv k x * (1 / (v : ℝ)) = 0 := by
    rw [← Finset.sum_mul, sum_tangentCoord_eq_zero hv, zero_mul]
  have h2 : ∑ x : Fin v, tangentCoord hv k x * (∑ j : Fin (v - 1), θ j * tangentCoord hv j x) =
      θ k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (v - 1),
        ∑ x : Fin v, tangentCoord hv k x * (θ j * tangentCoord hv j x) =
          θ j * if k = j then 1 else 0 := fun j ↦ by
      have hm : ∀ x : Fin v, tangentCoord hv k x * (θ j * tangentCoord hv j x) =
          θ j * (tangentCoord hv k x * tangentCoord hv j x) := fun _ ↦ by ring
      simp_rw [hm, ← Finset.mul_sum, sum_tangentCoord_mul_eq_ite hv k j]
    simp_rw [hinner, mul_ite, mul_one, mul_zero]
    simp
  rw [h1, h2, zero_add]

/-- Square-root amplitude $\phi_\delta(t) = \sqrt{15 / (16 \delta^5)}(\delta^2 - t^2)$ for the 1D
van Trees prior. -/
noncomputable def priorPhi (δ t : ℝ) : ℝ :=
  Real.sqrt (15 / (16 * δ ^ 5)) * (δ ^ 2 - t ^ 2)

/-- Score-like derivative factor $\psi_\delta(t) = 2 \phi_\delta'(t)$ of the 1D van Trees
prior. -/
noncomputable def priorPsi (δ t : ℝ) : ℝ :=
  -4 * Real.sqrt (15 / (16 * δ ^ 5)) * t

/-- Compactly supported quartic 1D van Trees prior density $\phi_\delta(t)^2$ on
$[-\delta, \delta]$. -/
noncomputable def prior1D (δ t : ℝ) : ℝ :=
  priorPhi δ t ^ 2

@[simp]
lemma prior1D_apply (δ t : ℝ) : prior1D δ t = priorPhi δ t ^ 2 := by rfl

lemma prior1D_nonneg (δ t : ℝ) : 0 ≤ prior1D δ t :=
  sq_nonneg _

lemma prior1D_neg_self (δ : ℝ) : prior1D δ (-δ) = 0 := by
  simp [prior1D, priorPhi]

lemma prior1D_self (δ : ℝ) : prior1D δ δ = 0 := by
  simp [prior1D, priorPhi]

lemma priorPhi_def (δ : ℝ) :
    priorPhi δ = fun t ↦ Real.sqrt (15 / (16 * δ ^ 5)) * (δ ^ 2 - t ^ 2) := by rfl

lemma continuous_priorPhi (δ : ℝ) : Continuous (priorPhi δ) := by
  rw [priorPhi_def]; fun_prop

lemma priorPsi_def (δ : ℝ) : priorPsi δ = fun t ↦ -4 * Real.sqrt (15 / (16 * δ ^ 5)) * t := by rfl

lemma continuous_priorPsi (δ : ℝ) : Continuous (priorPsi δ) := by
  rw [priorPsi_def]; fun_prop

lemma continuous_prior1D (δ : ℝ) : Continuous (prior1D δ) :=
  (continuous_priorPhi δ).pow 2

lemma hasDerivAt_prior1D (δ t : ℝ) :
    HasDerivAt (prior1D δ) (priorPhi δ t * priorPsi δ t) t := by
  let c : ℝ := Real.sqrt (15 / (16 * δ ^ 5))
  have hsub : HasDerivAt (fun r : ℝ ↦ δ ^ 2 - r ^ 2) (0 - (2 : ℝ) * t ^ (2 - 1)) t :=
    (hasDerivAt_const t (δ ^ 2)).fun_sub (hasDerivAt_pow 2 t)
  have hphi : HasDerivAt (priorPhi δ) (c * (0 - (2 : ℝ) * t ^ (2 - 1))) t :=
    hsub.const_mul c
  have hsq : HasDerivAt (fun r ↦ priorPhi δ r * priorPhi δ r)
      (c * (0 - (2 : ℝ) * t ^ (2 - 1)) * priorPhi δ t +
        priorPhi δ t * (c * (0 - (2 : ℝ) * t ^ (2 - 1)))) t :=
    hphi.fun_mul hphi
  refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · simp [prior1D, sq]
  · simp only [priorPsi, c, Nat.reduceSub, pow_one]; ring

lemma prior1D_eq_of_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    prior1D δ t = (15 / (16 * δ ^ 5)) * (δ ^ 2 - t ^ 2) ^ 2 := by
  dsimp [prior1D, priorPhi]
  rw [mul_pow, Real.sq_sqrt (by positivity)]

lemma priorPsi_sq_eq_of_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    priorPsi δ t ^ 2 = (15 / δ ^ 5) * t ^ 2 := by
  dsimp [priorPsi]
  have h1 : (-4 * Real.sqrt (15 / (16 * δ ^ 5)) * t) ^ 2 =
      16 * (Real.sqrt (15 / (16 * δ ^ 5))) ^ 2 * t ^ 2 := by ring
  rw [h1, Real.sq_sqrt (by positivity)]
  field_simp [hδ.ne']

lemma integral_prior1D {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in (-δ)..δ, prior1D δ t) = 1 := by
  let F : ℝ → ℝ := fun t ↦
    (15 / (16 * δ ^ 5)) * (δ ^ 4 * t - 2 / 3 * δ ^ 2 * t ^ 3 + 1 / 5 * t ^ 5)
  have hderiv : ∀ t ∈ Set.uIcc (-δ) δ, HasDerivAt F (prior1D δ t) t := fun t _ ↦ by
    have hp1 : HasDerivAt (fun r : ℝ ↦ δ ^ 4 * r) (δ ^ 4 * 1) t :=
      (hasDerivAt_id t).const_mul (δ ^ 4)
    have hp3 : HasDerivAt (fun r : ℝ ↦ 2 / 3 * δ ^ 2 * r ^ 3)
        (2 / 3 * δ ^ 2 * ((3 : ℝ) * t ^ (3 - 1))) t :=
      (hasDerivAt_pow 3 t).const_mul (2 / 3 * δ ^ 2)
    have hp5 : HasDerivAt (fun r : ℝ ↦ 1 / 5 * r ^ 5)
        ((1 / 5 : ℝ) * ((5 : ℝ) * t ^ (5 - 1))) t :=
      (hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ)
    have htot : HasDerivAt F
        ((15 / (16 * δ ^ 5)) *
          (δ ^ 4 * 1 - 2 / 3 * δ ^ 2 * ((3 : ℝ) * t ^ (3 - 1)) +
            (1 / 5 : ℝ) * ((5 : ℝ) * t ^ (5 - 1)))) t :=
      ((hp1.fun_sub hp3).fun_add hp5).const_mul (15 / (16 * δ ^ 5))
    refine htot.congr_deriv ?_
    rw [prior1D_eq_of_pos hδ t]
    simp only [Nat.reduceSub]
    ring
  have hint : IntervalIntegrable (prior1D δ) volume (-δ) δ :=
    (continuous_prior1D δ).intervalIntegrable (-δ) δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  field_simp [hδ.ne']
  ring

lemma integral_priorPsi_sq {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in (-δ)..δ, priorPsi δ t ^ 2) = 10 / δ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ (5 / δ ^ 5) * t ^ 3
  have hderiv : ∀ t ∈ Set.uIcc (-δ) δ, HasDerivAt F (priorPsi δ t ^ 2) t := fun t _ ↦ by
    have hp3 : HasDerivAt F ((5 / δ ^ 5) * ((3 : ℝ) * t ^ (3 - 1))) t :=
      (hasDerivAt_pow 3 t).const_mul (5 / δ ^ 5)
    refine hp3.congr_deriv ?_
    rw [priorPsi_sq_eq_of_pos hδ t]
    simp only [Nat.reduceSub]
    ring
  have hint : IntervalIntegrable (fun t ↦ priorPsi δ t ^ 2) volume (-δ) δ :=
    ((continuous_priorPsi δ).pow 2).intervalIntegrable (-δ) δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  field_simp [hδ.ne']
  ring

/-- Lebesgue measure restricted to the interval $[-\delta, \delta]$. -/
noncomputable abbrev segMeasure (δ : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc (-δ) δ)

/-- Product Lebesgue measure on the $m$-dimensional parameter cube $[-\delta, \delta]^m$. -/
noncomputable abbrev boxMeasure (m : ℕ) (δ : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ ↦ segMeasure δ

lemma boxMeasure_eq_restrict (m : ℕ) (δ : ℝ) :
    boxMeasure m δ = (volume : Measure (Fin m → ℝ)).restrict (boxSet m δ) := by
  rw [boxSet, MeasureTheory.volume_pi, Measure.restrict_pi_pi]

lemma integrable_boxMeasure {m : ℕ} {δ : ℝ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContinuousOn F (boxSet m δ)) :
    Integrable F (boxMeasure m δ) := by
  rw [boxMeasure_eq_restrict]
  exact hF.integrableOn_compact (isCompact_boxSet m δ)

lemma integral_boxMeasure_nonneg {m : ℕ} {δ : ℝ} {F : (Fin m → ℝ) → ℝ}
    (hF : ∀ θ ∈ boxSet m δ, 0 ≤ F θ) :
    0 ≤ ∫ θ, F θ ∂(boxMeasure m δ) := by
  rw [boxMeasure_eq_restrict]
  exact setIntegral_nonneg (measurableSet_boxSet m δ) hF

lemma integral_boxMeasure_mono {m : ℕ} {δ : ℝ} {F G : (Fin m → ℝ) → ℝ}
    (hF : ContinuousOn F (boxSet m δ)) (hG : ContinuousOn G (boxSet m δ))
    (hle : ∀ θ ∈ boxSet m δ, F θ ≤ G θ) :
    (∫ θ, F θ ∂(boxMeasure m δ)) ≤ ∫ θ, G θ ∂(boxMeasure m δ) := by
  have hIntF := integrable_boxMeasure hF
  have hIntG := integrable_boxMeasure hG
  rw [boxMeasure_eq_restrict] at hIntF hIntG ⊢
  exact setIntegral_mono_on hIntF hIntG (measurableSet_boxSet m δ) hle

private lemma integral_segMeasure_eq_intervalIntegral {δ : ℝ} (hδ : 0 ≤ δ) (g : ℝ → ℝ) :
    (∫ t, g t ∂(segMeasure δ)) = ∫ t in (-δ)..δ, g t := by
  rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma integral_boxMeasure_prod_prior1D (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ θ, (∏ j : Fin m, prior1D δ (θ j)) ∂(boxMeasure m δ)) = 1 := by
  rw [boxMeasure, MeasureTheory.integral_fintype_prod_eq_pow, Fintype.card_fin,
    integral_segMeasure_eq_intervalIntegral hδ.le, integral_prior1D hδ, one_pow]

lemma integral_boxMeasure_erase_mul {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (k : Fin d)
    {G : (Fin d → ℝ) → ℝ} (hG : ContinuousOn G (boxSet d δ)) {c : ℝ}
    (h1D : ∀ θ ∈ boxSet d δ, (∫ t in (-δ)..δ, G (Function.update θ k t)) = c) :
    (∫ θ, (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) * G θ ∂(boxMeasure d δ)) = c := by
  cases d with
  | zero => exact k.elim0
  | succ m =>
    let F : (Fin (m + 1) → ℝ) → ℝ :=
      fun θ ↦ (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) * G θ
    have hF_cont : ContinuousOn F (boxSet (m + 1) δ) := by
      refine ContinuousOn.mul ?_ hG
      exact continuousOn_finsetProd _ fun j _ ↦
        ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).symm
    have hem : MeasurePreserving e ((segMeasure δ).prod (boxMeasure m δ))
        (boxMeasure (m + 1) δ) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ segMeasure δ) k).symm
    have hIntF : Integrable F (boxMeasure (m + 1) δ) := integrable_boxMeasure hF_cont
    have hIntComp : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ F (e p))
        ((segMeasure δ).prod (boxMeasure m δ)) :=
      (hem.integrable_comp_emb e.measurableEmbedding).mpr hIntF
    have hsplit : (∫ θ, F θ ∂(boxMeasure (m + 1) δ)) =
        ∫ θ', (∫ t in (-δ)..δ, F (k.insertNth (α := fun _ ↦ ℝ) t θ')) ∂(boxMeasure m δ) := by
      rw [← hem.integral_comp' F, MeasureTheory.integral_prod _ hIntComp,
        MeasureTheory.integral_integral_swap hIntComp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
      dsimp only
      rw [integral_segMeasure_eq_intervalIntegral hδ.le]
      rfl
    have herase_prod : ∀ (t : ℝ) (θ' : Fin m → ℝ),
        (∏ j ∈ Finset.univ.erase k, prior1D δ (k.insertNth (α := fun _ ↦ ℝ) t θ' j)) =
          ∏ j : Fin m, prior1D δ (θ' j) := fun t θ' ↦ by
      have huniv : (Finset.univ : Finset (Fin (m + 1))).erase k =
          Finset.univ.map k.succAboveEmb := by
        rw [Fin.univ_succAbove m k, Finset.erase_cons]
      rw [huniv, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.coe_succAboveEmb, Fin.insertNth_apply_succAbove]
    rw [hsplit, boxMeasure_eq_restrict]
    have hcongr :
        ∫ θ' in boxSet m δ, (∫ t in (-δ)..δ, F (k.insertNth (α := fun _ ↦ ℝ) t θ')) =
          ∫ θ' in boxSet m δ, (∏ j : Fin m, prior1D δ (θ' j)) * c := by
      refine setIntegral_congr_fun (measurableSet_boxSet m δ) fun θ' hθ' ↦ ?_
      have hfn : ∀ t : ℝ, F (k.insertNth (α := fun _ ↦ ℝ) t θ') =
          (∏ j : Fin m, prior1D δ (θ' j)) * G (k.insertNth (α := fun _ ↦ ℝ) t θ') := fun t ↦ by
        dsimp [F]; rw [herase_prod]
      simp_rw [hfn, intervalIntegral.integral_const_mul]
      let θ₀ : Fin (m + 1) → ℝ := k.insertNth (α := fun _ ↦ ℝ) 0 θ'
      have hθ₀ : θ₀ ∈ boxSet (m + 1) δ := by
        rw [mem_boxSet_iff]
        rw [mem_boxSet_iff] at hθ'
        refine k.forall_iff_succAbove.mpr ⟨?_, fun j ↦ ?_⟩
        · dsimp only [θ₀]
          rw [Fin.insertNth_apply_same]
          exact ⟨by linarith, hδ.le⟩
        · dsimp only [θ₀]
          rw [Fin.insertNth_apply_succAbove]
          exact hθ' j
      have hupd : ∀ t : ℝ, k.insertNth (α := fun _ ↦ ℝ) t θ' = Function.update θ₀ k t := fun t ↦ by
        refine funext (k.forall_iff_succAbove.mpr ⟨?_, fun r ↦ ?_⟩)
        · rw [Fin.insertNth_apply_same, Function.update_self]
        · dsimp only [θ₀]
          rw [Fin.insertNth_apply_succAbove, Function.update_of_ne (Fin.succAbove_ne k r),
            Fin.insertNth_apply_succAbove]
      simp_rw [hupd]
      rw [h1D θ₀ hθ₀]
    rw [hcongr, ← boxMeasure_eq_restrict, MeasureTheory.integral_mul_const,
      integral_boxMeasure_prod_prior1D m hδ, one_mul]

end PolynomialPriorAndBox


end Papers.arxiv_2307_03962
