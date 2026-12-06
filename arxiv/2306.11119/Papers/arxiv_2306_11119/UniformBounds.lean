module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2306_11119.Basic
public import Papers.arxiv_2306_11119.HeisenbergRegular
public import Papers.arxiv_2306_11119.AffineDomainOrbits
public import Papers.arxiv_2306_11119.GaussianAndWindow
public import Papers.arxiv_2306_11119.ThetaInvariance

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform Bounds on Fundamental Domains and $\Gamma$-Orbits

This module proves the uniform cusp estimates and $\Gamma$-orbit bounds for the Jacobi theta
modulus `thetaMod` and the smooth quadratic Weyl sums `thetaSum` in Cellarosi and Osman's paper
*Bounds for Smooth Theta Sums with Rational Parameters* (`arXiv:2306.11119`), under standard Lean
axioms:

- Summability of the shifted inverse-distance lattice series
  $\sum_{n \in \mathbb{Z}^k} \|n - v\|^{-\eta}$ for $\eta > k$ and $\theta_k(v) > 0$, definition of
  the lattice series constant `latticeSeriesConst`, cardinality bounds $1 \le |\mathcal{M}| \le 2^k$
  on the closest-integer set `closestIntSet`, and the uniform $O_\eta(1)$ tail estimate
  `latticeSeries_sub_closest_le` via `latticeTailBound`.
- Pointwise upper bounds on `thetaMod` in the upper half-plane region $\mathrm{Im}(z) \ge 1/2$
  (`thetaMod_le_of_im_ge_half`) and on the two cusp pieces `fundDomainInfty`
  (`thetaMod_le_of_mem_fundDomainInfty`) and `fundDomainOne` (`thetaMod_le_of_mem_fundDomainOne`),
  together with a counterexample `corFinfty_literal_counterexample` showing that the literal
  $|z| \ge 1$ domain `fundDomainInftyLiteral 1` violates the uniform cusp bound near $z = 1$.
- The $\Gamma$-orbit supremum constant `orbitConst`, uniform bound `thetaMod_le_orbitConst`,
  smooth Weyl sum bounds `thetaSum_bound_of_mFun_pos_exact`, `thetaSum_bound_of_mFun_pos`,
  `thetaSum_bound_inf_eta`, and `thetaSum_bound_of_mFun_pos_large_N`, and the explicit 1D Riemann
  zeta bound `thetaMod_le_zeta_of_mFunOne_ge`.

## Main declarations

- `summable_inv_norm_intVec_ne_zero`, `summable_inv_norm_sub_rpow`.
- `latticeSeriesConst`, `latticeSeriesConst_def`, `latticeSeriesConst_nonneg`,
  `latticeSeriesConst_pos`.
- `closestIntSet`, `mem_closestIntSet_iff`, `closestIntSet_finite`, `closestIntSet_ncard_bounds`.
- `latticeTailBound`, `latticeTailBound_def`, `latticeTailBound_nonneg`,
  `latticeSeries_sub_closest_le`, `latticeSeriesConst_le_of_distToInt_ge`.
- `thetaMod_le_of_im_ge_half`, `thetaMod_le_of_mem_fundDomainInfty`,
  `corFinfty_literal_counterexample`, `thetaMod_le_of_mem_fundDomainOne`.
- `orbitConst`, `orbitConst_def`, `orbitConst_bddAbove`, `orbitConst_nonneg`, `orbitConst_pos`,
  `orbitConst_le_of_mFun_ge`.
- `thetaMod_le_orbitConst`, `thetaSum_bound_of_mFun_pos_exact`, `thetaSum_bound_of_mFun_pos`,
  `thetaSum_bound_inf_eta`, `thetaSum_bound_of_mFun_pos_large_N`,
  `exists_thetaSum_bound_of_mFun_pos`, `thetaMod_le_zeta_of_mFunOne_ge`.

## Source correspondence

- `uniform-bounds-v1.tex`: Lemma `\label{L2.1Bdd}` and
  `\eqref{def-C(k,xi2,eta)}` (lines 9–42), Remark `\label{remark-size-constant}` (lines 43–49),
  Corollary `\label{corFinfty}` (lines 52–67), and Corollary `\label{corFone}` (lines 72–98).
- `key-ingredients.tex`: Theorem `\label{bounded-sums-chapter-5}`,
  `\eqref{constant-M}`, `\eqref{regular-f-bound-inf_eta}`, and `\eqref{implied-constant}`
  (lines 96–200), and Remark `\label{remark:remove-explicit-dependence-upon-vecbeta}`
  (lines 205–208).
- `study-of-the-orbits.tex`: Remark `\label{remark:k=1}`
  `\eqref{eq:k=1_constant}` (lines 63–78).
-/

public section

namespace Papers.arxiv_2306_11119

open Complex Real MeasureTheory Set Filter UpperHalfPlane
open scoped Topology RealInnerProductSpace

private lemma one_le_norm_sq_intVec_of_ne_zero {k : ℕ} {m : Fin k → ℤ} (hm : m ≠ 0) :
    (1 : ℝ) ≤ ‖intVec m‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hi_abs : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
  have hi_real : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast hi_abs
  have hi_sq : (1 : ℝ) ≤ ‖intVec m i‖ ^ 2 := by
    rw [intVec_apply, Real.norm_eq_abs]
    nlinarith
  rw [EuclideanSpace.norm_sq_eq]
  exact hi_sq.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖intVec m j‖) (Finset.mem_univ i))

private lemma one_le_norm_intVec_of_ne_zero {k : ℕ} {m : Fin k → ℤ} (hm : m ≠ 0) :
    (1 : ℝ) ≤ ‖intVec m‖ := by
  have hsq := one_le_norm_sq_intVec_of_ne_zero hm
  nlinarith [norm_nonneg (intVec m)]

private lemma rpow_neg_le_one_add_mul_sq {a t η : ℝ} (ha : 0 < a) (ht : 0 < t) (hη : 0 < η)
    (h1 : 1 ≤ a * t ^ 2) :
    t ^ (-η) ≤ (2 * a) ^ (η / 2) * (1 + a * t ^ 2) ^ (-(η / 2)) := by
  have h2a_pos : 0 < 2 * a := mul_pos zero_lt_two ha
  have hrpow : ((2 * a) * t ^ 2) ^ (-(η / 2)) ≤ (1 + a * t ^ 2) ^ (-(η / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hrew : ((2 * a) * t ^ 2) ^ (-(η / 2)) = (2 * a) ^ (-(η / 2)) * t ^ (-η) := by
    rw [Real.mul_rpow h2a_pos.le (sq_nonneg _), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    congr 2; push_cast; ring
  have h2a : (2 * a) ^ (η / 2) * (2 * a) ^ (-(η / 2)) = 1 := by
    rw [← Real.rpow_add h2a_pos, add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg h2a_pos.le (η / 2))
  rwa [hrew, ← mul_assoc, h2a, one_mul] at hmul

/-! ### Section 1: Lattice Series Constant and Closest-Integer Tail Estimate -/

/-- Nonzero integer lattice vectors have summable inverse Euclidean norm powers `‖m‖^{-η}`
whenever `k < η`. -/
theorem summable_inv_norm_intVec_ne_zero {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η) :
    Summable fun m : {m : Fin k → ℤ // m ≠ 0} ↦ ‖intVec m.1‖ ^ (-η) := by
  have hη_pos : 0 < η := lt_of_le_of_lt (Nat.cast_nonneg k) hη
  have hbase := (summable_inv_one_add_norm_sq_rpow_intVec hη 1 one_pos
    (0 : EuclideanSpace ℝ (Fin k))).comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val : {m : Fin k → ℤ // m ≠ 0} → _))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun m ↦ ?_)
    (hbase.mul_left ((2 * 1 : ℝ) ^ (η / 2)))
  simpa only [Function.comp_apply, sub_zero] using rpow_neg_le_one_add_mul_sq one_pos
    (lt_of_lt_of_le one_pos (one_le_norm_intVec_of_ne_zero m.2)) hη_pos
    (by simpa only [one_mul] using one_le_norm_sq_intVec_of_ne_zero m.2)

/-- Shifted inverse Euclidean norm powers `‖intVec n - v‖^{-η}` are summable over `ℤ^k` whenever
`k < η` and `0 < distToInt v`. -/
theorem summable_inv_norm_sub_rpow {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    {v : EuclideanSpace ℝ (Fin k)} (hv : 0 < distToInt v) :
    Summable fun n : Fin k → ℤ ↦ ‖intVec n - v‖ ^ (-η) := by
  have hη_pos : 0 < η := lt_of_le_of_lt (Nat.cast_nonneg k) hη
  let a : ℝ := 1 / (distToInt v) ^ 2
  have ha : 0 < a := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
    ((summable_inv_one_add_norm_sq_rpow_intVec hη a ha v).mul_left ((2 * a) ^ (η / 2)))
  have hdist : distToInt v ≤ ‖intVec n - v‖ := distToInt_le v n
  refine rpow_neg_le_one_add_mul_sq ha (lt_of_lt_of_le hv hdist) hη_pos ?_
  dsimp only [a]
  rw [one_div_mul_eq_div, one_le_div (by positivity)]
  exact pow_le_pow_left₀ hv.le hdist 2

/-- The lattice series constant `C(k, ξ₂, η) = 2^{(2η - k)/4} ∑_{n ∈ ℤ^k} ‖n - ξ₂‖^{-η}`. -/
noncomputable def latticeSeriesConst (k : ℕ) (ξ₂ : EuclideanSpace ℝ (Fin k)) (η : ℝ) : ℝ :=
  (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ∑' n : Fin k → ℤ, ‖intVec n - ξ₂‖ ^ (-η)

/-- Unfolding identity for `latticeSeriesConst`. -/
theorem latticeSeriesConst_def (k : ℕ) (ξ₂ : EuclideanSpace ℝ (Fin k)) (η : ℝ) :
    latticeSeriesConst k ξ₂ η =
      (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ∑' n : Fin k → ℤ, ‖intVec n - ξ₂‖ ^ (-η) := by rfl

/-- `latticeSeriesConst k ξ₂ η` is always nonnegative. -/
theorem latticeSeriesConst_nonneg (k : ℕ) (ξ₂ : EuclideanSpace ℝ (Fin k)) (η : ℝ) :
    0 ≤ latticeSeriesConst k ξ₂ η := by
  rw [latticeSeriesConst_def]
  exact mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- `latticeSeriesConst k ξ₂ η` is strictly positive whenever `k < η` and `0 < distToInt ξ₂`. -/
theorem latticeSeriesConst_pos {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    {ξ₂ : EuclideanSpace ℝ (Fin k)} (hξ : 0 < distToInt ξ₂) :
    0 < latticeSeriesConst k ξ₂ η := by
  rw [latticeSeriesConst_def]
  have h0_pos : 0 < ‖intVec 0 - ξ₂‖ ^ (-η) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le hξ (distToInt_le ξ₂ 0)) _
  have hle : ‖intVec 0 - ξ₂‖ ^ (-η) ≤ ∑' n : Fin k → ℤ, ‖intVec n - ξ₂‖ ^ (-η) :=
    (summable_inv_norm_sub_rpow hη hξ).le_tsum 0 (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (lt_of_lt_of_le h0_pos hle)

/-- The set `𝓜 = {n ∈ ℤ^k | ‖n - v‖ = θ_k(v)}` of closest integer lattice points to `v`. -/
def closestIntSet {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : Set (Fin k → ℤ) :=
  {n | ‖intVec n - v‖ = distToInt v}

@[simp]
theorem mem_closestIntSet_iff {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} {n : Fin k → ℤ} :
    n ∈ closestIntSet v ↔ ‖intVec n - v‖ = distToInt v := by rfl

private lemma abs_round_sub_le_coord (x : ℝ) (m : ℤ) :
    |(round x : ℝ) - x| ≤ |(m : ℝ) - x| := by
  have h := norm_roundVec_sub_le (WithLp.toLp 2 ![x]) ![m]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    at hsq
  simp only [PiLp.sub_apply, intVec_apply, roundVec_apply, Matrix.cons_val_zero,
    Real.norm_eq_abs] at hsq
  nlinarith [abs_nonneg ((round x : ℝ) - x), abs_nonneg ((m : ℝ) - x)]

private lemma mem_pair_floor_of_abs_sub_le_half {x : ℝ} {m : ℤ} (h : |(m : ℝ) - x| ≤ 1 / 2) :
    m ∈ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) := by
  have hfl_le : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt_fl : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hm_gt : (((⌊x⌋ - 1 : ℤ) : ℝ)) < (m : ℝ) := by push_cast; linarith [(abs_le.mp h).1]
  have hm_lt : (m : ℝ) < (((⌊x⌋ + 2 : ℤ) : ℝ)) := by push_cast; linarith [(abs_le.mp h).2]
  have hm_ge : ⌊x⌋ - 1 < m := by exact_mod_cast hm_gt
  have hm_le : m < ⌊x⌋ + 2 := by exact_mod_cast hm_lt
  have hor : m = ⌊x⌋ ∨ m = ⌊x⌋ + 1 := by omega
  simpa using hor

private noncomputable def closestIntBox {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    Finset (Fin k → ℤ) :=
  Fintype.piFinset fun i : Fin k ↦ ({⌊v i⌋, ⌊v i⌋ + 1} : Finset ℤ)

private lemma closestIntSet_subset_box {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    closestIntSet v ⊆ (closestIntBox v : Set (Fin k → ℤ)) := by
  intro n hn
  rw [mem_closestIntSet_iff, distToInt_eq_round] at hn
  have hsq : ‖intVec n - v‖ ^ 2 = ‖intVec (roundVec v) - v‖ ^ 2 := by rw [hn]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  have hle_coord : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ ‖(intVec n - v) j‖ ^ 2 - ‖(intVec (roundVec v) - v) j‖ ^ 2 := fun j _ ↦ by
    simp only [PiLp.sub_apply, intVec_apply, roundVec_apply, Real.norm_eq_abs]
    have hle := abs_round_sub_le_coord (v j) (n j)
    exact sub_nonneg.mpr (sq_le_sq.mpr (by simpa [abs_abs] using hle))
  have hsum_zero : (∑ j : Fin k,
      (‖(intVec n - v) j‖ ^ 2 - ‖(intVec (roundVec v) - v) j‖ ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, hsq, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hle_coord).mp hsum_zero
  rw [Finset.mem_coe, closestIntBox, Fintype.mem_piFinset]
  intro i
  have hi := sub_eq_zero.mp (hzero i (Finset.mem_univ i))
  simp only [PiLp.sub_apply, intVec_apply, roundVec_apply, Real.norm_eq_abs] at hi
  have habs : |(n i : ℝ) - v i| = |(round (v i) : ℝ) - v i| := by
    nlinarith [abs_nonneg ((n i : ℝ) - v i), abs_nonneg ((round (v i) : ℝ) - v i)]
  exact mem_pair_floor_of_abs_sub_le_half
    (by rw [habs, abs_sub_comm]; exact abs_sub_round (v i))

/-- The closest-integer set `closestIntSet v` is finite for every `v ∈ ℝ^k`. -/
theorem closestIntSet_finite {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    (closestIntSet v).Finite :=
  (closestIntBox v).finite_toSet.subset (closestIntSet_subset_box v)

/-- The number of closest integer lattice points to `v ∈ ℝ^k` satisfies
`1 ≤ (closestIntSet v).ncard ≤ 2 ^ k`. -/
theorem closestIntSet_ncard_bounds {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    1 ≤ (closestIntSet v).ncard ∧ (closestIntSet v).ncard ≤ 2 ^ k := by
  have hmem : roundVec v ∈ closestIntSet v := by rw [mem_closestIntSet_iff, distToInt_eq_round]
  refine ⟨Nat.succ_le_of_lt ((Set.ncard_pos (closestIntSet_finite v)).mpr ⟨roundVec v, hmem⟩), ?_⟩
  calc (closestIntSet v).ncard
      ≤ ((closestIntBox v : Set (Fin k → ℤ))).ncard :=
        Set.ncard_le_ncard (closestIntSet_subset_box v) (closestIntBox v).finite_toSet
    _ = (closestIntBox v).card := Set.ncard_coe_finset _
    _ = ∏ i : Fin k, ({⌊v i⌋, ⌊v i⌋ + 1} : Finset ℤ).card := by
        rw [closestIntBox, Fintype.card_piFinset]
    _ = ∏ _i : Fin k, 2 := Finset.prod_congr rfl fun _ _ ↦ Finset.card_pair (by omega)
    _ = 2 ^ k := by simp

/-- Uniform dimension-and-exponent tail constant
`2^η ∑_{m ∈ ℤ^k \ {0}} ‖m‖^{-η}` bounding the non-closest lattice terms. -/
noncomputable def latticeTailBound (k : ℕ) (η : ℝ) : ℝ :=
  (2 : ℝ) ^ η * ∑' m : {m : Fin k → ℤ // m ≠ 0}, ‖intVec m.1‖ ^ (-η)

/-- Unfolding identity for `latticeTailBound`. -/
theorem latticeTailBound_def (k : ℕ) (η : ℝ) :
    latticeTailBound k η =
      (2 : ℝ) ^ η * ∑' m : {m : Fin k → ℤ // m ≠ 0}, ‖intVec m.1‖ ^ (-η) := by rfl

/-- `latticeTailBound k η` is always nonnegative. -/
theorem latticeTailBound_nonneg (k : ℕ) (η : ℝ) : 0 ≤ latticeTailBound k η := by
  rw [latticeTailBound_def]
  exact mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

private lemma half_norm_intVec_le_norm_shift {k : ℕ} (v : EuclideanSpace ℝ (Fin k))
    (m : Fin k → ℤ) :
    (1 / 2 : ℝ) * ‖intVec m‖ ≤ ‖intVec (roundVec v + m) - v‖ := by
  have hsq : ((1 / 2 : ℝ) * ‖intVec m‖) ^ 2 ≤ ‖intVec (roundVec v + m) - v‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, intVec_add, PiLp.add_apply, intVec_apply, roundVec_apply,
      Real.norm_eq_abs, sq_abs]
    by_cases hmi : m i = 0
    · rw [hmi, Int.cast_zero, add_zero]
      exact le_trans (by norm_num) (sq_nonneg _)
    · have hm1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hmi
      have hround : |(round (v i) : ℝ) - v i| ≤ 1 / 2 := by
        rw [abs_sub_comm]; exact abs_sub_round (v i)
      have htri : |(m i : ℝ)| - |(round (v i) : ℝ) - v i| ≤
          |(round (v i) : ℝ) + (m i : ℝ) - v i| := by
        simpa [add_sub_assoc, add_comm] using
          abs_sub_abs_le_abs_add (m i : ℝ) ((round (v i) : ℝ) - v i)
      have hlo : (1 / 2 : ℝ) * |(m i : ℝ)| ≤ |(round (v i) : ℝ) + (m i : ℝ) - v i| := by
        linarith
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hlo 2
  nlinarith [norm_nonneg (intVec m), norm_nonneg (intVec (roundVec v + m) - v)]

private lemma latticeSeries_le_distToInt_add_tail {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    {v : EuclideanSpace ℝ (Fin k)} (hv : 0 < distToInt v) :
    (∑' n : Fin k → ℤ, ‖intVec n - v‖ ^ (-η)) ≤
      (distToInt v) ^ (-η) + latticeTailBound k η := by
  have hη_pos : 0 < η := lt_of_le_of_lt (Nat.cast_nonneg k) hη
  let g : (Fin k → ℤ) → ℝ := fun n ↦ ‖intVec n - v‖ ^ (-η)
  let F : (Fin k → ℤ) → ℝ := fun m ↦ g (roundVec v + m)
  have hg_sum : Summable g := summable_inv_norm_sub_rpow hη hv
  have hF_sum : Summable F := hg_sum.comp_injective (add_right_injective (roundVec v))
  have hreindex : (∑' n : Fin k → ℤ, g n) = ∑' m : Fin k → ℤ, F m :=
    ((Equiv.addLeft (roundVec v)).tsum_eq g).symm
  have hsub_eq : (∑' m : {m : Fin k → ℤ // m ≠ 0}, F m.1) =
      ∑' m : Fin k → ℤ, if m = 0 then 0 else F m := by
    change (∑' m : ({m : Fin k → ℤ | m ≠ 0} : Set (Fin k → ℤ)), F m.1) = _
    rw [tsum_subtype ({m : Fin k → ℤ | m ≠ 0}) F]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0 <;> simp [Set.indicator, hm]
  have hsplit : (∑' m : Fin k → ℤ, F m) = F 0 + ∑' m : {m : Fin k → ℤ // m ≠ 0}, F m.1 := by
    rw [hF_sum.tsum_eq_add_tsum_ite 0, hsub_eq]
  have hF0 : F 0 = (distToInt v) ^ (-η) := by dsimp only [F, g]; rw [add_zero, ← distToInt_eq_round]
  have htail_sum : Summable fun m : {m : Fin k → ℤ // m ≠ 0} ↦ F m.1 :=
    hF_sum.comp_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : {m : Fin k → ℤ // m ≠ 0} → _))
  have hmaj_sum : Summable fun m : {m : Fin k → ℤ // m ≠ 0} ↦ (2 : ℝ) ^ η * ‖intVec m.1‖ ^ (-η) :=
    (summable_inv_norm_intVec_ne_zero hη).mul_left ((2 : ℝ) ^ η)
  have htail_le : (∑' m : {m : Fin k → ℤ // m ≠ 0}, F m.1) ≤ latticeTailBound k η := by
    rw [latticeTailBound_def, ← tsum_mul_left]
    refine htail_sum.tsum_le_tsum (fun m ↦ ?_) hmaj_sum
    dsimp only [F, g]
    have hm_pos : 0 < ‖intVec m.1‖ := lt_of_lt_of_le one_pos (one_le_norm_intVec_of_ne_zero m.2)
    have hlo := half_norm_intVec_le_norm_shift v m.1
    calc ‖intVec (roundVec v + m.1) - v‖ ^ (-η)
        ≤ ((1 / 2 : ℝ) * ‖intVec m.1‖) ^ (-η) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
      _ = (2 : ℝ) ^ η * ‖intVec m.1‖ ^ (-η) := by
          rw [Real.mul_rpow (by norm_num) hm_pos.le, one_div, Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, neg_neg]
  change (∑' n : Fin k → ℤ, g n) ≤ (distToInt v) ^ (-η) + latticeTailBound k η
  rw [hreindex, hsplit, hF0]; linarith

/-- Decomposition of the lattice series into its leading closest-integer pole
`|𝓜| / θ_k(v)^η` plus a nonnegative remainder bounded uniformly by `latticeTailBound k η`. -/
theorem latticeSeries_sub_closest_le {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    {v : EuclideanSpace ℝ (Fin k)} (hv : 0 < distToInt v) :
    0 ≤ (∑' n : Fin k → ℤ, ‖intVec n - v‖ ^ (-η)) -
        ((closestIntSet v).ncard : ℝ) / (distToInt v) ^ η ∧
      (∑' n : Fin k → ℤ, ‖intVec n - v‖ ^ (-η)) -
        ((closestIntSet v).ncard : ℝ) / (distToInt v) ^ η ≤ latticeTailBound k η := by
  have hg_sum : Summable fun n : Fin k → ℤ ↦ ‖intVec n - v‖ ^ (-η) :=
    summable_inv_norm_sub_rpow hη hv
  have hfin : (closestIntSet v).Finite := closestIntSet_finite v
  have hrpow_inv : (distToInt v) ^ (-η) = 1 / (distToInt v) ^ η := by
    rw [Real.rpow_neg hv.le, one_div]
  refine ⟨?_, ?_⟩
  · let M : Finset (Fin k → ℤ) := hfin.toFinset
    have hsum_M : (∑ n ∈ M, ‖intVec n - v‖ ^ (-η)) =
        ((closestIntSet v).ncard : ℝ) / (distToInt v) ^ η := by
      have hcongr : (∑ n ∈ M, ‖intVec n - v‖ ^ (-η)) = ∑ _n ∈ M, (1 / (distToInt v) ^ η) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [mem_closestIntSet_iff.mp (hfin.mem_toFinset.mp hn), hrpow_inv]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div, Set.ncard_eq_toFinset_card _ hfin]
    have hle := hg_sum.sum_le_tsum M (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  · have hcard : (1 : ℝ) ≤ ((closestIntSet v).ncard : ℝ) := by
      exact_mod_cast (closestIntSet_ncard_bounds v).1
    have hlead : (distToInt v) ^ (-η) ≤ ((closestIntSet v).ncard : ℝ) / (distToInt v) ^ η := by
      rw [hrpow_inv]; exact div_le_div_of_nonneg_right hcard (Real.rpow_nonneg hv.le η)
    linarith [latticeSeries_le_distToInt_add_tail hη hv]

/-- Uniform upper bound on `latticeSeriesConst k v η` whenever `0 < δ ≤ distToInt v` and
`k < η`. -/
theorem latticeSeriesConst_le_of_distToInt_ge {k : ℕ} {η δ : ℝ} (hη : (k : ℝ) < η)
    (hδ : 0 < δ) {v : EuclideanSpace ℝ (Fin k)} (hv : δ ≤ distToInt v) :
    latticeSeriesConst k v η ≤
      (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * (δ ^ (-η) + latticeTailBound k η) := by
  have hη_pos : 0 < η := lt_of_le_of_lt (Nat.cast_nonneg k) hη
  rw [latticeSeriesConst_def]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
  have hupper := latticeSeries_le_distToInt_add_tail hη (lt_of_lt_of_le hδ hv)
  have hmono : (distToInt v) ^ (-η) ≤ δ ^ (-η) :=
    Real.rpow_le_rpow_of_nonpos hδ hv (by linarith)
  linarith

/-! ### Section 2: Uniform Cusp Bounds and Literal-Domain Counterexample -/

private lemma thetaMod_le_japanese_series {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (z : ℍ) (φ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f z φ ξ ≤ (z.im ^ ((k : ℝ) / 4) *
      ∑' n : Fin k → ℤ, (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2))) * kappaNorm η f := by
  rw [thetaMod_def]
  let term : (Fin k → ℤ) → ℂ := fun n ↦
    phiTransform φ f (Real.sqrt z.im • (intVec n - ξ.2)) *
      eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec n) ξ.1)
  have hsum_norm : Summable fun n : Fin k → ℤ ↦ ‖term n‖ :=
    (summable_thetaMod_summand hη hf z φ ξ).norm
  have hmaj_sum : Summable fun n : Fin k → ℤ ↦
      kappaNorm η f * (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2)) :=
    ((summable_inv_one_add_norm_sq_rpow_intVec hη z.im z.im_pos ξ.2).mul_left
      (kappaNorm η f)).congr fun _ ↦ by rw [mul_comm z.im]
  have htsum_le : ‖∑' n : Fin k → ℤ, term n‖ ≤
      kappaNorm η f * ∑' n : Fin k → ℤ, (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2)) := by
    rw [← tsum_mul_left]
    refine (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum (fun n ↦ ?_) hmaj_sum)
    dsimp only [term]; rw [norm_mul, norm_eChar, mul_one]
    have hbd := norm_phiTransform_le_kappaNorm hf (Real.sqrt z.im • (intVec n - ξ.2)) φ
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hbd
    have hnsq : ‖Real.sqrt z.im • (intVec n - ξ.2)‖ ^ 2 = ‖intVec n - ξ.2‖ ^ 2 * z.im := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt z.im_pos.le, mul_comm]
    simpa only [hnsq] using hbd
  calc z.im ^ ((k : ℝ) / 4) * ‖∑' n : Fin k → ℤ, term n‖
      ≤ z.im ^ ((k : ℝ) / 4) *
          (kappaNorm η f * ∑' n : Fin k → ℤ, (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2))) :=
        mul_le_mul_of_nonneg_left htsum_le (Real.rpow_nonneg z.im_pos.le _)
    _ = (z.im ^ ((k : ℝ) / 4) *
          ∑' n : Fin k → ℤ, (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2))) * kappaNorm η f := by
        ring

/-- Uniform upper bound on `thetaMod f z φ ξ` in the region `1 / 2 ≤ z.im` whenever `k < η`,
`f ∈ S_η(ℝ^k)`, and `0 < distToInt ξ.2`. -/
theorem thetaMod_le_of_im_ge_half {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {z : ℍ} (hy : (1 / 2 : ℝ) ≤ z.im) (φ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} (hξ : 0 < distToInt ξ.2) :
    thetaMod f z φ ξ ≤ latticeSeriesConst k ξ.2 η * kappaNorm η f := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hη_pos : 0 < η := lt_of_le_of_lt hk_nonneg hη
  refine (thetaMod_le_japanese_series hη hf z φ ξ).trans
    (mul_le_mul_of_nonneg_right ?_ (kappaNorm_nonneg hf))
  have hjap_sum : Summable fun n : Fin k → ℤ ↦ (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2)) :=
    (summable_inv_one_add_norm_sq_rpow_intVec hη z.im z.im_pos ξ.2).congr fun _ ↦ by
      rw [mul_comm z.im]
  have hlat_sum : Summable fun n : Fin k → ℤ ↦ z.im ^ (-(η / 2)) * ‖intVec n - ξ.2‖ ^ (-η) :=
    (summable_inv_norm_sub_rpow hη hξ).mul_left (z.im ^ (-(η / 2)))
  have hseries_le : (∑' n : Fin k → ℤ, (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2))) ≤
      z.im ^ (-(η / 2)) * ∑' n : Fin k → ℤ, ‖intVec n - ξ.2‖ ^ (-η) := by
    rw [← tsum_mul_left]
    refine hjap_sum.tsum_le_tsum (fun n ↦ ?_) hlat_sum
    have hn_pos : 0 < ‖intVec n - ξ.2‖ := lt_of_lt_of_le hξ (distToInt_le ξ.2 n)
    calc (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2))
        ≤ (‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (sq_pos_of_pos hn_pos) z.im_pos)
            (by linarith) (by linarith)
      _ = z.im ^ (-(η / 2)) * ‖intVec n - ξ.2‖ ^ (-η) := by
          rw [Real.mul_rpow (sq_nonneg _) z.im_pos.le, mul_comm,
            ← Real.rpow_natCast ‖intVec n - ξ.2‖ 2, ← Real.rpow_mul hn_pos.le]
          congr 2; push_cast; ring
  have hy_pow : z.im ^ ((k : ℝ) / 4) * z.im ^ (-(η / 2)) ≤ (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) := by
    rw [← Real.rpow_add z.im_pos, show (k : ℝ) / 4 + -(η / 2) = -((2 * η - (k : ℝ)) / 4) by ring]
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by linarith)).trans_eq
      (by rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg])
  rw [latticeSeriesConst_def]
  calc z.im ^ ((k : ℝ) / 4) * (∑' n : Fin k → ℤ, (1 + ‖intVec n - ξ.2‖ ^ 2 * z.im) ^ (-(η / 2)))
      ≤ (z.im ^ ((k : ℝ) / 4) * z.im ^ (-(η / 2))) *
          ∑' n : Fin k → ℤ, ‖intVec n - ξ.2‖ ^ (-η) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hseries_le (Real.rpow_nonneg z.im_pos.le _)
    _ ≤ (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ∑' n : Fin k → ℤ, ‖intVec n - ξ.2‖ ^ (-η) :=
        mul_le_mul_of_nonneg_right hy_pow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- Uniform bound on `thetaMod f z φ ξ` for points `(z, φ, ξ)` in the cusp-at-infinity region
`fundDomainInfty k`. -/
theorem thetaMod_le_of_mem_fundDomainInfty {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {z : ℍ} {φ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)}
    (hmem : (z, φ, ξ) ∈ fundDomainInfty k) (hξ : 0 < distToInt ξ.2) :
    thetaMod f z φ ξ ≤ latticeSeriesConst k ξ.2 η * kappaNorm η f :=
  thetaMod_le_of_im_ge_half hη hf (im_ge_half_of_mem_fundDomainInfty hmem) φ hξ

private lemma eChar_half_sub_half_sq (j : ℤ) :
    eChar ((1 / 2 : ℝ) * ((j : ℝ) - 1 / 2) ^ 2) = eChar (1 / 8) := by
  have heven : (2 : ℤ) ∣ j * (j - 1) := by
    rw [show j * (j - 1) = (j - 1) * (j - 1 + 1) by ring]
    exact (Int.even_mul_succ_self (j - 1)).two_dvd
  let q : ℤ := (j * (j - 1)) / 2
  have hmulR : (2 : ℝ) * (q : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
    exact_mod_cast Int.mul_ediv_cancel' heven
  rw [show (1 / 2 : ℝ) * ((j : ℝ) - 1 / 2) ^ 2 = (1 / 8 : ℝ) + (q : ℝ) by linarith, eChar_add_int]

private lemma thetaMod_gaussian1D_one_add_eps_halfVec {ε : ℝ} (hε : 0 < ε) :
    thetaMod gaussian1D ⟨⟨1, ε⟩, hε⟩ 0 (0, halfVec 1) =
      ε ^ ((1 : ℝ) / 4) *
        ∑' n : Fin 1 → ℤ, Real.exp (-Real.pi * (ε * ((n 0 : ℝ) - 1 / 2) ^ 2)) := by
  have hz_re : (⟨⟨1, ε⟩, hε⟩ : ℍ).re = 1 := rfl
  have hz_im : (⟨⟨1, ε⟩, hε⟩ : ℍ).im = ε := rfl
  rw [thetaMod_def, hz_re, hz_im]
  simp only [Nat.cast_one, phiTransform_zero, mul_one, inner_zero_right, add_zero]
  congr 1
  have hpull : (∑' n : Fin 1 → ℤ, gaussian1D (Real.sqrt ε • (intVec n - halfVec 1)) *
      eChar ((1 / 2) * ‖intVec n - halfVec 1‖ ^ 2)) =
      (((∑' n : Fin 1 → ℤ, Real.exp (-Real.pi * (ε * ((n 0 : ℝ) - 1 / 2) ^ 2))) : ℝ) : ℂ) *
        eChar (1 / 8) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hnsq : ‖intVec n - halfVec 1‖ ^ 2 = ((n 0 : ℝ) - 1 / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
    have hw0 : ((Real.sqrt ε • (intVec n - halfVec 1)) 0) ^ 2 = ε * ((n 0 : ℝ) - 1 / 2) ^ 2 := by
      simp [mul_pow, Real.sq_sqrt hε.le]
    rw [gaussian1D_def, hw0, hnsq, eChar_half_sub_half_sq (n 0)]
  rw [hpull, norm_mul, norm_eChar, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)]

private def posIntSingletonEmb : ℕ ↪ (Fin 1 → ℤ) where
  toFun j := fun _ ↦ (j : ℤ) + 1
  inj' a b h := by have : (a : ℤ) + 1 = (b : ℤ) + 1 := congrArg (fun f ↦ f 0) h; omega

/-- Counterexample showing that the literal `|z| ≥ 1` cusp-at-infinity set
`fundDomainInftyLiteral 1` violates the uniform `latticeSeriesConst` bound for `gaussian1D` at every
regularity exponent `1 < η`, as points `1 + i ε` approach the cusp at `1`. -/
theorem corFinfty_literal_counterexample {η : ℝ} (hη : 1 < η) :
    ∃ z : ℍ, (z, (0 : ℝ), ((0 : EuclideanSpace ℝ (Fin 1)), halfVec 1)) ∈
      fundDomainInftyLiteral 1 ∧
      latticeSeriesConst 1 (halfVec 1) η * kappaNorm η gaussian1D <
        thetaMod gaussian1D z 0 (0, halfVec 1) := by
  have hη1 : ((1 : ℕ) : ℝ) < η := by simpa using hη
  set B : ℝ := latticeSeriesConst 1 (halfVec 1) η * kappaNorm η gaussian1D
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (B * Real.exp Real.pi))
  have hK_pos : 0 < (K : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hK)
  have hKB : B * Real.exp Real.pi < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
  let ε : ℝ := ((K : ℝ)⁻¹) ^ (4 : ℕ)
  have hε : 0 < ε := by positivity
  let z : ℍ := ⟨⟨1, ε⟩, hε⟩
  refine ⟨z, one_add_eps_I_mem_fundDomainInftyLiteral hε, ?_⟩
  rw [thetaMod_gaussian1D_one_add_eps_halfVec hε]
  have hε_rpow : ε ^ ((1 : ℝ) / 4) = (K : ℝ)⁻¹ := by
    dsimp only [ε]; rw [← Real.rpow_natCast (K : ℝ)⁻¹ 4, ← Real.rpow_mul (by positivity)]; norm_num
  have hsum_exp : Summable fun n : Fin 1 → ℤ ↦
      Real.exp (-Real.pi * (ε * ((n 0 : ℝ) - 1 / 2) ^ 2)) := by
    refine (summable_thetaMod_summand hη1
      (isRegularCutoff_gaussian1D (by linarith)) z 0 (0, halfVec 1)).norm.congr fun n ↦ ?_
    have hw0 : ((Real.sqrt z.im • (intVec n - halfVec 1)) 0) ^ 2 =
        ε * ((n 0 : ℝ) - 1 / 2) ^ 2 := by
      change ((Real.sqrt ε • (intVec n - halfVec 1)) 0) ^ 2 = _
      simp [mul_pow, Real.sq_sqrt hε.le]
    rw [norm_mul, norm_eChar, mul_one, phiTransform_zero, gaussian1D_def, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hw0]
  let S : Finset (Fin 1 → ℤ) := (Finset.range (K ^ 2)).map posIntSingletonEmb
  have hsum_ge : ((K ^ 2 : ℕ) : ℝ) * Real.exp (-Real.pi) ≤
      ∑' n : Fin 1 → ℤ, Real.exp (-Real.pi * (ε * ((n 0 : ℝ) - 1 / 2) ^ 2)) := by
    calc ((K ^ 2 : ℕ) : ℝ) * Real.exp (-Real.pi)
        = ∑ _n ∈ S, Real.exp (-Real.pi) := by simp [S]
      _ ≤ ∑ n ∈ S, Real.exp (-Real.pi * (ε * ((n 0 : ℝ) - 1 / 2) ^ 2)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
          have hj_leR : ((j : ℝ) + 1) ≤ ((K ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hn0 : (posIntSingletonEmb j 0 : ℝ) = (j : ℝ) + 1 := by
            change (((j : ℤ) + 1 : ℤ) : ℝ) = (j : ℝ) + 1; push_cast; rfl
          rw [hn0]
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hsq_le : ((j : ℝ) + 1 - 1 / 2) ^ 2 ≤ (K : ℝ) ^ 4 := by
            have hhi : (j : ℝ) + 1 - 1 / 2 ≤ (K : ℝ) ^ 2 := by push_cast at hj_leR; linarith
            calc ((j : ℝ) + 1 - 1 / 2) ^ 2
                ≤ ((K : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
              _ = (K : ℝ) ^ 4 := by ring
          have hprod_le : ε * ((j : ℝ) + 1 - 1 / 2) ^ 2 ≤ 1 := by
            dsimp only [ε]; rw [inv_pow]
            exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using hsq_le)
          exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      _ ≤ ∑' n : Fin 1 → ℤ, Real.exp (-Real.pi * (ε * ((n 0 : ℝ) - 1 / 2) ^ 2)) :=
          hsum_exp.sum_le_tsum S (fun _ _ ↦ (Real.exp_pos _).le)
  have hB_lt : B < (K : ℝ) * Real.exp (-Real.pi) := by
    have hm := mul_lt_mul_of_pos_right hKB (Real.exp_pos (-Real.pi))
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
  have hK_simp : (K : ℝ)⁻¹ * (((K ^ 2 : ℕ) : ℝ) * Real.exp (-Real.pi)) =
      (K : ℝ) * Real.exp (-Real.pi) := by push_cast; field_simp [hK_pos.ne']
  calc B < (K : ℝ) * Real.exp (-Real.pi) := hB_lt
    _ = ε ^ ((1 : ℝ) / 4) * (((K ^ 2 : ℕ) : ℝ) * Real.exp (-Real.pi)) := by rw [hε_rpow, hK_simp]
    _ ≤ ε ^ ((1 : ℝ) / 4) *
          ∑' n : Fin 1 → ℤ, Real.exp (-Real.pi * (ε * ((n 0 : ℝ) - 1 / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_ge (Real.rpow_nonneg hε.le _)

/-- Uniform bound on `thetaMod f z φ ξ` for points `(z, φ, ξ)` in the cusp-at-one region
`fundDomainOne k`. -/
theorem thetaMod_le_of_mem_fundDomainOne {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {z : ℍ} {φ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)}
    (hmem : (z, φ, ξ) ∈ fundDomainOne k) (hξ : 0 < distToInt (ξ.2 - ξ.1 + halfVec k)) :
    thetaMod f z φ ξ ≤ latticeSeriesConst k (ξ.2 - ξ.1 + halfVec k) η * kappaNorm η f := by
  let q := affineAct (rhoCuspOne k) (z, φ, ξ)
  have hinv := thetaMod_invariant_DeltaGroup hη hf (rhoCuspOne_mem_DeltaGroup k) z φ ξ
  have hsnd : q.2.2.2 = ξ.2 - ξ.1 + halfVec k := rhoCuspOne_vec_snd (z, φ, ξ)
  rw [← hinv, ← hsnd]
  exact thetaMod_le_of_im_ge_half hη hf (im_rhoCuspOne_ge_half_of_mem_fundDomainOne hmem)
    q.2.1 (hsnd.symm ▸ hξ)

/-! ### Section 3: Orbit Constant `M(k, m_k, η)` and Smooth Theta Sum Bounds -/

/-- The `Γ`-orbit supremum constant
`M = sup_{(ξ₁, ξ₂) ∈ Orb_Γ(α, β)} max(C(k, ξ₂, η), C(k, ξ₂ - ξ₁ + s, η))`. -/
noncomputable def orbitConst (k : ℕ) (α β : EuclideanSpace ℝ (Fin k)) (η : ℝ) : ℝ :=
  sSup ((fun ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
    max (latticeSeriesConst k ξ.2 η) (latticeSeriesConst k (ξ.2 - ξ.1 + halfVec k) η)) ''
    orbitGamma (α, β))

/-- Unfolding identity for `orbitConst`. -/
theorem orbitConst_def (k : ℕ) (α β : EuclideanSpace ℝ (Fin k)) (η : ℝ) :
    orbitConst k α β η =
      sSup ((fun ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        max (latticeSeriesConst k ξ.2 η) (latticeSeriesConst k (ξ.2 - ξ.1 + halfVec k) η)) ''
        orbitGamma (α, β)) := by rfl

private lemma orbit_pointwise_le_of_mFun_ge {k : ℕ} {η δ : ℝ} (hη : (k : ℝ) < η) (hδ : 0 < δ)
    {α β : EuclideanSpace ℝ (Fin k)} (hm : δ ≤ mFun α β)
    {ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} (hξ : ξ ∈ orbitGamma (α, β)) :
    max (latticeSeriesConst k ξ.2 η) (latticeSeriesConst k (ξ.2 - ξ.1 + halfVec k) η) ≤
      (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * (δ ^ (-η) + latticeTailBound k η) :=
  max_le
    (latticeSeriesConst_le_of_distToInt_ge hη hδ (hm.trans (mFun_le_distToInt_snd hξ)))
    (latticeSeriesConst_le_of_distToInt_ge hη hδ (hm.trans (mFun_le_distToInt_hat hξ)))

/-- The `Γ`-orbit image defining `orbitConst k α β η` is bounded above whenever `k < η` and
`0 < mFun α β`. -/
theorem orbitConst_bddAbove {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    {α β : EuclideanSpace ℝ (Fin k)} (hm : 0 < mFun α β) :
    BddAbove ((fun ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      max (latticeSeriesConst k ξ.2 η) (latticeSeriesConst k (ξ.2 - ξ.1 + halfVec k) η)) ''
      orbitGamma (α, β)) := by
  refine ⟨(2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((mFun α β) ^ (-η) + latticeTailBound k η), ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩; exact orbit_pointwise_le_of_mFun_ge hη hm le_rfl hξ

/-- `orbitConst k α β η` is always nonnegative. -/
theorem orbitConst_nonneg (k : ℕ) (α β : EuclideanSpace ℝ (Fin k)) (η : ℝ) :
    0 ≤ orbitConst k α β η := by
  rw [orbitConst_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ξ, _, rfl⟩; exact le_max_of_le_left (latticeSeriesConst_nonneg k ξ.2 η)

private lemma max_le_orbitConst_of_mem {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    {α β : EuclideanSpace ℝ (Fin k)} (hm : 0 < mFun α β)
    {ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} (hξ : ξ ∈ orbitGamma (α, β)) :
    max (latticeSeriesConst k ξ.2 η) (latticeSeriesConst k (ξ.2 - ξ.1 + halfVec k) η) ≤
      orbitConst k α β η := by
  rw [orbitConst_def]
  refine le_csSup
    ⟨(2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * ((mFun α β) ^ (-η) + latticeTailBound k η), ?_⟩
    (Set.mem_image_of_mem _ hξ)
  rintro _ ⟨ξ', hξ', rfl⟩; exact orbit_pointwise_le_of_mFun_ge hη hm le_rfl hξ'

/-- `orbitConst k α β η` is strictly positive whenever `k < η` and `0 < mFun α β`. -/
theorem orbitConst_pos {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    {α β : EuclideanSpace ℝ (Fin k)} (hm : 0 < mFun α β) :
    0 < orbitConst k α β η := by
  let p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) := (α, β)
  have hself : p ∈ orbitGamma (α, β) := self_mem_orbitGamma (α, β)
  exact lt_of_lt_of_le (latticeSeriesConst_pos hη (lt_of_lt_of_le hm (mFun_le_distToInt_snd hself)))
    ((le_max_left _ _).trans (max_le_orbitConst_of_mem hη hm hself))

/-- Explicit upper bound on `orbitConst k α β η` depending only on `k`, `η`, and a positive lower
bound `0 < δ ≤ mFun α β`. -/
theorem orbitConst_le_of_mFun_ge {k : ℕ} {η δ : ℝ} (hη : (k : ℝ) < η) (hδ : 0 < δ)
    {α β : EuclideanSpace ℝ (Fin k)} (hm : δ ≤ mFun α β) :
    orbitConst k α β η ≤
      (2 : ℝ) ^ ((2 * η - (k : ℝ)) / 4) * (δ ^ (-η) + latticeTailBound k η) := by
  rw [orbitConst_def]
  refine csSup_le ⟨_, (α, β), self_mem_orbitGamma (α, β), rfl⟩ ?_
  rintro _ ⟨ξ, hξ, rfl⟩; exact orbit_pointwise_le_of_mFun_ge hη hδ hm hξ

private lemma affineAct_vec_mem_orbitGamma {k : ℕ} {γ : AffineSL2 k} (hγ : γ ∈ GammaGroup k)
    (z : ℍ) (φ : ℝ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    (affineAct γ (z, φ, ξ)).2.2 ∈ orbitGamma ξ := by
  obtain ⟨M, m, n, hM, rfl⟩ := (mem_GammaGroup_iff γ).mp hγ
  exact mem_orbitGamma_iff.mpr ⟨M, hM, m, n, by simp [affineAct_vec]⟩

/-- Uniform bound `|Θ_f(z, φ; (α, β))| ≤ M(k, α, β, η) κ_η(f)` across all `z ∈ ℍ` and `φ ∈ ℝ`
whenever `k < η`, `f ∈ S_η(ℝ^k)`, and `0 < mFun α β`. -/
theorem thetaMod_le_orbitConst {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {α β : EuclideanSpace ℝ (Fin k)}
    (hm : 0 < mFun α β) (z : ℍ) (φ : ℝ) :
    thetaMod f z φ (α, β) ≤ orbitConst k α β η * kappaNorm η f := by
  obtain ⟨γ, hγ, m_ang, hmem⟩ := exists_gamma_smul_mem_fundDomainGammaClosed (z, φ, (α, β))
  let q := affineAct γ (z, φ, (α, β))
  let φ' : ℝ := q.2.1 + m_ang * (2 * Real.pi)
  have hξ_orb : q.2.2 ∈ orbitGamma (α, β) := affineAct_vec_mem_orbitGamma hγ z φ (α, β)
  rw [← thetaMod_invariant_GammaGroup hη hf hγ z φ (α, β),
    ← thetaMod_add_int_mul_two_pi f q.1 q.2.1 m_ang q.2.2]
  have hunion : (q.1, φ', q.2.2) ∈ fundDomainInfty k ∪ fundDomainOne k := by
    rwa [← fundDomainGammaClosed_eq_union k]
  have hsup := max_le_orbitConst_of_mem hη hm hξ_orb
  rcases hunion with hinfty | hone
  · exact (thetaMod_le_of_mem_fundDomainInfty hη hf hinfty
      (lt_of_lt_of_le hm (mFun_le_distToInt_snd hξ_orb))).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hsup) (kappaNorm_nonneg hf))
  · exact (thetaMod_le_of_mem_fundDomainOne hη hf hone
      (lt_of_lt_of_le hm (mFun_le_distToInt_hat hξ_orb))).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hsup) (kappaNorm_nonneg hf))

/-- Exact `N`-dependent smooth quadratic Weyl sum bound prior to replacing `‖β‖ / N` by `‖β‖`:
`‖S_N^f(x; α, β)‖ ≤ M 3^η (1 + ‖β‖² / N²)^{η/2} κ_η(f) N^{k/2}`. -/
theorem thetaSum_bound_of_mFun_pos_exact {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {α β : EuclideanSpace ℝ (Fin k)}
    (hm : 0 < mFun α (-β)) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x α β‖ ≤
      orbitConst k α (-β) η * (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) *
        kappaNorm η f * (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h_shift : HeisenbergRk k := ⟨0, (N : ℝ)⁻¹ • β, 0⟩
  let f_N : EuclideanSpace ℝ (Fin k) → ℂ := schrodingerOp h_shift f
  have hf_N : IsRegularCutoff η f_N :=
    isRegularCutoff_schrodingerOp hf (hf.integrable hη) (le_trans (Nat.cast_nonneg k) hη.le) h_shift
  have hrel := thetaMod_shift_eq_thetaSum f x N hN α β
  have hsum_eq : ‖thetaSum f N x α β‖ =
      thetaMod f_N (horocyclePoint x N hN) 0 (α, -β) * (N : ℝ) ^ ((k : ℝ) / 2) := by
    have hpow : (N : ℝ) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hNpos, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc ‖thetaSum f N x α β‖
        = ((N : ℝ) ^ ((k : ℝ) / 2) * (N : ℝ) ^ (-(k : ℝ) / 2)) * ‖thetaSum f N x α β‖ := by
            rw [hpow, one_mul]
      _ = ((N : ℝ) ^ (-(k : ℝ) / 2) * ‖thetaSum f N x α β‖) * (N : ℝ) ^ ((k : ℝ) / 2) := by ring
      _ = thetaMod f_N (horocyclePoint x N hN) 0 (α, -β) * (N : ℝ) ^ ((k : ℝ) / 2) := by rw [← hrel]
  have hkap_le : kappaNorm η f_N ≤
      (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f := by
    have hbd := kappaNorm_schrodingerOp_le_of_lt hf hη h_shift
    have hxi : 1 + ‖h_shift.xi₁‖ ^ 2 + ‖h_shift.xi₂‖ ^ 2 = 1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2 := by
      dsimp only [h_shift]
      rw [norm_zero, sq, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow, inv_pow, inv_mul_eq_div]
    rwa [hxi] at hbd
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
  calc thetaMod f_N (horocyclePoint x N hN) 0 (α, -β)
      ≤ orbitConst k α (-β) η * kappaNorm η f_N :=
        thetaMod_le_orbitConst hη hf_N hm (horocyclePoint x N hN) 0
    _ ≤ orbitConst k α (-β) η *
          ((3 : ℝ) ^ η * (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) * kappaNorm η f) :=
        mul_le_mul_of_nonneg_left hkap_le (orbitConst_nonneg k α (-β) η)
    _ = orbitConst k α (-β) η * (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) *
          kappaNorm η f := by ring

/-- Uniform `x`- and `N`-independent constant bound for smooth quadratic Weyl sums when
`0 < mFun α (-β)`:
`‖S_N^f(x; α, β)‖ ≤ M 3^η (1 + ‖β‖²)^{η/2} κ_η(f) N^{k/2}`. -/
theorem thetaSum_bound_of_mFun_pos {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {α β : EuclideanSpace ℝ (Fin k)}
    (hm : 0 < mFun α (-β)) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x α β‖ ≤
      orbitConst k α (-β) η * (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) *
        kappaNorm η f * (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have hdiv : ‖β‖ ^ 2 / (N : ℝ) ^ 2 ≤ ‖β‖ ^ 2 := div_le_self (sq_nonneg ‖β‖) hN1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrpow : (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η / 2) ≤ (1 + ‖β‖ ^ 2) ^ (η / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  refine (thetaSum_bound_of_mFun_pos_exact hη hf hm x hN).trans ?_
  have h0 : 0 ≤ orbitConst k α (-β) η * (3 : ℝ) ^ η :=
    mul_nonneg (orbitConst_nonneg k α (-β) η) (Real.rpow_nonneg (by norm_num) _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow h0) (kappaNorm_nonneg hf))
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- Optimized smooth quadratic Weyl sum bound taking the infimum of the implied constant over all
nested regularity exponents `η' ∈ (k, η]`. -/
theorem thetaSum_bound_inf_eta {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {α β : EuclideanSpace ℝ (Fin k)}
    (hm : 0 < mFun α (-β)) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖thetaSum f N x α β‖ ≤
      sInf ((fun η' : ℝ ↦
        orbitConst k α (-β) η' * (3 : ℝ) ^ η' * (1 + ‖β‖ ^ 2) ^ (η' / 2) * kappaNorm η' f) ''
        Set.Ioc (k : ℝ) η) * (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hNpos : 0 < (N : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  rw [← div_le_iff₀ hNpos]
  refine le_csInf ⟨_, η, ⟨hη, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨η', ⟨hη'_lt, hη'_le⟩, rfl⟩
  rw [div_le_iff₀ hNpos]
  exact thetaSum_bound_of_mFun_pos hη'_lt (hf.mono hη'_le) hm x hN

/-- Smooth quadratic Weyl sum bound for `‖β‖ ≤ N`, removing the explicit `(1 + ‖β‖²)^{η'/2}`
growth factor in favor of `2^{η'/2}`. -/
theorem thetaSum_bound_of_mFun_pos_large_N {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {α β : EuclideanSpace ℝ (Fin k)}
    (hm : 0 < mFun α (-β)) (x : ℝ) {N : ℕ} (hN : 0 < N) (hβN : ‖β‖ ≤ (N : ℝ)) :
    ‖thetaSum f N x α β‖ ≤
      sInf ((fun η' : ℝ ↦
        orbitConst k α (-β) η' * (3 : ℝ) ^ η' * (2 : ℝ) ^ (η' / 2) * kappaNorm η' f) ''
        Set.Ioc (k : ℝ) η) * (N : ℝ) ^ ((k : ℝ) / 2) := by
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNpos : 0 < (N : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hN_real_pos _
  have hdiv_le_one : ‖β‖ ^ 2 / (N : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg β) hβN 2)
  rw [← div_le_iff₀ hNpos]
  refine le_csInf ⟨_, η, ⟨hη, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨η', ⟨hη'_lt, hη'_le⟩, rfl⟩
  rw [div_le_iff₀ hNpos]
  have hf' : IsRegularCutoff η' f := hf.mono hη'_le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrpow : (1 + ‖β‖ ^ 2 / (N : ℝ) ^ 2) ^ (η' / 2) ≤ (2 : ℝ) ^ (η' / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  refine (thetaSum_bound_of_mFun_pos_exact hη'_lt hf' hm x hN).trans ?_
  have h0 : 0 ≤ orbitConst k α (-β) η' * (3 : ℝ) ^ η' :=
    mul_nonneg (orbitConst_nonneg k α (-β) η') (Real.rpow_nonneg (by norm_num) _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow h0) (kappaNorm_nonneg hf'))
    hNpos.le

/-- Existential form of the uniform `N^{k/2}` bound for smooth quadratic Weyl sums when `k < η`,
`f ∈ S_η(ℝ^k)`, and `0 < mFun α (-β)`. -/
theorem exists_thetaSum_bound_of_mFun_pos {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {α β : EuclideanSpace ℝ (Fin k)}
    (hm : 0 < mFun α (-β)) :
    ∃ C > 0, ∀ (x : ℝ) {N : ℕ}, 0 < N →
      ‖thetaSum f N x α β‖ ≤ C * (N : ℝ) ^ ((k : ℝ) / 2) := by
  let C₀ : ℝ := orbitConst k α (-β) η * (3 : ℝ) ^ η * (1 + ‖β‖ ^ 2) ^ (η / 2) * kappaNorm η f
  have hC₀_nonneg : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (orbitConst_nonneg k α (-β) η)
      (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by positivity) _))
      (kappaNorm_nonneg hf)
  refine ⟨C₀ + 1, by linarith, fun x {N} hN ↦ (thetaSum_bound_of_mFun_pos hη hf hm x hN).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-! ### Section 4: One-Dimensional Riemann Zeta Specialization -/

private lemma thetaMod_le_zeta_of_im_ge_half {η : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hη : 1 < η) (hf : IsRegularCutoff η f) {m : ℕ} (hm : 0 < m)
    {z : ℍ} (hy : (1 / 2 : ℝ) ≤ z.im) (φ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hdist : (1 : ℝ) / (2 * m) ≤ distToInt ξ.2) :
    thetaMod f z φ ξ ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) *
        (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) * kappaNorm η f := by
  have hξ2_eq : ξ.2 = WithLp.toLp 2 ![ξ.2 0] := by ext i; rw [Fin.eq_zero i]; simp
  have hstep1 := thetaMod_le_japanese_series (by simpa using hη : ((1 : ℕ) : ℝ) < η) hf z φ ξ
  simp only [Nat.cast_one] at hstep1
  refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (kappaNorm_nonneg hf))
  rw [hξ2_eq] at hdist ⊢
  exact oneDim_theta_series_le_zeta hη hy hm hdist

/-- Explicit one-dimensional bound on `thetaMod f z φ (![α], ![β])` in terms of the Riemann zeta
function whenever `1 / (2m) ≤ mFunOne α β` and `1 < η`. -/
theorem thetaMod_le_zeta_of_mFunOne_ge {η : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hη : 1 < η) (hf : IsRegularCutoff η f) {m : ℕ} (hm : 0 < m) {α β : ℝ}
    (hdist : (1 : ℝ) / (2 * m) ≤ mFunOne α β) (z : ℍ) (φ : ℝ) :
    thetaMod f z φ (WithLp.toLp 2 ![α], WithLp.toLp 2 ![β]) ≤
      (2 : ℝ) ^ ((2 * η - 1) / 4) *
        (2 * (m : ℝ) + 2 * (riemannZeta (η : ℂ)).re * ((2 : ℝ) ^ η - 1)) * kappaNorm η f := by
  have hη1 : ((1 : ℕ) : ℝ) < η := by simpa using hη
  let αv : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![α]
  let βv : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![β]
  have hm_ge : (1 : ℝ) / (2 * m) ≤ mFun αv βv := by rwa [← mFunOne_def]
  obtain ⟨γ, hγ, m_ang, hmem⟩ := exists_gamma_smul_mem_fundDomainGammaClosed (z, φ, (αv, βv))
  let q := affineAct γ (z, φ, (αv, βv))
  let φ' : ℝ := q.2.1 + m_ang * (2 * Real.pi)
  have hξ_orb : q.2.2 ∈ orbitGamma (αv, βv) := affineAct_vec_mem_orbitGamma hγ z φ (αv, βv)
  change thetaMod f z φ (αv, βv) ≤ _
  rw [← thetaMod_invariant_GammaGroup hη1 hf hγ z φ (αv, βv),
    ← thetaMod_add_int_mul_two_pi f q.1 q.2.1 m_ang q.2.2]
  have hunion : (q.1, φ', q.2.2) ∈ fundDomainInfty 1 ∪ fundDomainOne 1 := by
    rwa [← fundDomainGammaClosed_eq_union 1]
  rcases hunion with hinfty | hone
  · exact thetaMod_le_zeta_of_im_ge_half hη hf hm (im_ge_half_of_mem_fundDomainInfty hinfty) φ'
      (hm_ge.trans (mFun_le_distToInt_snd hξ_orb))
  · let r := affineAct (rhoCuspOne 1) (q.1, φ', q.2.2)
    have hsnd : r.2.2.2 = q.2.2.2 - q.2.2.1 + halfVec 1 := rhoCuspOne_vec_snd (q.1, φ', q.2.2)
    rw [← thetaMod_invariant_DeltaGroup hη1 hf (rhoCuspOne_mem_DeltaGroup 1) q.1 φ' q.2.2]
    exact thetaMod_le_zeta_of_im_ge_half hη hf hm
      (im_rhoCuspOne_ge_half_of_mem_fundDomainOne hone) r.2.1
      (hsnd.symm ▸ hm_ge.trans (mFun_le_distToInt_hat hξ_orb))

end Papers.arxiv_2306_11119
