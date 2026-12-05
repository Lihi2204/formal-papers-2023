module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gollapudi, Sepideh Mahabadi,
   Varun Sivashankar, "Composable Coresets for Determinant Maximization: Greedy is Almost
   Optimal", arXiv:2309.15286, https://arxiv.org/abs/2309.15286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15286.Defs
import Papers.arxiv_2309_15286.LocalOptimalityRefutation
import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.GramCauchySchwarz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Exponential Refutation of the Main Composable Coreset Bound (Theorem 4)

Constructs an explicit family of `m = k` finite point sets `P_1, ..., P_k ⊆ ℝ^{2k}` showing
that the greedy algorithm fails to provide a `k^{O(k)}`-composable coreset for determinant
maximization, and in particular refuting Theorem 4 (, `main.tex:196-201`)
unconditionally under standard Lean axioms.

## Construction overview

For each `r ∈ {0, ..., k - 1}` (representing dimension `r + 1`):
1. Build an `(r + 1)`-dimensional Kahan-type block with `c = 9/10`, `ε = 1/10`:
   lower-triangular greedy vectors `kahanVec (r + 1) j` (`j ≤ r`) and an unpicked vector
   `kahanExtra (r + 1)` whose component along the unit normal `n_r ⊥ span{v_1, ..., v_r}`
   exceeds that of `v_0` by the exponential factor `M_r = (9/10) · (19/10)^r`.
2. Rotate the block by a Householder linear isometry `householderEquiv` sending `n_r ↦ e_r`,
   embed into the first `r + 1` coordinates of `ℝ^{2k}`, scale by `kahanScale r` (chosen
   recursively so `kahanScale r = a_{r-1}`), and pad with `k - 1 - r` tiny orthogonal vectors
   of distinct strictly decreasing lengths along coordinates `k, ..., 2k - 1`.
3. Every `P_r` has a **strict unique** greedy sequence (zero ties, positive volume) picking the
   rotated Kahan basis plus padding vectors, never `u_r`.
4. Every vector in `⋃ r, greedy(P_r)` lies inside the coordinate box `|w_j| ≤ boxBound k j`,
   giving `maxDet k (⋃ r, greedy(P_r)) ≤ (4k)^k ∏ a_r²` via Cauchy–Binet and Hadamard.
5. Conversely, `[u_0; ...; u_{k-1}]` is lower-triangular in the first `k` coordinates with
   diagonal `M_r · a_r`, giving
   `maxDet k (⋃ r, P_r) ≥ (9/10)^{2(k-1)} · (19/10)^{k(k-1)} ∏ a_r²`.
6. Instantiating at `k = 30` yields an explicit refutation of Theorem 4's claimed bound
   `(2k(1 + √k))^{2k}`.

## Main results

- `greedy_composable_coreset_exponential_lower_bound`: for every `k ≥ 1`, explicit `P : Fin k →
  Finset (EuclideanSpace ℝ (Fin (2 * k)))` achieving the `2^{Ω(k²)}` distortion lower bound.
- `refute_main_composable_coreset_theorem`: unconditional `0`-sorry disproof of Theorem 4
  (, `main.tex:196-201`) at `k = 30`, `m = 30`, `d = 60`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_15286

/-! ### 1. Householder Reflection Linear Isometry -/

section Householder

private noncomputable def householderMap {r : ℕ} (w : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w
  map_add' x y := by
    rw [inner_add_right]
    have h : 2 * (⟪w, x⟫ + ⟪w, y⟫) / ‖w‖ ^ 2 =
        2 * ⟪w, x⟫ / ‖w‖ ^ 2 + 2 * ⟪w, y⟫ / ‖w‖ ^ 2 := by ring
    rw [h, add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
    congr 2
    ring

private lemma householderMap_apply {r : ℕ} (w x : EuclideanSpace ℝ (Fin r)) :
    householderMap w x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w :=
  rfl

private lemma householderMap_involutive {r : ℕ} {w : EuclideanSpace ℝ (Fin r)} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ (Fin r)) :
    householderMap w (householderMap w x) = x := by
  have hnw : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [householderMap_apply, householderMap_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hcoef : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
      -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by
    field_simp [hnw]
    ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma norm_householderMap {r : ℕ} {w : EuclideanSpace ℝ (Fin r)} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ (Fin r)) :
    ‖householderMap w x‖ = ‖x‖ := by
  have hnw : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsq : ‖householderMap w x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [householderMap_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm x w]
    field_simp [hnw]
    ring
  have h1 := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1

/-- Orthogonal Householder reflection on `ℝ^r` mapping unit vector `n` to unit vector `e`. -/
private noncomputable def householderEquiv {r : ℕ} (n e : EuclideanSpace ℝ (Fin r))
    (_hn : ‖n‖ = 1) (_he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
  if h : n = e then
    LinearIsometryEquiv.refl ℝ _
  else
    let w := n - e
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    { toLinearEquiv :=
        { toFun := householderMap w
          invFun := householderMap w
          map_add' := map_add (householderMap w)
          map_smul' := map_smul (householderMap w)
          left_inv := householderMap_involutive hw
          right_inv := householderMap_involutive hw }
      norm_map' := norm_householderMap hw }

private lemma householderEquiv_apply_self {r : ℕ} (n e : EuclideanSpace ℝ (Fin r))
    (hn : ‖n‖ = 1) (he : ‖e‖ = 1) :
    householderEquiv n e hn he n = e := by
  unfold householderEquiv
  split_ifs with h
  · simpa using h
  · change householderMap (n - e) n = e
    have hw : n - e ≠ 0 := sub_ne_zero.mpr h
    have hnw : ‖n - e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [householderMap_apply]
    have hinner : 2 * ⟪n - e, n⟫ = ‖n - e‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, hn, he,
        real_inner_comm e n]
      ring
    rw [hinner, div_self hnw, one_smul, sub_sub_cancel]

end Householder

/-! ### 2. Unrotated `r`-Dimensional Kahan Block -/

section KahanBlock

private noncomputable def kahanC : ℝ := 9 / 10
private noncomputable def kahanEps : ℝ := 1 / 10

private lemma kahanC_pos : 0 < kahanC := by unfold kahanC; norm_num
private lemma kahanEps_pos : 0 < kahanEps := by unfold kahanEps; norm_num
private lemma kahanEps_lt_one : kahanEps < 1 := by unfold kahanEps; norm_num

/-- Unrotated Kahan greedy basis vector `v_j ∈ ℝ^r` (`0 ≤ j < r`). -/
private noncomputable def kahanVec (r : ℕ) (j : Fin r) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun l : Fin r ↦
    if l.val < j.val then -kahanC * kahanEps ^ l.val
    else if l = j then kahanEps ^ j.val else 0)

/-- Unrotated Kahan unpicked vector `u ∈ ℝ^r`. -/
private noncomputable def kahanExtra (r : ℕ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun l : Fin r ↦ kahanC * kahanEps ^ l.val)

/-- Sequence `y_0 = 1`, `y_t = c (1 + c)^{t - 1}` for `t ≥ 1` solving `L y = e_0`. -/
private noncomputable def kahanY (t : ℕ) : ℝ :=
  if t = 0 then 1 else kahanC * (1 + kahanC) ^ (t - 1)

private lemma sum_kahanY (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Finset.range n, kahanY t = (1 + kahanC) ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [kahanY]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    have hm0 : m ≠ 0 := by omega
    simp only [kahanY, hm0, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : (1 + kahanC) ^ m = (1 + kahanC) ^ (m - 1) * (1 + kahanC) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpow]
    ring

/-- Unnormalized normal vector `n_raw ∈ ℝ^r` orthogonal to `kahanVec r 1, ..., kahanVec r (r-1)`. -/
private noncomputable def kahanRawNormal (r : ℕ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun t : Fin r ↦ kahanY t.val / kahanEps ^ t.val)

private lemma one_le_norm_kahanRawNormal (r : ℕ) (hr : 1 ≤ r) :
    1 ≤ ‖kahanRawNormal r‖ := by
  have h1 : (1 : ℝ) ^ 2 ≤ ‖kahanRawNormal r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun t : Fin r ↦ ‖kahanRawNormal r t‖ ^ 2)
      (fun t _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    have h0_val : ‖kahanRawNormal r ⟨0, hr⟩‖ ^ 2 = 1 := by simp [kahanRawNormal, kahanY]
    linarith
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at h2

private lemma norm_kahanRawNormal_pos (r : ℕ) (hr : 1 ≤ r) :
    0 < ‖kahanRawNormal r‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_kahanRawNormal r hr)

/-- Unit normal `n_r` to `span{v_1, ..., v_{r-1}}` in `ℝ^r`, and distance `δ_r = ‖n_raw‖⁻¹`. -/
private noncomputable def kahanUnitNormal (r : ℕ) : EuclideanSpace ℝ (Fin r) :=
  ‖kahanRawNormal r‖⁻¹ • kahanRawNormal r

private noncomputable def kahanDelta (r : ℕ) : ℝ :=
  ‖kahanRawNormal r‖⁻¹

private lemma norm_kahanUnitNormal (r : ℕ) (hr : 1 ≤ r) :
    ‖kahanUnitNormal r‖ = 1 := by
  have hpos := norm_kahanRawNormal_pos r hr
  rw [kahanUnitNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

private lemma kahanDelta_pos (r : ℕ) (hr : 1 ≤ r) : 0 < kahanDelta r :=
  inv_pos.mpr (norm_kahanRawNormal_pos r hr)

private lemma kahanDelta_le_one (r : ℕ) (hr : 1 ≤ r) : kahanDelta r ≤ 1 := by
  rw [kahanDelta, inv_le_one₀ (norm_kahanRawNormal_pos r hr)]
  exact one_le_norm_kahanRawNormal r hr

private lemma kahanDelta_one : kahanDelta 1 = 1 := by
  have hnorm : ‖kahanRawNormal 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [kahanRawNormal, kahanY]
  rw [kahanDelta, hnorm, inv_one]

private lemma inner_kahanRawNormal_vec_zero (r : ℕ) (hr : 1 ≤ r) :
    ⟪kahanRawNormal r, kahanVec r ⟨0, hr⟩⟫ = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp [kahanRawNormal, kahanVec, kahanY]
  · intro t _ ht
    simp [kahanVec, ht]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma inner_kahanRawNormal_vec_pos (r : ℕ) (j : Fin r) (hj : 1 ≤ j.val) :
    ⟪kahanRawNormal r, kahanVec r j⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  have hterm : ∀ t : Fin r,
      kahanVec r j t * kahanRawNormal r t =
        if t.val < j.val then -kahanC * kahanY t.val
        else if t = j then kahanY j.val else 0 := by
    intro t
    have hne : kahanEps ^ t.val ≠ 0 := pow_ne_zero _ kahanEps_pos.ne'
    simp only [kahanVec, kahanRawNormal, PiLp.toLp_apply]
    split_ifs with hlt heq
    · field_simp [hne]
    · subst heq; field_simp [hne]
    · ring
  simp_rw [hterm]
  have hsplit : (∑ t : Fin r,
      if t.val < j.val then -kahanC * kahanY t.val
      else if t = j then kahanY j.val else 0) =
      kahanY j.val + ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ t.val < j.val),
        (-kahanC * kahanY t.val) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hj_term : (if j.val < j.val then -kahanC * kahanY j.val
        else if j = j then kahanY j.val else 0) = kahanY j.val := by simp
    rw [hj_term]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
      (fun t : Fin r ↦ t.val < j.val)]
    have hzero : ∑ t ∈ (Finset.univ.erase j).filter (fun t : Fin r ↦ ¬ t.val < j.val),
        (if t.val < j.val then -kahanC * kahanY t.val
          else if t = j then kahanY j.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hne : t ≠ j := Finset.ne_of_mem_erase (Finset.mem_filter.mp ht).1
      have hnotlt : ¬ t.val < j.val := (Finset.mem_filter.mp ht).2
      simp [hnotlt, hne]
    rw [hzero, add_zero]
    have hfilt : (Finset.univ.erase j).filter (fun t : Fin r ↦ t.val < j.val) =
        Finset.univ.filter (fun t : Fin r ↦ t.val < j.val) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ (ne_of_lt h) (congrArg Fin.val heq), h⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt : t.val < j.val := (Finset.mem_filter.mp ht).2
    simp [hlt]
  rw [hsplit, ← Finset.mul_sum]
  have hsum_eq : ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ t.val < j.val), kahanY t.val =
      ∑ t ∈ Finset.range j.val, kahanY t := by
    refine Finset.sum_bij (fun t _ ↦ t.val) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb
      have hlt : b < j.val := Finset.mem_range.mp hb
      exact ⟨⟨b, lt_trans hlt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum_eq, sum_kahanY j.val hj]
  have hj0 : j.val ≠ 0 := by omega
  simp only [kahanY, hj0, ↓reduceIte]
  ring

private lemma inner_kahanRawNormal_extra (r : ℕ) (hr : 1 ≤ r) :
    ⟪kahanRawNormal r, kahanExtra r⟫ = kahanC * (1 + kahanC) ^ (r - 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  have hterm : ∀ t : Fin r,
      kahanExtra r t * kahanRawNormal r t = kahanC * kahanY t.val := by
    intro t
    have hne : kahanEps ^ t.val ≠ 0 := pow_ne_zero _ kahanEps_pos.ne'
    simp only [kahanExtra, kahanRawNormal, PiLp.toLp_apply]
    field_simp [hne]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ t : Fin r, kahanY t.val = ∑ t ∈ Finset.range r, kahanY t := by
    refine Finset.sum_bij (fun t _ ↦ t.val) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_range.mpr t.isLt
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum, sum_kahanY r hr]

private lemma inner_kahanUnitNormal_vec_zero (r : ℕ) (hr : 1 ≤ r) :
    ⟪kahanUnitNormal r, kahanVec r ⟨0, hr⟩⟫ = kahanDelta r := by
  rw [kahanUnitNormal, real_inner_smul_left, inner_kahanRawNormal_vec_zero r hr, mul_one,
    kahanDelta]

private lemma inner_kahanUnitNormal_vec_pos (r : ℕ) (j : Fin r) (hj : 1 ≤ j.val) :
    ⟪kahanUnitNormal r, kahanVec r j⟫ = 0 := by
  rw [kahanUnitNormal, real_inner_smul_left, inner_kahanRawNormal_vec_pos r j hj, mul_zero]

private lemma inner_kahanUnitNormal_extra (r : ℕ) (hr : 1 ≤ r) :
    ⟪kahanUnitNormal r, kahanExtra r⟫ = kahanC * (1 + kahanC) ^ (r - 1) * kahanDelta r := by
  rw [kahanUnitNormal, real_inner_smul_left, inner_kahanRawNormal_extra r hr, kahanDelta]
  ring

/-- Geometric tail bound: `c^2 + ∑_{s=1}^{m} (ε^2)^s < 1` for all `m : ℕ`. -/
private lemma kahan_geom_tail_lt_one (m : ℕ) :
    kahanC ^ 2 + ∑ s ∈ Finset.Ico 1 (m + 1), (kahanEps ^ 2) ^ s < 1 := by
  have hq : kahanEps ^ 2 = 1 / 100 := by unfold kahanEps; norm_num
  have hc : kahanC ^ 2 = 81 / 100 := by unfold kahanC; norm_num
  rw [hq, hc]
  have hsum_le : ∑ s ∈ Finset.Ico 1 (m + 1), (1 / 100 : ℝ) ^ s ≤ 1 / 99 := by
    have hge : ∑ s ∈ Finset.range (m + 1), (1 / 100 : ℝ) ^ s =
        1 + ∑ s ∈ Finset.Ico 1 (m + 1), (1 / 100 : ℝ) ^ s := by
      have hdisj : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdisj, Finset.sum_insert (by simp)]
      simp
    have hgeom : ∑ s ∈ Finset.range (m + 1), (1 / 100 : ℝ) ^ s =
        (1 - (1 / 100 : ℝ) ^ (m + 1)) / (99 / 100) := by
      rw [geom_sum_eq (by norm_num : (1 / 100 : ℝ) ≠ 1)]
      ring
    have hpos : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ (m + 1) := by positivity
    linarith
  linarith

/-- Key tail-sum strict inequality: for any `x : ℝ^r` with `|x l| ≤ c ε^l` and `|x t| ≤ ε^t`
for `l < t < r`, the squared distance to `coordPrefixSubspace r l` is strictly less than
`(ε^l)^2`. -/
private lemma kahan_tail_sq_lt {r l : ℕ} (hl : l < r) (x : EuclideanSpace ℝ (Fin r))
    (hhead : (x ⟨l, hl⟩) ^ 2 ≤ (kahanC * kahanEps ^ l) ^ 2)
    (htail : ∀ t : Fin r, l < t.val → (x t) ^ 2 ≤ (kahanEps ^ t.val) ^ 2) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val), (x t) ^ 2 < (kahanEps ^ l) ^ 2 := by
  let idx : Fin r := ⟨l, hl⟩
  have hidx_mem : idx ∈ Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ idx, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hidx_mem]
  have hrest : ∑ t ∈ (Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val)).erase idx, (x t) ^ 2 ≤
      (kahanEps ^ l) ^ 2 * ∑ s ∈ Finset.Ico 1 (r + 1), (kahanEps ^ 2) ^ s := by
    calc ∑ t ∈ (Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val)).erase idx, (x t) ^ 2
        ≤ ∑ t ∈ (Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val)).erase idx,
            (kahanEps ^ t.val) ^ 2 := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hne : t ≠ idx := Finset.ne_of_mem_erase ht
            have hge : l ≤ t.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2
            have hgt : l < t.val := by
              have : t.val ≠ l := fun h ↦ hne (Fin.ext h)
              omega
            exact htail t hgt
      _ = (kahanEps ^ l) ^ 2 *
            ∑ t ∈ (Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val)).erase idx,
              (kahanEps ^ 2) ^ (t.val - l) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hge : l ≤ t.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2
            have hpow : kahanEps ^ t.val = kahanEps ^ l * kahanEps ^ (t.val - l) := by
              rw [← pow_add, Nat.add_sub_of_le hge]
            rw [hpow, mul_pow]
            congr 1
            rw [← pow_mul, mul_comm (t.val - l) 2, pow_mul]
      _ ≤ (kahanEps ^ l) ^ 2 * ∑ s ∈ Finset.Ico 1 (r + 1), (kahanEps ^ 2) ^ s := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            let S := (Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val)).erase idx
            have hinj : Set.InjOn (fun t : Fin r ↦ t.val - l) (S : Set (Fin r)) := by
              intro a ha b hb hab
              dsimp only at hab
              have ha' : l ≤ a.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
              have hb' : l ≤ b.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
              exact Fin.ext (by omega)
            have hsub : S.image (fun t : Fin r ↦ t.val - l) ⊆ Finset.Ico 1 (r + 1) := by
              intro s hs
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
              have hne : t ≠ idx := Finset.ne_of_mem_erase ht
              have hge : l ≤ t.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2
              have hlt' : l < t.val := by
                have : t.val ≠ l := fun h ↦ hne (Fin.ext h)
                omega
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            calc ∑ t ∈ S, (kahanEps ^ 2) ^ (t.val - l)
                = ∑ s ∈ S.image (fun t : Fin r ↦ t.val - l), (kahanEps ^ 2) ^ s :=
                  (Finset.sum_image hinj).symm
              _ ≤ ∑ s ∈ Finset.Ico 1 (r + 1), (kahanEps ^ 2) ^ s :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ ↦ by positivity)
  have hpow_pos : 0 < (kahanEps ^ l) ^ 2 := sq_pos_of_pos (pow_pos kahanEps_pos l)
  have hgeom := kahan_geom_tail_lt_one r
  calc (x idx) ^ 2 + ∑ t ∈ (Finset.univ.filter (fun t : Fin r ↦ l ≤ t.val)).erase idx, (x t) ^ 2
      ≤ (kahanC * kahanEps ^ l) ^ 2 +
          (kahanEps ^ l) ^ 2 * ∑ s ∈ Finset.Ico 1 (r + 1), (kahanEps ^ 2) ^ s :=
        add_le_add hhead hrest
    _ = (kahanEps ^ l) ^ 2 * (kahanC ^ 2 + ∑ s ∈ Finset.Ico 1 (r + 1), (kahanEps ^ 2) ^ s) := by
        ring
    _ < (kahanEps ^ l) ^ 2 * 1 := mul_lt_mul_of_pos_left hgeom hpow_pos
    _ = (kahanEps ^ l) ^ 2 := mul_one _

private lemma norm_kahanVec_le_one (r : ℕ) (j : Fin r) : ‖kahanVec r j‖ ≤ 1 := by
  by_cases hj0 : j.val = 0
  · have hsq : ‖kahanVec r j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
      · simp [kahanVec, hj0]
      · intro t _ hne
        have hnotlt : ¬ t.val < j.val := by omega
        simp only [kahanVec, PiLp.toLp_apply, hnotlt, hne, ↓reduceIte, norm_zero, sq]
        ring
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h1 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h1
    exact h1.le
  · have h0lt : 0 < r := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hsq : ‖kahanVec r j‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hfilt : (Finset.univ : Finset (Fin r)) =
          Finset.univ.filter (fun t : Fin r ↦ 0 ≤ t.val) := by ext t; simp
      rw [hfilt]
      have hcast : ∀ t : Fin r, ‖kahanVec r j t‖ ^ 2 = (kahanVec r j t) ^ 2 := fun t ↦ by
        rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hcast]
      have hlt := kahan_tail_sq_lt h0lt (kahanVec r j)
        (by
          have h0j : (0 : ℕ) < j.val := by omega
          simp only [kahanVec, PiLp.toLp_apply, h0j, ↓reduceIte, pow_zero, mul_one]
          linarith [sq_nonneg kahanC])
        (by
          intro t _
          simp only [kahanVec, PiLp.toLp_apply]
          split_ifs with hlt' heq'
          · have hc1 : kahanC ^ 2 ≤ 1 := by unfold kahanC; norm_num
            have hpow0 : 0 ≤ (kahanEps ^ t.val) ^ 2 := sq_nonneg _
            nlinarith
          · subst heq'; exact le_rfl
          · rw [zero_pow (by norm_num)]; exact sq_nonneg _)
      simpa using hlt
    exact ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)).le

private lemma infDist_kahanVec_eq {r l : ℕ} (hl : l < r) :
    Metric.infDist (kahanVec r ⟨l, hl⟩)
        (coordPrefixSubspace r l : Set (EuclideanSpace ℝ (Fin r))) = kahanEps ^ l := by
  have hsq : Metric.infDist (kahanVec r ⟨l, hl⟩)
      (coordPrefixSubspace r l : Set (EuclideanSpace ℝ (Fin r))) ^ 2 = (kahanEps ^ l) ^ 2 := by
    rw [infDist_coordPrefixSubspace_sq, Finset.sum_eq_single ⟨l, hl⟩]
    · simp [kahanVec]
    · intro t ht hne
      have hnotlt : ¬ t.val < l := not_lt.mpr (Finset.mem_filter.mp ht).2
      simp [kahanVec, hnotlt, hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨l, hl⟩ : Fin r), le_rfl⟩) hnot
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_sq (pow_nonneg kahanEps_pos.le l)] at h1

private lemma infDist_kahanVec_lt_of_gt {r l : ℕ} (hl : l < r) (j : Fin r) (hlj : l < j.val) :
    Metric.infDist (kahanVec r j)
        (coordPrefixSubspace r l : Set (EuclideanSpace ℝ (Fin r))) < kahanEps ^ l := by
  have hsq : Metric.infDist (kahanVec r j)
      (coordPrefixSubspace r l : Set (EuclideanSpace ℝ (Fin r))) ^ 2 < (kahanEps ^ l) ^ 2 := by
    rw [infDist_coordPrefixSubspace_sq]
    refine kahan_tail_sq_lt hl (kahanVec r j) ?_ ?_
    · simp only [kahanVec, PiLp.toLp_apply, hlj, ↓reduceIte]; nlinarith
    · intro t _
      simp only [kahanVec, PiLp.toLp_apply]
      split_ifs with hlt' heq'
      · have hc1 : kahanC ^ 2 ≤ 1 := by unfold kahanC; norm_num
        have hpow0 : 0 ≤ (kahanEps ^ t.val) ^ 2 := sq_nonneg _
        nlinarith
      · subst heq'; exact le_rfl
      · rw [zero_pow (by norm_num)]; exact sq_nonneg _
  exact (sq_lt_sq₀ Metric.infDist_nonneg (pow_nonneg kahanEps_pos.le l)).mp hsq

private lemma infDist_kahanExtra_lt {r l : ℕ} (hl : l < r) :
    Metric.infDist (kahanExtra r)
        (coordPrefixSubspace r l : Set (EuclideanSpace ℝ (Fin r))) < kahanEps ^ l := by
  have hsq : Metric.infDist (kahanExtra r)
      (coordPrefixSubspace r l : Set (EuclideanSpace ℝ (Fin r))) ^ 2 < (kahanEps ^ l) ^ 2 := by
    rw [infDist_coordPrefixSubspace_sq]
    refine kahan_tail_sq_lt hl (kahanExtra r) ?_ ?_
    · simp only [kahanExtra, PiLp.toLp_apply]
      exact le_rfl
    · intro t _
      simp only [kahanExtra, PiLp.toLp_apply]
      have hc1 : kahanC ^ 2 ≤ 1 := by unfold kahanC; norm_num
      have hpow0 : 0 ≤ (kahanEps ^ t.val) ^ 2 := sq_nonneg _
      nlinarith
  exact (sq_lt_sq₀ Metric.infDist_nonneg (pow_nonneg kahanEps_pos.le l)).mp hsq

private lemma span_kahanVec_prefix {r l : ℕ} (hl : l ≤ r) :
    Submodule.span ℝ
        (Set.range (fun i : Fin l ↦ kahanVec r ⟨i.val, lt_of_lt_of_le i.isLt hl⟩)) =
      coordPrefixSubspace r l := by
  refine span_eq_coordPrefixSubspace_of_lowerTriangular hl _ ?_ ?_
  · intro i t hit
    have hnotlt : ¬ t.val < i.val := not_lt.mpr hit.le
    have hne : t ≠ ⟨i.val, lt_of_lt_of_le i.isLt hl⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [kahanVec, hnotlt, hne]
  · intro i
    simp [kahanVec, pow_ne_zero _ kahanEps_pos.ne']

end KahanBlock

/-! ### 3. Coordinate Embedding, Scales, and Rotated Coreset Instance -/

section CoresetConstruction

/-- Linear isometry embedding `ℝ^m` into the first `m` coordinates of `ℝ^d` (`m ≤ d`). -/
private noncomputable def embedPrefix {m d : ℕ} (hmd : m ≤ d) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap :=
    { toFun := fun x ↦
        WithLp.toLp 2 (fun t : Fin d ↦ if h : t.val < m then x ⟨t.val, h⟩ else 0)
      map_add' := fun x y ↦ by
        ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext t; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
  norm_map' := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun t : Fin d ↦ if h : t.val < m then x ⟨t.val, h⟩ else 0)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin d ↦ t.val < m)]
      have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin d ↦ ¬ t.val < m),
          ‖(WithLp.toLp 2 (fun t : Fin d ↦ if h : t.val < m then x ⟨t.val, h⟩ else 0)) t‖ ^ 2 =
          0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hnot : ¬ t.val < m := (Finset.mem_filter.mp ht).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _
        exact ⟨⟨b.val, lt_of_lt_of_le b.isLt hmd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
      · intro t ht; simp [(Finset.mem_filter.mp ht).2]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

private lemma embedPrefix_apply {m d : ℕ} (hmd : m ≤ d) (x : EuclideanSpace ℝ (Fin m))
    (t : Fin d) :
    embedPrefix hmd x t = if h : t.val < m then x ⟨t.val, h⟩ else 0 :=
  rfl

private lemma infDist_map_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗᵢ[ℝ] F) (U : Submodule ℝ E) [FiniteDimensional ℝ U] (x : E) :
    Metric.infDist (T x) (Submodule.map T.toLinearMap U : Set F) =
      Metric.infDist x (U : Set E) := by
  have hset : (Submodule.map T.toLinearMap U : Set F) = T '' (U : Set E) := by
    ext y; simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_image]; rfl
  rw [hset]
  apply le_antisymm
  · have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
    calc Metric.infDist (T x) (T '' (U : Set E))
        ≤ dist (T x) (T (U.starProjection x)) :=
          Metric.infDist_le_dist_of_mem ⟨U.starProjection x, U.starProjection_apply_mem x, rfl⟩
      _ = dist x (U.starProjection x) := T.dist_map x (U.starProjection x)
      _ = Metric.infDist x (U : Set E) := U.dist_starProjection_eq_infDist x
  · have hne : (T '' (U : Set E)).Nonempty := ⟨T 0, 0, U.zero_mem, rfl⟩
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [T.dist_map]
    exact Metric.infDist_le_dist_of_mem hu

private lemma infDist_smul_submodule {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (W : Submodule ℝ F) [FiniteDimensional ℝ W] {s : ℝ} (hs : 0 < s) (y : F) :
    Metric.infDist (s • y) (W : Set F) = s * Metric.infDist y (W : Set F) := by
  rw [infDist_submodule_eq_norm_sub_starProjection, infDist_submodule_eq_norm_sub_starProjection,
    map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]

private lemma infDist_eq_norm_of_mem_orthogonal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (W : Submodule ℝ F) [FiniteDimensional ℝ W] {y : F}
    (hy : y ∈ Wᗮ) : Metric.infDist y (W : Set F) = ‖y‖ := by
  rw [infDist_submodule_eq_norm_sub_starProjection,
    W.starProjection_apply_eq_zero_iff.mpr hy, sub_zero]

/-- Recursive scale `kahanScale 0 = 1`, `kahanScale (m + 1) = kahanScale m * kahanDelta (m + 1)`.
Thus `a_r := kahanScale r * kahanDelta (r + 1) = kahanScale (r + 1)`. -/
private noncomputable def kahanScale : ℕ → ℝ
  | 0 => 1
  | m + 1 => kahanScale m * kahanDelta (m + 1)

private lemma kahanScale_pos : ∀ m : ℕ, 0 < kahanScale m
  | 0 => by simp [kahanScale]
  | m + 1 => mul_pos (kahanScale_pos m) (kahanDelta_pos (m + 1) (Nat.succ_pos m))

private lemma kahanScale_antitone : Antitone kahanScale := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [kahanScale]
  exact mul_le_of_le_one_right (kahanScale_pos m).le (kahanDelta_le_one (m + 1) (Nat.succ_pos m))

/-- Padding scale `η_k = kahanScale k * ε^k / 2` and distinct decreasing padding lengths
`padLen k p = η_k * (1/2)^p`. -/
private noncomputable def kahanPadEta (k : ℕ) : ℝ :=
  kahanScale k * kahanEps ^ k * (1 / 2)

private noncomputable def padLen (k p : ℕ) : ℝ :=
  kahanPadEta k * (1 / 2 : ℝ) ^ p

private lemma kahanPadEta_pos (k : ℕ) : 0 < kahanPadEta k := by
  have := kahanScale_pos k; have := pow_pos kahanEps_pos k; unfold kahanPadEta; positivity

private lemma padLen_pos (k p : ℕ) : 0 < padLen k p := by
  have := kahanPadEta_pos k; unfold padLen; positivity

private lemma padLen_le_eta (k p : ℕ) : padLen k p ≤ kahanPadEta k := by
  have h1 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold padLen; nlinarith [kahanPadEta_pos k]

private lemma padLen_strictAnti (k : ℕ) : StrictAnti (padLen k) := fun _ _ hpq ↦
  mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hpq)
    (kahanPadEta_pos k)

private lemma kahanPadEta_lt_scale_eps {k r l : ℕ} (hr : r < k) (hl : l ≤ r) :
    kahanPadEta k < kahanScale r * kahanEps ^ l := by
  unfold kahanPadEta
  have hprod : kahanScale k * kahanEps ^ k ≤ kahanScale r * kahanEps ^ l :=
    mul_le_mul (kahanScale_antitone hr.le)
      (pow_le_pow_of_le_one kahanEps_pos.le kahanEps_lt_one.le (by omega))
      (pow_nonneg kahanEps_pos.le k) (kahanScale_pos r).le
  have hpos : 0 < kahanScale r * kahanEps ^ l :=
    mul_pos (kahanScale_pos r) (pow_pos kahanEps_pos l)
  linarith

/-- Coordinate-wise box bound for every vector in `⋃ r, greedy(P_r)`. -/
private noncomputable def boxBound (k : ℕ) (t : Fin (2 * k)) : ℝ :=
  if t.val < k then kahanScale (t.val + 1) else kahanPadEta k

private lemma boxBound_pos (k : ℕ) (t : Fin (2 * k)) : 0 < boxBound k t := by
  unfold boxBound; split_ifs; exacts [kahanScale_pos _, kahanPadEta_pos k]

private lemma boxBound_antitone (k : ℕ) : Antitone (boxBound k) := by
  intro t₁ t₂ hle
  unfold boxBound
  by_cases h1 : t₁.val < k <;> by_cases h2 : t₂.val < k <;> simp only [h1, h2, ↓reduceIte]
  · exact kahanScale_antitone (Nat.succ_le_succ hle)
  · have hsc : kahanScale k ≤ kahanScale (t₁.val + 1) := kahanScale_antitone h1
    have heps : kahanEps ^ k ≤ 1 := pow_le_one₀ kahanEps_pos.le kahanEps_lt_one.le
    unfold kahanPadEta
    have h1' : kahanScale k * kahanEps ^ k ≤ kahanScale k :=
      mul_le_of_le_one_right (kahanScale_pos k).le heps
    linarith [kahanScale_pos k]
  · exfalso; exact h1 (lt_of_le_of_lt (Fin.le_def.mp hle) h2)
  · exact le_rfl

/-- Householder rotation followed by prefix embedding into `ℝ^{2k}` for block `r : Fin k`. -/
private noncomputable def rotEmbed (k : ℕ) (r : Fin k) :
    EuclideanSpace ℝ (Fin (r.val + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * k)) :=
  (embedPrefix (show r.val + 1 ≤ 2 * k by omega)).comp
    (householderEquiv (kahanUnitNormal (r.val + 1))
      (EuclideanSpace.single ⟨r.val, Nat.lt_succ_self r.val⟩ (1 : ℝ))
      (norm_kahanUnitNormal (r.val + 1) (Nat.succ_pos r.val))
      (by simp [EuclideanSpace.single])).toLinearIsometry

private lemma rotEmbed_apply_last (k : ℕ) (r : Fin k)
    (v : EuclideanSpace ℝ (Fin (r.val + 1))) :
    rotEmbed k r v ⟨r.val, by omega⟩ = ⟪kahanUnitNormal (r.val + 1), v⟫ := by
  let eLast : EuclideanSpace ℝ (Fin (r.val + 1)) :=
    EuclideanSpace.single ⟨r.val, Nat.lt_succ_self r.val⟩ (1 : ℝ)
  let Q := householderEquiv (kahanUnitNormal (r.val + 1)) eLast
    (norm_kahanUnitNormal (r.val + 1) (Nat.succ_pos r.val))
    (by simp [eLast, EuclideanSpace.single])
  have h1 : rotEmbed k r v ⟨r.val, by omega⟩ = (Q v) ⟨r.val, Nat.lt_succ_self r.val⟩ := by
    simp [rotEmbed, embedPrefix_apply, Q, eLast]
  have h2 : (Q v) ⟨r.val, Nat.lt_succ_self r.val⟩ = ⟪eLast, Q v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [Finset.sum_eq_single ⟨r.val, Nat.lt_succ_self r.val⟩]
    · simp [eLast, EuclideanSpace.single]
    · intro t _ hne
      simp [eLast, EuclideanSpace.single, hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h3 : Q (kahanUnitNormal (r.val + 1)) = eLast :=
    householderEquiv_apply_self _ _ _ _
  rw [h1, h2, ← h3, Q.inner_map_map]

private lemma rotEmbed_apply_gt (k : ℕ) (r : Fin k)
    (v : EuclideanSpace ℝ (Fin (r.val + 1))) (t : Fin (2 * k)) (ht : r.val < t.val) :
    rotEmbed k r v t = 0 := by
  have hnot : ¬ t.val < r.val + 1 := by omega
  simp [rotEmbed, embedPrefix_apply, hnot]

/-- The `j`-th greedy vector in block `r` (`0 ≤ j < k`): rotated Kahan basis for `j ≤ r`,
orthogonal padding vector along coordinate `k + (j - (r + 1))` for `r < j < k`. -/
private noncomputable def gVec (k : ℕ) (r j : Fin k) : EuclideanSpace ℝ (Fin (2 * k)) :=
  if h : j.val ≤ r.val then
    kahanScale r.val • rotEmbed k r (kahanVec (r.val + 1) ⟨j.val, Nat.lt_succ_of_le h⟩)
  else
    padLen k (j.val - (r.val + 1)) •
      EuclideanSpace.single ⟨k + (j.val - (r.val + 1)), by omega⟩ (1 : ℝ)

/-- The `r`-th adversarial vector `u_r ∈ P_r`: `gVec k 0 0` for `r = 0`, and the rotated scaled
`kahanExtra (r + 1)` for `1 ≤ r < k`. -/
private noncomputable def uVec (k : ℕ) (r : Fin k) : EuclideanSpace ℝ (Fin (2 * k)) :=
  if r.val = 0 then
    gVec k r ⟨0, r.pos⟩
  else
    kahanScale r.val • rotEmbed k r (kahanExtra (r.val + 1))

/-- The `r`-th point set `P_r = {u_r} ∪ {gVec k r 0, ..., gVec k r (k - 1)}` (`r : Fin k`). -/
private noncomputable def coresetSet (k : ℕ) (r : Fin k) :
    Finset (EuclideanSpace ℝ (Fin (2 * k))) :=
  finsetInsert (uVec k r) (rangeFinset (gVec k r))

private lemma gVec_coord_bound (k : ℕ) (r j : Fin k) (t : Fin (2 * k)) :
    |gVec k r j t| ≤ boxBound k t := by
  unfold gVec
  split_ifs with hjr
  · by_cases htgt : r.val < t.val
    · simp only [PiLp.smul_apply, smul_eq_mul, rotEmbed_apply_gt k r _ t htgt, mul_zero, abs_zero]
      exact (boxBound_pos k t).le
    · by_cases hteq : t.val = r.val
      · have hr2k : r.val < 2 * k := by omega
        have ht_fin : t = ⟨r.val, hr2k⟩ := Fin.ext hteq
        rw [ht_fin]
        simp only [PiLp.smul_apply, smul_eq_mul, rotEmbed_apply_last]
        have hbox : boxBound k ⟨r.val, hr2k⟩ = kahanScale (r.val + 1) := by
          simp [boxBound, r.isLt]
        rw [hbox, kahanScale]
        by_cases hj0 : j.val = 0
        · have hj_fin : (⟨j.val, Nat.lt_succ_of_le hjr⟩ : Fin (r.val + 1)) =
              ⟨0, Nat.succ_pos r.val⟩ := Fin.ext hj0
          rw [hj_fin, inner_kahanUnitNormal_vec_zero (r.val + 1) (Nat.succ_pos r.val),
            abs_of_pos (mul_pos (kahanScale_pos r.val) (kahanDelta_pos _ (Nat.succ_pos r.val)))]
        · rw [inner_kahanUnitNormal_vec_pos (r.val + 1) _ (by dsimp; omega), mul_zero, abs_zero]
          exact mul_nonneg (kahanScale_pos r.val).le
            (kahanDelta_pos _ (Nat.succ_pos r.val)).le
      · have htlt : t.val < r.val := by omega
        have hbox : boxBound k t = kahanScale (t.val + 1) := by
          simp [boxBound, lt_trans htlt r.isLt]
        rw [hbox]
        have h1 : |(kahanScale r.val •
            rotEmbed k r (kahanVec (r.val + 1) ⟨j.val, Nat.lt_succ_of_le hjr⟩)) t| ≤
            ‖kahanScale r.val •
              rotEmbed k r (kahanVec (r.val + 1) ⟨j.val, Nat.lt_succ_of_le hjr⟩)‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ t
        have h2 : ‖kahanScale r.val •
            rotEmbed k r (kahanVec (r.val + 1) ⟨j.val, Nat.lt_succ_of_le hjr⟩)‖ ≤
            kahanScale r.val := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (kahanScale_pos r.val),
            (rotEmbed k r).norm_map]
          exact mul_le_of_le_one_right (kahanScale_pos r.val).le
            (norm_kahanVec_le_one (r.val + 1) _)
        exact le_trans (le_trans h1 h2) (kahanScale_antitone htlt)
  · by_cases hteq : t = ⟨k + (j.val - (r.val + 1)), by omega⟩
    · rw [hteq]
      have hval : (padLen k (j.val - (r.val + 1)) •
          EuclideanSpace.single (⟨k + (j.val - (r.val + 1)), by omega⟩ : Fin (2 * k)) (1 : ℝ))
            ⟨k + (j.val - (r.val + 1)), by omega⟩ = padLen k (j.val - (r.val + 1)) := by
        simp [EuclideanSpace.single]
      rw [hval, abs_of_pos (padLen_pos k _)]
      have hnotlt : ¬ (k + (j.val - (r.val + 1))) < k := by omega
      simp only [boxBound, hnotlt, ↓reduceIte]
      exact padLen_le_eta k _
    · have hval : (padLen k (j.val - (r.val + 1)) •
          EuclideanSpace.single (⟨k + (j.val - (r.val + 1)), by omega⟩ : Fin (2 * k)) (1 : ℝ))
            t = 0 := by
        simp [EuclideanSpace.single, hteq]
      rw [hval, abs_zero]
      exact (boxBound_pos k t).le

private lemma uVec_apply_gt (k : ℕ) (r : Fin k) (t : Fin (2 * k)) (ht : r.val < t.val) :
    uVec k r t = 0 := by
  unfold uVec
  split_ifs with hr0
  · simp only [gVec, Nat.zero_le, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
    rw [rotEmbed_apply_gt k r _ t ht, mul_zero]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [rotEmbed_apply_gt k r _ t ht, mul_zero]

private lemma uVec_apply_diag (k : ℕ) (r : Fin k) :
    uVec k r ⟨r.val, by omega⟩ =
      (if r.val = 0 then (1 : ℝ) else kahanC * (1 + kahanC) ^ r.val) *
        kahanScale (r.val + 1) := by
  unfold uVec
  split_ifs with hr0
  · simp only [gVec, Nat.zero_le, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul,
      rotEmbed_apply_last, one_mul, kahanScale]
    rw [inner_kahanUnitNormal_vec_zero (r.val + 1) (Nat.succ_pos r.val)]
  · simp only [PiLp.smul_apply, smul_eq_mul, rotEmbed_apply_last, kahanScale]
    rw [inner_kahanUnitNormal_extra (r.val + 1) (Nat.succ_pos r.val), Nat.add_sub_cancel]
    ring

end CoresetConstruction

/-! ### 4. Strict Greedy Verification, Upper Bound, and Lower Bound -/

section GreedyAndDetBounds

/-- Helper: scaling a linearly mapped span by a nonzero scalar preserves the span. -/
private lemma span_smul_map_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ} (T : E →ₗᵢ[ℝ] F) {s : ℝ}
    (hs : s ≠ 0) (v : Fin m → E) :
    Submodule.span ℝ (Set.range (fun i : Fin m ↦ s • T (v i))) =
      Submodule.map T.toLinearMap (Submodule.span ℝ (Set.range v)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨s • v i, Submodule.smul_mem _ s (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    simp
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have h1 : T (v i) = s⁻¹ • (s • T (v i)) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [show T.toLinearMap (v i) = s⁻¹ • (s • T (v i)) from h1]
    exact Submodule.smul_mem _ s⁻¹ (Submodule.subset_span ⟨i, rfl⟩)

/-- Bridge between `Submodule.span ℝ (prefixFinset v l)` and `prefixSpan v l.val`. -/
private lemma span_prefixFinset_eq_prefixSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (v : Fin k → E) (l : Fin k) :
    Submodule.span ℝ (prefixFinset v l : Set E) = prefixSpan v l.val := by
  rw [prefixSpan_eq_span]
  congr 1
  ext x
  simp only [Finset.mem_coe, mem_prefixFinset_iff, Set.mem_range]
  constructor
  · rintro ⟨j, hjl, rfl⟩
    exact ⟨⟨j.val, lt_min (Fin.lt_def.mp hjl) j.isLt⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    have hjl : j.val < l.val := lt_of_lt_of_le j.isLt (min_le_left _ _)
    exact ⟨⟨j.val, lt_trans hjl l.isLt⟩, Fin.lt_def.mpr hjl, rfl⟩

/-- For `l ≤ r`, `prefixSpan (gVec k r) l` equals the rotated-embedded `coordPrefixSubspace`. -/
private lemma prefixSpan_gVec_of_le (k : ℕ) (r l : Fin k) (hlr : l.val ≤ r.val) :
    prefixSpan (gVec k r) l =
      Submodule.map (rotEmbed k r).toLinearMap (coordPrefixSubspace (r.val + 1) l.val) := by
  have hrange : (Set.range fun j : Fin (min l.val k) ↦
        gVec k r ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩) =
      Set.range (fun i : Fin l.val ↦
        kahanScale r.val • rotEmbed k r (kahanVec (r.val + 1) ⟨i.val, by omega⟩)) := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      have hjl : j.val < l.val := lt_of_lt_of_le j.isLt (min_le_left _ _)
      have hjr : j.val ≤ r.val := le_trans hjl.le hlr
      exact ⟨⟨j.val, hjl⟩, by simp [gVec, hjr]⟩
    · rintro ⟨i, rfl⟩
      have hir : i.val ≤ r.val := le_trans i.isLt.le hlr
      exact ⟨⟨i.val, lt_min i.isLt (lt_trans i.isLt l.isLt)⟩, by simp [gVec, hir]⟩
  rw [prefixSpan_eq_span, hrange,
    span_smul_map_eq (rotEmbed k r) (kahanScale_pos r.val).ne',
    span_kahanVec_prefix (Nat.le_succ_of_le hlr)]

/-- For `r < l`, `uVec k r` lies inside `prefixSpan (gVec k r) l`. -/
private lemma uVec_mem_prefixSpan_of_gt (k : ℕ) (r l : Fin k) (hrl : r.val < l.val) :
    uVec k r ∈ prefixSpan (gVec k r) l := by
  have hsub : Submodule.map (rotEmbed k r).toLinearMap
      (coordPrefixSubspace (r.val + 1) (r.val + 1)) ≤ prefixSpan (gVec k r) l := by
    rw [← span_kahanVec_prefix le_rfl,
      ← span_smul_map_eq (rotEmbed k r) (kahanScale_pos r.val).ne',
      prefixSpan_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hir : i.val ≤ r.val := Nat.lt_succ_iff.mp i.isLt
    have himin : i.val < min l.val k := lt_min (lt_of_le_of_lt hir hrl) (lt_of_le_of_lt hir r.isLt)
    refine Submodule.subset_span ⟨⟨i.val, himin⟩, ?_⟩
    simp [gVec, hir]
  apply hsub
  unfold uVec
  split_ifs with hr0
  · refine ⟨kahanScale r.val • kahanVec (r.val + 1) ⟨0, Nat.succ_pos r.val⟩, ?_, ?_⟩
    · exact mem_coordPrefixSubspace_iff.mpr fun t ht ↦ by omega
    · simp [gVec]
  · refine ⟨kahanScale r.val • kahanExtra (r.val + 1), ?_, ?_⟩
    · exact mem_coordPrefixSubspace_iff.mpr fun t ht ↦ by omega
    · simp

/-- For `r < l ≤ j`, the padding vector `gVec k r j` is orthogonal to `prefixSpan (gVec k r) l`. -/
private lemma gVec_mem_orthogonal_prefixSpan (k : ℕ) (r l j : Fin k)
    (hrl : r.val < l.val) (hlj : l.val ≤ j.val) :
    gVec k r j ∈ (prefixSpan (gVec k r) l)ᗮ := by
  rw [prefixSpan_eq_span, Submodule.mem_orthogonal']
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hi_lt : i.val < l.val := lt_of_lt_of_le i.isLt (min_le_left _ _)
    have hnotjr : ¬ j.val ≤ r.val := by omega
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hgj : gVec k r j t =
        if t = ⟨k + (j.val - (r.val + 1)), by omega⟩ then
          padLen k (j.val - (r.val + 1)) else 0 := by
      simp only [gVec, hnotjr, ↓reduceDIte]
      by_cases ht : t = ⟨k + (j.val - (r.val + 1)), by omega⟩
      · rw [ht]; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, ht]
    rw [hgj]
    split_ifs with ht
    · subst ht
      have hgi0 : gVec k r ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
          ⟨k + (j.val - (r.val + 1)), by omega⟩ = 0 := by
        unfold gVec
        split_ifs with hir
        · simp only [PiLp.smul_apply, smul_eq_mul]
          rw [rotEmbed_apply_gt k r _ _ (by dsimp; omega), mul_zero]
        · have hne : (⟨k + (j.val - (r.val + 1)), by omega⟩ : Fin (2 * k)) ≠
              ⟨k + (i.val - (r.val + 1)), by omega⟩ := by
            intro heq; have hval := congrArg Fin.val heq; dsimp at hval hir; omega
          simp [EuclideanSpace.single, hne]
      rw [hgi0, zero_mul]
    · simp
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- Exact distance from `gVec k r l` to `prefixSpan (gVec k r) l`, which is strictly positive. -/
private lemma infDist_gVec_prefixSpan (k : ℕ) (r l : Fin k) :
    Metric.infDist (gVec k r l) (prefixSpan (gVec k r) l : Set (EuclideanSpace ℝ (Fin (2 * k)))) =
      if l.val ≤ r.val then kahanScale r.val * kahanEps ^ l.val
      else padLen k (l.val - (r.val + 1)) := by
  split_ifs with hlr
  · rw [prefixSpan_gVec_of_le k r l hlr]
    simp only [gVec, hlr, ↓reduceDIte]
    rw [infDist_smul_submodule _ (kahanScale_pos r.val),
      infDist_map_linearIsometry (rotEmbed k r),
      infDist_kahanVec_eq (Nat.lt_succ_of_le hlr)]
  · have hrl : r.val < l.val := not_le.mp hlr
    rw [infDist_eq_norm_of_mem_orthogonal _ (gVec_mem_orthogonal_prefixSpan k r l l hrl le_rfl)]
    simp only [gVec, hlr, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
      abs_of_pos (padLen_pos k _), EuclideanSpace.single]
    simp

private lemma infDist_gVec_prefixSpan_pos (k : ℕ) (r l : Fin k) :
    0 < Metric.infDist (gVec k r l)
      (prefixSpan (gVec k r) l : Set (EuclideanSpace ℝ (Fin (2 * k)))) := by
  rw [infDist_gVec_prefixSpan]
  split_ifs
  · exact mul_pos (kahanScale_pos r.val) (pow_pos kahanEps_pos l.val)
  · exact padLen_pos k _

private lemma gVec_injective (k : ℕ) (r : Fin k) : Function.Injective (gVec k r) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : gVec k r j ∈ prefixSpan (gVec k r) j := by
      rw [← hij, ← span_prefixFinset_eq_prefixSpan]
      exact Submodule.subset_span (Finset.mem_coe.mpr (mem_prefixFinset_iff.mpr ⟨i, hlt, rfl⟩))
    linarith [Metric.infDist_zero_of_mem hmem, infDist_gVec_prefixSpan_pos k r j]
  · have hmem : gVec k r i ∈ prefixSpan (gVec k r) i := by
      rw [hij, ← span_prefixFinset_eq_prefixSpan]
      exact Submodule.subset_span (Finset.mem_coe.mpr (mem_prefixFinset_iff.mpr ⟨j, hgt, rfl⟩))
    linarith [Metric.infDist_zero_of_mem hmem, infDist_gVec_prefixSpan_pos k r i]

private lemma finsetVol_prefixFinset_gVec_pos (k : ℕ) (r l : Fin k) :
    0 < finsetVol (prefixFinset (gVec k r) l) := by
  have haux : ∀ m : ℕ, (hm : m ≤ k) →
      0 < finsetVol (rangeFinset (fun i : Fin m ↦ gVec k r ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hempty : rangeFinset (fun i : Fin 0 ↦ gVec k r ⟨i.val, by omega⟩) = ∅ := by
        ext x; simp [mem_rangeFinset_iff]
      rw [hempty, finsetVol_empty]; norm_num
    | succ m ih =>
      intro hm
      let lm : Fin k := ⟨m, hm⟩
      have hset : rangeFinset (fun i : Fin (m + 1) ↦ gVec k r ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
          finsetInsert (gVec k r lm) (prefixFinset (gVec k r) lm) := by
        ext x
        simp only [mem_rangeFinset_iff, mem_finsetInsert, mem_prefixFinset_iff]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases him : i.val = m
          · left; exact congrArg (gVec k r) (Fin.ext him)
          · right
            have hilt : i.val < m := by omega
            exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩, Fin.lt_def.mpr hilt, rfl⟩
        · rintro (rfl | ⟨j, hjl, rfl⟩)
          · exact ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
          · exact ⟨⟨j.val, Nat.lt_succ_of_lt (Fin.lt_def.mp hjl)⟩, rfl⟩
      have hpref_eq : prefixFinset (gVec k r) lm =
          rangeFinset (fun i : Fin m ↦
            gVec k r ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩) := by
        ext x
        simp only [mem_prefixFinset_iff, mem_rangeFinset_iff]
        exact ⟨fun ⟨j, hjl, h⟩ ↦ ⟨⟨j.val, Fin.lt_def.mp hjl⟩, h⟩,
          fun ⟨i, h⟩ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩, i.isLt, h⟩⟩
      rw [hset, finsetVol_finsetInsert _ (not_mem_prefixFinset (gVec_injective k r) lm),
        span_prefixFinset_eq_prefixSpan]
      exact mul_pos (infDist_gVec_prefixSpan_pos k r lm) (hpref_eq ▸ ih (Nat.le_of_succ_le hm))
  have hpref_eq : prefixFinset (gVec k r) l =
      rangeFinset (fun i : Fin l.val ↦ gVec k r ⟨i.val, lt_trans i.isLt l.isLt⟩) := by
    ext x; simp only [mem_prefixFinset_iff, mem_rangeFinset_iff]
    exact ⟨fun ⟨j, hjl, h⟩ ↦ ⟨⟨j.val, Fin.lt_def.mp hjl⟩, h⟩,
      fun ⟨i, h⟩ ↦ ⟨⟨i.val, lt_trans i.isLt l.isLt⟩, i.isLt, h⟩⟩
  rw [hpref_eq]
  exact haux l.val l.isLt.le

private lemma finsetVol_rangeFinset_gVec_pos (k : ℕ) (hk : 1 ≤ k) (r : Fin k) :
    0 < finsetVol (rangeFinset (gVec k r)) := by
  let lastK : Fin k := ⟨k - 1, by omega⟩
  have hset : rangeFinset (gVec k r) =
      finsetInsert (gVec k r lastK) (prefixFinset (gVec k r) lastK) := by
    ext x
    simp only [mem_rangeFinset_iff, mem_finsetInsert, mem_prefixFinset_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hjeq : j = lastK
      · left; exact congrArg (gVec k r) hjeq
      · right
        have hjlt : j.val < k - 1 := by
          have := j.isLt; have : j.val ≠ k - 1 := fun h ↦ hjeq (Fin.ext h); omega
        exact ⟨j, Fin.lt_def.mpr hjlt, rfl⟩
    · rintro (rfl | ⟨j, _, rfl⟩)
      · exact ⟨lastK, rfl⟩
      · exact ⟨j, rfl⟩
  rw [hset, finsetVol_finsetInsert _ (not_mem_prefixFinset (gVec_injective k r) lastK),
    span_prefixFinset_eq_prefixSpan]
  exact mul_pos (infDist_gVec_prefixSpan_pos k r lastK) (finsetVol_prefixFinset_gVec_pos k r lastK)

/-- `gVec k r` is the strict unique greedy sequence on `coresetSet k r` for every `r : Fin k`. -/
private lemma isStrictGreedySeq_gVec (k : ℕ) (r : Fin k) :
    IsStrictGreedySeq (coresetSet k r) (gVec k r) := by
  rw [isStrictGreedySeq_iff]
  refine ⟨fun i ↦ mem_finsetInsert.mpr (Or.inr (mem_rangeFinset_iff.mpr ⟨i, rfl⟩)),
    gVec_injective k r, ?_⟩
  intro l p hpP hpnot hpne
  rw [finsetVol_finsetInsert _ hpnot,
    finsetVol_finsetInsert _ (not_mem_prefixFinset (gVec_injective k r) l)]
  refine mul_lt_mul_of_pos_right ?_ (finsetVol_prefixFinset_gVec_pos k r l)
  rw [span_prefixFinset_eq_prefixSpan, infDist_gVec_prefixSpan]
  rcases mem_finsetInsert.mp hpP with rfl | hpr
  · -- Case `p = uVec k r`
    split_ifs with hlr
    · by_cases hr0 : r.val = 0
      · exfalso
        have hl0 : l = ⟨0, r.pos⟩ := Fin.ext (by dsimp; omega)
        subst hl0
        exact hpne (by simp [uVec, hr0])
      · rw [prefixSpan_gVec_of_le k r l hlr]
        simp only [uVec, hr0, ↓reduceIte]
        rw [infDist_smul_submodule _ (kahanScale_pos r.val),
          infDist_map_linearIsometry (rotEmbed k r)]
        exact mul_lt_mul_of_pos_left (infDist_kahanExtra_lt (Nat.lt_succ_of_le hlr))
          (kahanScale_pos r.val)
    · have hrl : r.val < l.val := not_le.mp hlr
      rw [Metric.infDist_zero_of_mem (uVec_mem_prefixSpan_of_gt k r l hrl)]
      exact padLen_pos k _
  · -- Case `p = gVec k r j`
    obtain ⟨j, rfl⟩ := mem_rangeFinset_iff.mp hpr
    have hlj : l.val < j.val := by
      by_contra hnot
      have hjle : j.val ≤ l.val := not_lt.mp hnot
      by_cases hjeq : j = l
      · exact hpne (congrArg (gVec k r) hjeq)
      · have hjl : j < l := Fin.lt_def.mpr (by
          have : j.val ≠ l.val := fun h ↦ hjeq (Fin.ext h); omega)
        exact hpnot (mem_prefixFinset_iff.mpr ⟨j, hjl, rfl⟩)
    split_ifs with hlr
    · by_cases hjr : j.val ≤ r.val
      · rw [prefixSpan_gVec_of_le k r l hlr]
        simp only [gVec, hjr, ↓reduceDIte]
        rw [infDist_smul_submodule _ (kahanScale_pos r.val),
          infDist_map_linearIsometry (rotEmbed k r)]
        exact mul_lt_mul_of_pos_left
          (infDist_kahanVec_lt_of_gt (Nat.lt_succ_of_le hlr) _ hlj) (kahanScale_pos r.val)
      · calc Metric.infDist (gVec k r j)
              (prefixSpan (gVec k r) l : Set (EuclideanSpace ℝ (Fin (2 * k))))
            ≤ dist (gVec k r j) 0 :=
              Metric.infDist_le_dist_of_mem (prefixSpan (gVec k r) l).zero_mem
          _ = ‖gVec k r j‖ := dist_zero_right _
          _ = padLen k (j.val - (r.val + 1)) := by
              simp only [gVec, hjr, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
                abs_of_pos (padLen_pos k _), EuclideanSpace.single]
              simp
          _ ≤ kahanPadEta k := padLen_le_eta k _
          _ < kahanScale r.val * kahanEps ^ l.val := kahanPadEta_lt_scale_eps r.isLt hlr
    · have hrl : r.val < l.val := not_le.mp hlr
      have hnotjr : ¬ j.val ≤ r.val := by omega
      rw [infDist_eq_norm_of_mem_orthogonal _ (gVec_mem_orthogonal_prefixSpan k r l j hrl hlj.le)]
      have hnorm : ‖gVec k r j‖ = padLen k (j.val - (r.val + 1)) := by
        simp only [gVec, hnotjr, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
          abs_of_pos (padLen_pos k _), EuclideanSpace.single]
        simp
      rw [hnorm]
      exact padLen_strictAnti k (by omega)

/-- Any strictly monotone embedding `e : Fin k ↪o Fin n` satisfies `l ≤ e l`. -/
private lemma orderEmb_id_le {k n : ℕ} (e : Fin k ↪o Fin n) (l : Fin k) :
    l.val ≤ (e l).val := by
  have haux : ∀ m : ℕ, (hm : m < k) → m ≤ (e ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : (e ⟨m, Nat.lt_of_succ_lt hm⟩).val < (e ⟨m + 1, hm⟩).val :=
        Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m)))
      have hih := ih (Nat.lt_of_succ_lt hm)
      omega
  exact haux l.val l.isLt

/-- Number of strictly increasing maps `Fin k ↪o Fin (2 * k)` is at most `4 ^ k`. -/
private lemma card_orderEmb_le_four_pow (k : ℕ) :
    Fintype.card (Fin k ↪o Fin (2 * k)) ≤ 4 ^ k := by
  let φ : (Fin k ↪o Fin (2 * k)) → Finset (Fin (2 * k)) := fun e ↦ Finset.univ.image e
  have hφ : Function.Injective φ := by
    intro e₁ e₂ heq
    change Finset.univ.image e₁ = Finset.univ.image e₂ at heq
    have hval : ∀ m : ℕ, (hm : m < k) → e₁ ⟨m, hm⟩ = e₂ ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hmem1 : e₁ ⟨m, hm⟩ ∈ Finset.univ.image e₂ := by
          rw [← heq]; exact Finset.mem_image_of_mem e₁ (Finset.mem_univ _)
        obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hmem1
        have hle1 : e₂ ⟨m, hm⟩ ≤ e₁ ⟨m, hm⟩ := by
          by_cases hlt : j₂.val < m
          · exfalso
            have heq' : e₁ ⟨j₂.val, lt_trans hlt hm⟩ = e₂ j₂ := by
              simpa using ih j₂.val hlt (lt_trans hlt hm)
            have hlt1 : e₁ ⟨j₂.val, lt_trans hlt hm⟩ < e₁ ⟨m, hm⟩ :=
              e₁.strictMono (Fin.lt_def.mpr hlt)
            rw [heq', hj₂] at hlt1
            exact lt_irrefl _ hlt1
          · rw [← hj₂]
            exact e₂.monotone (Fin.le_def.mpr (not_lt.mp hlt))
        have hmem2 : e₂ ⟨m, hm⟩ ∈ Finset.univ.image e₁ := by
          rw [heq]; exact Finset.mem_image_of_mem e₂ (Finset.mem_univ _)
        obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hmem2
        have hle2 : e₁ ⟨m, hm⟩ ≤ e₂ ⟨m, hm⟩ := by
          by_cases hlt : j₁.val < m
          · exfalso
            have heq' : e₁ j₁ = e₂ ⟨j₁.val, lt_trans hlt hm⟩ := by
              simpa using ih j₁.val hlt (lt_trans hlt hm)
            have hlt2 : e₂ ⟨j₁.val, lt_trans hlt hm⟩ < e₂ ⟨m, hm⟩ :=
              e₂.strictMono (Fin.lt_def.mpr hlt)
            rw [← heq', hj₁] at hlt2
            exact lt_irrefl _ hlt2
          · rw [← hj₁]
            exact e₁.monotone (Fin.le_def.mpr (not_lt.mp hlt))
        exact le_antisymm hle2 hle1
    ext l
    exact congrArg Fin.val (hval l.val l.isLt)
  calc Fintype.card (Fin k ↪o Fin (2 * k))
      ≤ Fintype.card (Finset (Fin (2 * k))) := Fintype.card_le_of_injective φ hφ
    _ = 2 ^ (2 * k) := by rw [Fintype.card_finset, Fintype.card_fin]
    _ = 4 ^ k := by rw [pow_mul]; norm_num

/-- Box upper bound on the Gram determinant of any `k`-tuple inside the coordinate box
`|w i t| ≤ boxBound k t`, proved via Cauchy–Binet (`Matrix.det_mul_eq_sum_fin_orderEmb`)
and Hadamard's inequality (`Matrix.norm_det_le_prod_norm_col`). -/
private lemma det_gram_le_of_boxBound (k : ℕ) (w : Fin k → EuclideanSpace ℝ (Fin (2 * k)))
    (hw : ∀ i : Fin k, ∀ t : Fin (2 * k), |w i t| ≤ boxBound k t) :
    (Matrix.gram ℝ w).det ≤ (4 * (k : ℝ)) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2 := by
  let M : Matrix (Fin k) (Fin (2 * k)) ℝ := Matrix.of fun i t ↦ w i t
  have hgram : Matrix.gram ℝ w = M * Mᵀ := by
    ext i j
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    simp only [star_trivial, dotProduct, M, Matrix.of_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [hgram, Matrix.det_mul_eq_sum_fin_orderEmb M Mᵀ]
  have hterm : ∀ e : Fin k ↪o Fin (2 * k),
      (M.submatrix id e).det * (Mᵀ.submatrix e id).det ≤
        (k : ℝ) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2 := by
    intro e
    let H : Matrix (Fin k) (Fin k) ℝ := M.submatrix id e
    have htr : Mᵀ.submatrix e id = Hᵀ := by
      ext i j; rfl
    rw [htr, Matrix.det_transpose, ← sq]
    have hhad := Matrix.norm_det_le_prod_norm_col H
    have hsq : H.det ^ 2 ≤ ∏ l : Fin k, ‖WithLp.toLp 2 (H.col l)‖ ^ 2 := by
      rw [Finset.prod_pow, ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) hhad 2
    refine le_trans hsq ?_
    have hcol : ∀ l : Fin k,
        ‖WithLp.toLp 2 (H.col l)‖ ^ 2 ≤ (k : ℝ) * kahanScale (l.val + 1) ^ 2 := by
      intro l
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin k, ‖(WithLp.toLp 2 (H.col l)) i‖ ^ 2 ≤
          ∑ _i : Fin k, boxBound k (e l) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        have hEntry : (WithLp.toLp 2 (H.col l)) i = w i (e l) := rfl
        rw [hEntry]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw i (e l)) 2
      have hcard : (∑ _i : Fin k, boxBound k (e l) ^ 2) = (k : ℝ) * boxBound k (e l) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hbox_le : boxBound k (e l) ≤ kahanScale (l.val + 1) := by
        have h1 : boxBound k (e l) ≤ boxBound k ⟨l.val, by omega⟩ :=
          boxBound_antitone k (Fin.le_def.mpr (orderEmb_id_le e l))
        simpa [boxBound, l.isLt] using h1
      have hbox_sq : boxBound k (e l) ^ 2 ≤ kahanScale (l.val + 1) ^ 2 :=
        pow_le_pow_left₀ (boxBound_pos k (e l)).le hbox_le 2
      calc ∑ i : Fin k, ‖(WithLp.toLp 2 (H.col l)) i‖ ^ 2
          ≤ (k : ℝ) * boxBound k (e l) ^ 2 := hcard ▸ hsum
        _ ≤ (k : ℝ) * kahanScale (l.val + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hbox_sq (Nat.cast_nonneg k)
    calc ∏ l : Fin k, ‖WithLp.toLp 2 (H.col l)‖ ^ 2
        ≤ ∏ l : Fin k, ((k : ℝ) * kahanScale (l.val + 1) ^ 2) :=
          Finset.prod_le_prod₀ (fun l _ ↦ sq_nonneg _) (fun l _ ↦ hcol l)
      _ = (k : ℝ) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  calc ∑ e : Fin k ↪o Fin (2 * k), (M.submatrix id e).det * (Mᵀ.submatrix e id).det
      ≤ ∑ _e : Fin k ↪o Fin (2 * k), ((k : ℝ) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2) :=
        Finset.sum_le_sum fun e _ ↦ hterm e
    _ = (Fintype.card (Fin k ↪o Fin (2 * k)) : ℝ) *
          ((k : ℝ) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ k * ((k : ℝ) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2) := by
        have hcard : (Fintype.card (Fin k ↪o Fin (2 * k)) : ℝ) ≤ (4 : ℝ) ^ k := by
          exact_mod_cast card_orderEmb_le_four_pow k
        refine mul_le_mul_of_nonneg_right hcard ?_
        exact mul_nonneg (pow_nonneg (Nat.cast_nonneg k) k)
          (Finset.prod_nonneg fun l _ ↦ sq_nonneg _)
    _ = (4 * (k : ℝ)) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2 := by
        rw [mul_pow, mul_assoc]

/-- Upper bound on `maxDet k (⋃ r, rangeFinset (gVec k r))`. -/
private lemma maxDet_union_gVec_le (k : ℕ) :
    maxDet k (finsetBiUnion (fun r : Fin k ↦ rangeFinset (gVec k r))) ≤
      (4 * (k : ℝ)) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2 := by
  have hrhs_nonneg : 0 ≤ (4 * (k : ℝ)) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2 :=
    mul_nonneg (pow_nonneg (by positivity) k) (Finset.prod_nonneg fun l _ ↦ sq_nonneg _)
  rw [maxDet_le_iff hrhs_nonneg]
  intro S hSsub hScard
  let e : Fin k ≃ S := (S.equivFinOfCardEq hScard).symm
  rw [finsetDet_eq_det_gram e]
  refine det_gram_le_of_boxBound k (fun i ↦ (e i : EuclideanSpace ℝ (Fin (2 * k)))) ?_
  intro i t
  have hmem := hSsub (e i).2
  obtain ⟨r, hr⟩ := mem_finsetBiUnion_iff.mp hmem
  obtain ⟨j, hj⟩ := mem_rangeFinset_iff.mp hr
  rw [← hj]
  exact gVec_coord_bound k r j t

/-- Sum identity `2 * ∑_{r : Fin k} r.val = k * (k - 1)`. -/
private lemma two_mul_sum_fin_val (k : ℕ) :
    2 * ∑ r : Fin k, r.val = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [ih]
    cases m with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring

/-- Lower bound on `maxDet k (⋃ r, coresetSet k r)` via the lower-triangular matrix of
adversarial vectors `uVec k 0, ..., uVec k (k - 1)`. -/
private lemma maxDet_union_coresetSet_ge (k : ℕ) (hk : 1 ≤ k) :
    (9 / 10 : ℝ) ^ (2 * (k - 1)) * (19 / 10 : ℝ) ^ (k * (k - 1)) *
        ∏ r : Fin k, kahanScale (r.val + 1) ^ 2 ≤
      maxDet k (finsetBiUnion (coresetSet k)) := by
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ uVec k i ⟨j.val, by omega⟩
  have hgram : Matrix.gram ℝ (uVec k) = B * Bᵀ := by
    ext i j
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    simp only [star_trivial, dotProduct, B, Matrix.of_apply, Matrix.transpose_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (2 * k) ↦ t.val < k)]
    have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * k) ↦ ¬ t.val < k),
        uVec k j t * uVec k i t = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hge : k ≤ t.val := not_lt.mp (Finset.mem_filter.mp ht).2
      rw [uVec_apply_gt k j t (lt_of_lt_of_le j.isLt hge), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _
      exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
    · intro t _; exact mul_comm _ _
  have htri : B.IsLowerTriangular := fun i j hij ↦ uVec_apply_gt k i ⟨j.val, by omega⟩ hij
  have hdetB : B.det = ∏ r : Fin k,
      (if r.val = 0 then (1 : ℝ) else kahanC * (1 + kahanC) ^ r.val) *
        kahanScale (r.val + 1) := by
    rw [Matrix.det_of_isLowerTriangular B htri]
    exact Finset.prod_congr rfl fun r _ ↦ uVec_apply_diag k r
  have hdetB_pos : 0 < B.det := by
    rw [hdetB]
    refine Finset.prod_pos fun r _ ↦ mul_pos ?_ (kahanScale_pos _)
    split_ifs
    · norm_num
    · exact mul_pos kahanC_pos (pow_pos (by linarith [kahanC_pos]) _)
  have hgram_det : (Matrix.gram ℝ (uVec k)).det = B.det ^ 2 := by
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, sq]
  have hvol_pos : 0 < InnerProductSpace.parallelepipedVol (uVec k) := by
    have hsq : 0 < InnerProductSpace.parallelepipedVol (uVec k) ^ 2 := by
      rw [InnerProductSpace.parallelepipedVol_sq, hgram_det]
      exact sq_pos_of_pos hdetB_pos
    exact lt_of_le_of_ne (InnerProductSpace.parallelepipedVol_nonneg _)
      (Ne.symm (sq_pos_iff.mp hsq))
  have hinj : Function.Injective (uVec k) :=
    ((InnerProductSpace.parallelepipedVol_pos_iff_linearIndependent _).mp hvol_pos).injective
  have hsub : rangeFinset (uVec k) ⊆ finsetBiUnion (coresetSet k) := by
    intro x hx
    obtain ⟨r, rfl⟩ := mem_rangeFinset_iff.mp hx
    exact mem_finsetBiUnion_iff.mpr ⟨r, mem_finsetInsert.mpr (Or.inl rfl)⟩
  have hcard : (rangeFinset (uVec k)).card = k := card_rangeFinset_of_injective hinj
  have hle : finsetDet (rangeFinset (uVec k)) ≤ maxDet k (finsetBiUnion (coresetSet k)) :=
    finsetDet_le_maxDet hsub hcard
  rw [finsetDet_rangeFinset_of_injective hinj, hgram_det, hdetB, ← Finset.prod_pow] at hle
  have hprod_eq : ∏ r : Fin k,
      ((if r.val = 0 then (1 : ℝ) else kahanC * (1 + kahanC) ^ r.val) *
        kahanScale (r.val + 1)) ^ 2 =
      (9 / 10 : ℝ) ^ (2 * (k - 1)) * (19 / 10 : ℝ) ^ (k * (k - 1)) *
        ∏ r : Fin k, kahanScale (r.val + 1) ^ 2 := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    congr 1
    let zeroFin : Fin k := ⟨0, hk⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ zeroFin)]
    have h0 : (if zeroFin.val = 0 then (1 : ℝ) else kahanC * (1 + kahanC) ^ zeroFin.val) ^ 2 =
        1 := by simp [zeroFin]
    rw [h0, one_mul]
    have hrest : ∏ r ∈ Finset.univ.erase zeroFin,
        (if r.val = 0 then (1 : ℝ) else kahanC * (1 + kahanC) ^ r.val) ^ 2 =
        ∏ r ∈ Finset.univ.erase zeroFin,
          ((9 / 10 : ℝ) ^ 2 * (19 / 10 : ℝ) ^ (2 * r.val)) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr0 : r.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
      simp only [hr0, ↓reduceIte, mul_pow, ← pow_mul, mul_comm r.val 2]
      have hc : kahanC = 9 / 10 := rfl
      have h1c : 1 + kahanC = 19 / 10 := by rw [hc]; norm_num
      rw [h1c, hc]
    rw [hrest, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    have hsum_eq : ∑ r ∈ Finset.univ.erase zeroFin, 2 * r.val = k * (k - 1) := by
      have hadd := Finset.add_sum_erase Finset.univ (fun r : Fin k ↦ 2 * r.val)
        (Finset.mem_univ zeroFin)
      simp only [zeroFin, mul_zero, zero_add] at hadd
      rw [hadd, ← Finset.mul_sum, two_mul_sum_fin_val k]
    rw [hsum_eq]
  rw [hprod_eq] at hle
  exact hle

end GreedyAndDetBounds

/-! ### 5. Main Exponential Lower Bound and Refutation of Theorem 4 -/

section MainResults

/-- **Exponential lower bound for greedy composable coresets**: for every `k ≥ 1`, there exist
`k` finite point sets `P_0, ..., P_{k-1} ⊆ ℝ^{2k}` (each of full rank `≥ k` with a strict unique
greedy output) such that the union of greedy outputs loses at least a
`(9/10)^{2(k-1)} · (19/10)^{k(k-1)} / (4k)^k = 2^{Ω(k²)}` factor in `maxDet_k` relative to
`⋃ r, P_r`. This rules out any `k^{O(k)}` composable coreset guarantee for Algorithm 1. -/
theorem greedy_composable_coreset_exponential_lower_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Fin k → Finset (EuclideanSpace ℝ (Fin (2 * k))),
      (∀ r, k ≤ (P r).card ∧ 0 < maxDet k (P r)) ∧
      (∃ G : Fin k → Finset (EuclideanSpace ℝ (Fin (2 * k))),
        ∀ r, IsGreedyOutput (P r) (G r) k) ∧
      ∀ G : Fin k → Finset (EuclideanSpace ℝ (Fin (2 * k))),
        (∀ r, IsGreedyOutput (P r) (G r) k) →
        0 < maxDet k (finsetBiUnion G) ∧
        (9 / 10 : ℝ) ^ (2 * (k - 1)) * (19 / 10 : ℝ) ^ (k * (k - 1)) *
            maxDet k (finsetBiUnion G) ≤
          (4 * (k : ℝ)) ^ k * maxDet k (finsetBiUnion P) := by
  refine ⟨coresetSet k, ?_, ?_, ?_⟩
  · intro r
    have hsub : rangeFinset (gVec k r) ⊆ coresetSet k r := fun x hx ↦
      mem_finsetInsert.mpr (Or.inr hx)
    have hcard : (rangeFinset (gVec k r)).card = k :=
      card_rangeFinset_of_injective (gVec_injective k r)
    have hcard_le : k ≤ (coresetSet k r).card := hcard.symm.trans_le (Finset.card_le_card hsub)
    refine ⟨hcard_le, ?_⟩
    have hpos : 0 < finsetDet (rangeFinset (gVec k r)) := by
      rw [finsetDet_eq_sq]
      exact sq_pos_of_pos (finsetVol_rangeFinset_gVec_pos k hk r)
    exact lt_of_lt_of_le hpos (finsetDet_le_maxDet hsub hcard)
  · refine ⟨fun r ↦ rangeFinset (gVec k r), fun r ↦ ?_⟩
    rw [isGreedyOutput_iff]
    exact ⟨gVec k r, (isStrictGreedySeq_gVec k r).isGreedySeq, rfl⟩
  · intro G hG
    have hG_eq : G = fun r ↦ rangeFinset (gVec k r) := by
      funext r
      exact (isStrictGreedySeq_gVec k r).eq_rangeFinset_of_isGreedyOutput (hG r)
    subst hG_eq
    have hdetG_pos : 0 < maxDet k (finsetBiUnion (fun r ↦ rangeFinset (gVec k r))) := by
      let r0 : Fin k := ⟨0, hk⟩
      have hsub := subset_finsetBiUnion (fun r ↦ rangeFinset (gVec k r)) r0
      have hcard := card_rangeFinset_of_injective (gVec_injective k r0)
      have hpos : 0 < finsetDet (rangeFinset (gVec k r0)) := by
        rw [finsetDet_eq_sq]
        exact sq_pos_of_pos (finsetVol_rangeFinset_gVec_pos k hk r0)
      exact lt_of_lt_of_le hpos (finsetDet_le_maxDet hsub hcard)
    refine ⟨hdetG_pos, ?_⟩
    have hup := maxDet_union_gVec_le k
    have hlo := maxDet_union_coresetSet_ge k hk
    have hcoef1 : 0 ≤ (9 / 10 : ℝ) ^ (2 * (k - 1)) * (19 / 10 : ℝ) ^ (k * (k - 1)) := by positivity
    have hcoef2 : 0 ≤ (4 * (k : ℝ)) ^ k := by positivity
    calc (9 / 10 : ℝ) ^ (2 * (k - 1)) * (19 / 10 : ℝ) ^ (k * (k - 1)) *
          maxDet k (finsetBiUnion (fun r ↦ rangeFinset (gVec k r)))
        ≤ (9 / 10 : ℝ) ^ (2 * (k - 1)) * (19 / 10 : ℝ) ^ (k * (k - 1)) *
            ((4 * (k : ℝ)) ^ k * ∏ l : Fin k, kahanScale (l.val + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hup hcoef1
      _ = (4 * (k : ℝ)) ^ k *
            ((9 / 10 : ℝ) ^ (2 * (k - 1)) * (19 / 10 : ℝ) ^ (k * (k - 1)) *
              ∏ l : Fin k, kahanScale (l.val + 1) ^ 2) := by ring
      _ ≤ (4 * (k : ℝ)) ^ k * maxDet k (finsetBiUnion (coresetSet k)) :=
          mul_le_mul_of_nonneg_left hlo hcoef2

/-- **Unconditional disproof of Theorem 4 (, `main.tex:196-201`)**:
At `k = 30`, `m = 30`, `d = 60`, the explicit family `P : Fin 30 → Finset (ℝ^60)` satisfies
all standing hypotheses (`1 ≤ k ≤ d`, `1 ≤ m`, `k ≤ (P i).card`, `0 < maxDet k (P i)`), admits
a unique greedy output `G` with `0 < maxDet k (⋃ G i)`, yet strictly violates the claimed bound
`maxDet_k(⋃ P_i) ≤ (2k(1 + √k))^{2k} maxDet_k(⋃ greedy(P_i))`. -/
theorem refute_main_composable_coreset_theorem :
    ∃ (k m d : ℕ) (P : Fin m → Finset (EuclideanSpace ℝ (Fin d))),
      1 ≤ k ∧ k ≤ d ∧ 1 ≤ m ∧
      (∀ i, k ≤ (P i).card ∧ 0 < maxDet k (P i)) ∧
      (∃ G : Fin m → Finset (EuclideanSpace ℝ (Fin d)), ∀ i, IsGreedyOutput (P i) (G i) k) ∧
      ∀ G : Fin m → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, IsGreedyOutput (P i) (G i) k) →
        0 < maxDet k (finsetBiUnion G) ∧
        (2 * (k : ℝ) * (1 + Real.sqrt k)) ^ (2 * k) * maxDet k (finsetBiUnion G) <
          maxDet k (finsetBiUnion P) := by
  obtain ⟨P, hP_ok, hG_ex, hG_bound⟩ :=
    greedy_composable_coreset_exponential_lower_bound 30 (by norm_num)
  refine ⟨30, 30, 60, P, by norm_num, by norm_num, by norm_num, hP_ok, hG_ex, ?_⟩
  intro G hG
  obtain ⟨hdetG_pos, hratio⟩ := hG_bound G hG
  refine ⟨hdetG_pos, ?_⟩
  -- Compare `(4 * 30)^30 * (2 * 30 * (1 + √30))^60` against `(9/10)^58 * (19/10)^870`
  -- by factoring out the 30th power so all explicit numerical powers have exponent ≤ 29.
  have hsqrt30 : Real.sqrt (30 : ℝ) < 6 := by
    have h1 : (30 : ℝ) < 6 ^ 2 := by norm_num
    have h2 : Real.sqrt (30 : ℝ) < Real.sqrt (6 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hbase_lt : (2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ 2 < 420 ^ 2 := by
    have hpos : 0 ≤ 2 * (30 : ℝ) * (1 + Real.sqrt 30) := by positivity
    have hlin : 2 * (30 : ℝ) * (1 + Real.sqrt 30) < 420 := by linarith
    exact pow_lt_pow_left₀ hlin hpos (by norm_num)
  have hstep1 : 120 * (2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ 2 <
      (9 / 10 : ℝ) ^ 2 * (19 / 10 : ℝ) ^ 29 := by
    have hnum : (120 : ℝ) * 420 ^ 2 < (9 / 10 : ℝ) ^ 2 * (19 / 10 : ℝ) ^ 29 := by norm_num
    linarith
  have hpow30 : (120 * (2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ 2) ^ 30 <
      ((9 / 10 : ℝ) ^ 2 * (19 / 10 : ℝ) ^ 29) ^ 30 :=
    pow_lt_pow_left₀ hstep1 (by positivity) (by norm_num)
  have hlhs_eq : (120 * (2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ 2) ^ 30 =
      (4 * (30 : ℝ)) ^ 30 * (2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ (2 * 30) := by
    rw [mul_pow, ← pow_mul]
    norm_num
  have hrhs_le : ((9 / 10 : ℝ) ^ 2 * (19 / 10 : ℝ) ^ 29) ^ 30 ≤
      (9 / 10 : ℝ) ^ (2 * (30 - 1)) * (19 / 10 : ℝ) ^ (30 * (30 - 1)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h9 : (9 / 10 : ℝ) ^ (2 * 30) ≤ (9 / 10 : ℝ) ^ (2 * (30 - 1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have h19 : (19 / 10 : ℝ) ^ (29 * 30) = (19 / 10 : ℝ) ^ (30 * (30 - 1)) := by norm_num
    rw [h19]
    exact mul_le_mul_of_nonneg_right h9 (by positivity)
  have hstrict :
      (4 * (30 : ℝ)) ^ 30 * (2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ (2 * 30) <
        (9 / 10 : ℝ) ^ (2 * (30 - 1)) * (19 / 10 : ℝ) ^ (30 * (30 - 1)) :=
    lt_of_lt_of_le (hlhs_eq ▸ hpow30) hrhs_le
  have hmul :
      (4 * (30 : ℝ)) ^ 30 *
          ((2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ (2 * 30) * maxDet 30 (finsetBiUnion G)) <
        (4 * (30 : ℝ)) ^ 30 * maxDet 30 (finsetBiUnion P) := by
    calc (4 * (30 : ℝ)) ^ 30 *
            ((2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ (2 * 30) * maxDet 30 (finsetBiUnion G))
        = ((4 * (30 : ℝ)) ^ 30 * (2 * (30 : ℝ) * (1 + Real.sqrt 30)) ^ (2 * 30)) *
            maxDet 30 (finsetBiUnion G) := by ring
      _ < ((9 / 10 : ℝ) ^ (2 * (30 - 1)) * (19 / 10 : ℝ) ^ (30 * (30 - 1))) *
            maxDet 30 (finsetBiUnion G) :=
          mul_lt_mul_of_pos_right hstrict hdetG_pos
      _ ≤ (4 * (30 : ℝ)) ^ 30 * maxDet 30 (finsetBiUnion P) := by
          simpa [mul_assoc] using hratio
  exact lt_of_mul_lt_mul_left hmul (by positivity)

end MainResults

end Papers.arxiv_2309_15286
