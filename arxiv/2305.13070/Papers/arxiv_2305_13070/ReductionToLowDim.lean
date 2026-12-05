module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "Areas
   associated to a quadrilateral", arXiv:2305.13070 (v1), https://arxiv.org/abs/2305.13070, DOI:
   https://doi.org/10.53656/math2023-5-1-are. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13070.EllOneClassification
public import Papers.arxiv_2305_13070.ThreeSegments

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction from `ℓ¹` to `ℝ³` and `ℝ²`

Formalization of Section 5 (`main.tex`, lines 468–540, Proposition `PON4`, the determinant and
coordinate identities for case (b), and Corollary `CON4`) of Oleg Mushkarov and Nikolai Nikolov,
*Areas associated to a quadrilateral* (`arXiv:2305.13070v1`).

## Main declarations

* `Papers.arxiv_2305_13070.prefixCollapseSeq`, `Papers.arxiv_2305_13070.prefixCollapseEllOne`:
  prefix-collapsing projection `(∑_{j < k} x_j, x_k, x_{k+1})` from `EllOne` to
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2305_13070.suffixCollapseSeq`, `Papers.arxiv_2305_13070.suffixCollapseEllOne`:
  suffix-collapsing projection `(x_{k-1}, x_k, ∑_{j ≥ k+1} x_j)` from `EllOne` to
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2305_13070.prop_four_a_q1_forward`,
  `Papers.arxiv_2305_13070.prop_four_a_q1_iff`,
  `Papers.arxiv_2305_13070.prop_four_a_q1_iff_of_eq_one`,
  `Papers.arxiv_2305_13070.prop_four_a_q1_counterexample`,
  `Papers.arxiv_2305_13070.prop_four_a_q2_forward`,
  `Papers.arxiv_2305_13070.prop_four_a_q2_iff`,
  `Papers.arxiv_2305_13070.prop_four_a_q2_counterexample`: **Proposition 4(a) (`PON4`)**,
  establishing the forward reductions unconditionally, the sharp equivalences under the
  non-degeneracy conditions `Δ(Q, Q') ≠ 0` and `Δ(U, U') ≠ 0` (automatic at `k = 1` for `𝒜'`),
  and explicit `ℓ¹` counterexamples when the collapsed `3`-term determinant vanishes.
* `Papers.arxiv_2305_13070.prop_four_b`: **Proposition 4(b) (`PON4`)**, characterizing
  `AreaAttainableEllOne p p'` when `Δ_k = 0` for all `k ≥ 1`.
* `Papers.arxiv_2305_13070.det3_zero_and_coord_eq_of_prop_four_b`: the `3 × 3` determinant
  identity and explicit coordinate formula (`main.tex`, lines 505–514) in case (b).
* `Papers.arxiv_2305_13070.normalizedAreaSeq`, `Papers.arxiv_2305_13070.corFourScale`,
  `Papers.arxiv_2305_13070.cor_four`: **Corollary 4 (`CON4`)**, characterizing
  `AreaAttainableEllOne p p` in normalized coordinates `x̃_i = x_i / p_i`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13070

open scoped BigOperators Filter Topology

/-! ### Prefix and suffix collapse maps `ℓ¹ → ℝ³` -/

/-- Summability of the underlying sequence of an element `x : EllOne`. -/
theorem summable_ellOne (x : EllOne) : Summable (fun j : ℕ ↦ x j) := by
  have hnorm : Summable (fun j : ℕ ↦ ‖x j‖) := by
    simpa using x.2.summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  exact hnorm.of_norm

/-- Summability of the shifted tail `j ↦ x (m + j)` of an element `x : EllOne`. -/
theorem summable_ellOne_nat_add (x : EllOne) (m : ℕ) : Summable (fun j : ℕ ↦ x (m + j)) := by
  simpa only [add_comm _ m] using (summable_nat_add_iff m).mpr (summable_ellOne x)

/-- Prefix-collapsing `3`-tuple `(∑_{j < k} p_j, p_k, p_{k+1})` (`main.tex`, lines 480–481). -/
def prefixCollapseSeq (p : ℕ → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ![∑ j ∈ Finset.range k, p j, p k, p (k + 1)]

@[simp]
theorem prefixCollapseSeq_zero (p : ℕ → ℝ) (k : ℕ) :
    prefixCollapseSeq p k 0 = ∑ j ∈ Finset.range k, p j := rfl

@[simp]
theorem prefixCollapseSeq_one (p : ℕ → ℝ) (k : ℕ) :
    prefixCollapseSeq p k 1 = p k := rfl

@[simp]
theorem prefixCollapseSeq_two (p : ℕ → ℝ) (k : ℕ) :
    prefixCollapseSeq p k 2 = p (k + 1) := rfl

theorem prefixCollapseSeq_pos {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : Fin 3, 0 < prefixCollapseSeq p k m := by
  intro m; fin_cases m
  · exact Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_range.mpr (by omega)⟩
  · exact hp k
  · exact hp (k + 1)

theorem prefixCollapseSeq_eq_one (p : ℕ → ℝ) :
    prefixCollapseSeq p 1 = ![p 0, p 1, p 2] := by
  ext m; fin_cases m <;> simp

theorem delta3_prefixCollapseSeq_one (p p' : ℕ → ℝ) :
    delta3 (prefixCollapseSeq p 1) (prefixCollapseSeq p' 1) = deltaAt p p' 1 := by
  simp only [delta3_def, deltaAt_def, prefixCollapseSeq_zero, prefixCollapseSeq_one,
    prefixCollapseSeq_two, Finset.range_one, Finset.sum_singleton]

/-- Linear prefix-collapsing projection `x ↦ (∑_{j < k} x_j, x_k, x_{k+1})` from `EllOne` to
`EuclideanSpace ℝ (Fin 3)` (`main.tex`, line 478). -/
noncomputable def prefixCollapseEllOne (k : ℕ) : EllOne →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (prefixCollapseSeq (fun j ↦ x j) k)
  map_add' x y := by
    ext m; fin_cases m
    · simp only [AddSubgroup.coe_add, PreLp.add_apply, WithLp.equiv_symm_apply, Fin.zero_eta,
        Fin.isValue, prefixCollapseSeq_zero, PiLp.add_apply]
      exact Finset.sum_add_distrib
    · simp [prefixCollapseSeq]
    · simp [prefixCollapseSeq]
  map_smul' c x := by
    ext m; fin_cases m <;>
      simp [prefixCollapseSeq, Finset.mul_sum]

@[simp]
theorem prefixCollapseEllOne_apply_zero (k : ℕ) (x : EllOne) :
    prefixCollapseEllOne k x 0 = ∑ j ∈ Finset.range k, x j := rfl

@[simp]
theorem prefixCollapseEllOne_apply_one (k : ℕ) (x : EllOne) :
    prefixCollapseEllOne k x 1 = x k := rfl

@[simp]
theorem prefixCollapseEllOne_apply_two (k : ℕ) (x : EllOne) :
    prefixCollapseEllOne k x 2 = x (k + 1) := rfl

theorem sum_range_seqPrefixWeight (p p' : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, seqPrefixWeight p p' j =
      (∑ j ∈ Finset.range k, p j) * (∑ j ∈ Finset.range k, p' j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, seqPrefixWeight_def, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

theorem prefixCollapseEllOne_vecV1EllOne {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    (k : ℕ) :
    prefixCollapseEllOne k (vecV1EllOne hp hsum) = vecV1Fin (prefixCollapseSeq p k) := by
  ext m; fin_cases m <;> rfl

theorem prefixCollapseEllOne_vecV2EllOne {p' : ℕ → ℝ} (hp' : ∀ i, 0 ≤ p' i) (hsum' : Summable p')
    (k : ℕ) :
    prefixCollapseEllOne k (vecV2EllOne hp' hsum') = vecV2Fin (prefixCollapseSeq p' k) := by
  ext m; fin_cases m <;> rfl

theorem prefixCollapseEllOne_vecV3EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    (k : ℕ) :
    prefixCollapseEllOne k (vecV3EllOne hp hp' hsum hsum') =
      vecV3Fin (prefixCollapseSeq p k) (prefixCollapseSeq p' k) := by
  ext m; fin_cases m
  · simp only [Fin.zero_eta, prefixCollapseEllOne_apply_zero, vecV3EllOne_apply,
      sum_range_seqPrefixWeight, vecV3Fin_apply, prefixWeight_three_zero, prefixCollapseSeq_zero]
  · simp only [Fin.mk_one, prefixCollapseEllOne_apply_one, vecV3EllOne_apply, seqPrefixWeight_def,
      Finset.sum_range_succ, vecV3Fin_apply, prefixWeight_three_one, prefixCollapseSeq_zero,
      prefixCollapseSeq_one]; ring
  · simp only [Fin.reduceFinMk, prefixCollapseEllOne_apply_two, vecV3EllOne_apply,
      seqPrefixWeight_def, Finset.sum_range_succ, vecV3Fin_apply, prefixWeight_three_two,
      prefixCollapseSeq_zero, prefixCollapseSeq_one, prefixCollapseSeq_two]; ring

/-- Suffix-collapsing `3`-tuple `(p_{k-1}, p_k, ∑_{j ≥ k+1} p_j)` (`main.tex`, lines 487–488). -/
noncomputable def suffixCollapseSeq (p : ℕ → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ![p (k - 1), p k, ∑' j : ℕ, p (k + 1 + j)]

@[simp]
theorem suffixCollapseSeq_zero (p : ℕ → ℝ) (k : ℕ) :
    suffixCollapseSeq p k 0 = p (k - 1) := rfl

@[simp]
theorem suffixCollapseSeq_one (p : ℕ → ℝ) (k : ℕ) :
    suffixCollapseSeq p k 1 = p k := rfl

@[simp]
theorem suffixCollapseSeq_two (p : ℕ → ℝ) (k : ℕ) :
    suffixCollapseSeq p k 2 = ∑' j : ℕ, p (k + 1 + j) := rfl

theorem suffixCollapseSeq_pos {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hsum : Summable p) (k : ℕ) :
    ∀ m : Fin 3, 0 < suffixCollapseSeq p k m := by
  intro m; fin_cases m
  · exact hp (k - 1)
  · exact hp k
  · have hs : Summable (fun j : ℕ ↦ p (k + 1 + j)) := by
      simpa only [add_comm _ (k + 1)] using (summable_nat_add_iff (k + 1)).mpr hsum
    exact lt_of_lt_of_le (hp (k + 1 + 0)) (hs.le_tsum 0 (fun j _ ↦ le_of_lt (hp _)))

/-- Linear suffix-collapsing projection `x ↦ (x_{k-1}, x_k, ∑_{j ≥ k+1} x_j)` from `EllOne` to
`EuclideanSpace ℝ (Fin 3)` (`main.tex`, lines 485–486). -/
noncomputable def suffixCollapseEllOne (k : ℕ) : EllOne →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (suffixCollapseSeq (fun j ↦ x j) k)
  map_add' x y := by
    ext m; fin_cases m
    · simp [suffixCollapseSeq]
    · simp [suffixCollapseSeq]
    · simp only [WithLp.equiv_symm_apply, lp.coeFn_add, Pi.add_apply]
      exact (summable_ellOne_nat_add x (k + 1)).tsum_add (summable_ellOne_nat_add y (k + 1))
  map_smul' c x := by
    ext m; fin_cases m
    · simp [suffixCollapseSeq]
    · simp [suffixCollapseSeq]
    · simp only [WithLp.equiv_symm_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      exact tsum_mul_left

@[simp]
theorem suffixCollapseEllOne_apply_zero (k : ℕ) (x : EllOne) :
    suffixCollapseEllOne k x 0 = x (k - 1) := rfl

@[simp]
theorem suffixCollapseEllOne_apply_one (k : ℕ) (x : EllOne) :
    suffixCollapseEllOne k x 1 = x k := rfl

@[simp]
theorem suffixCollapseEllOne_apply_two (k : ℕ) (x : EllOne) :
    suffixCollapseEllOne k x 2 = ∑' j : ℕ, x (k + 1 + j) := rfl

theorem tsum_suffixWeightInf_nat_add {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    (m : ℕ) :
    ∑' r : ℕ, suffixWeightInf p p' (m + r) =
      (∑' r : ℕ, p (m + r)) * (∑' r : ℕ, p' (m + r)) := by
  have hpart : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, suffixWeightInf p p' (m + r) =
        (∑' r : ℕ, p (m + r)) * (∑' r : ℕ, p' (m + r)) -
        (∑' r : ℕ, p (m + N + r)) * (∑' r : ℕ, p' (m + N + r)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hpN : (∑' r : ℕ, p (m + N + r)) = p (m + N) + ∑' r : ℕ, p (m + (N + 1) + r) := by
        have h := tsum_nat_add_eq_add_succ hsum (m + N)
        simpa only [Nat.add_zero, add_assoc] using h
      have hp'N : (∑' r : ℕ, p' (m + N + r)) = p' (m + N) + ∑' r : ℕ, p' (m + (N + 1) + r) := by
        have h := tsum_nat_add_eq_add_succ hsum' (m + N)
        simpa only [Nat.add_zero, add_assoc] using h
      rw [suffixWeightInf_def, hpN, hp'N]
      ring
  have htend_m : Filter.Tendsto (fun N : ℕ ↦ m + N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ ∑' r : ℕ, p (m + N + r)) Filter.atTop (𝓝 0) := by
    have hcomp := (tendsto_sum_nat_add p).comp htend_m
    simpa only [Function.comp_def, add_comm _ (m + _)] using hcomp
  have hlim2 : Filter.Tendsto (fun N : ℕ ↦ ∑' r : ℕ, p' (m + N + r)) Filter.atTop (𝓝 0) := by
    have hcomp := (tendsto_sum_nat_add p').comp htend_m
    simpa only [Function.comp_def, add_comm _ (m + _)] using hcomp
  have hlim_prod : Filter.Tendsto
      (fun N : ℕ ↦ (∑' r : ℕ, p (m + r)) * (∑' r : ℕ, p' (m + r)) -
        (∑' r : ℕ, p (m + N + r)) * (∑' r : ℕ, p' (m + N + r)))
      Filter.atTop (𝓝 ((∑' r : ℕ, p (m + r)) * (∑' r : ℕ, p' (m + r)))) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hlim1.mul hlim2)
  have hlim_sum : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range N, suffixWeightInf p p' (m + r))
      Filter.atTop (𝓝 ((∑' r : ℕ, p (m + r)) * (∑' r : ℕ, p' (m + r)))) := by
    simpa only [hpart] using hlim_prod
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun r ↦ suffixWeightInf_nonneg hp hp' hsum hsum' (m + r)) _).mpr hlim_sum |>.tsum_eq

theorem suffixCollapseEllOne_vecV1EllOne {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    (k : ℕ) :
    suffixCollapseEllOne k (vecV1EllOne hp hsum) = vecV1Fin (suffixCollapseSeq p k) := by
  ext m; fin_cases m <;> rfl

theorem suffixCollapseEllOne_vecV2EllOne {p' : ℕ → ℝ} (hp' : ∀ i, 0 ≤ p' i) (hsum' : Summable p')
    (k : ℕ) :
    suffixCollapseEllOne k (vecV2EllOne hp' hsum') = vecV2Fin (suffixCollapseSeq p' k) := by
  ext m; fin_cases m <;> rfl

theorem suffixCollapseEllOne_vecV4EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) :
    suffixCollapseEllOne k (vecV4EllOne hp hp' hsum hsum') =
      vecV4Fin (suffixCollapseSeq p k) (suffixCollapseSeq p' k) := by
  have hk0 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htail_km1 : ∀ f : ℕ → ℝ, Summable f →
      (∑' j : ℕ, f (k - 1 + j)) = f (k - 1) + f k + ∑' j : ℕ, f (k + 1 + j) := by
    intro f hsf
    have h1 := tsum_nat_add_eq_add_succ hsf (k - 1)
    have h2 := tsum_nat_add_eq_add_succ hsf k
    have h1' : (∑' j : ℕ, f (k - 1 + j)) = f (k - 1) + ∑' j : ℕ, f (k + j) := by
      simpa only [add_zero, hk0, add_assoc] using h1
    have h2' : (∑' j : ℕ, f (k + j)) = f k + ∑' j : ℕ, f (k + 1 + j) := by
      simpa only [add_zero, add_assoc] using h2
    linarith
  have htail_k : ∀ f : ℕ → ℝ, Summable f →
      (∑' j : ℕ, f (k + j)) = f k + ∑' j : ℕ, f (k + 1 + j) := by
    intro f hsf
    have h2 := tsum_nat_add_eq_add_succ hsf k
    simpa only [add_zero, add_assoc] using h2
  ext m; fin_cases m
  · simp only [Fin.zero_eta, suffixCollapseEllOne_apply_zero, vecV4EllOne_apply,
      suffixWeightInf_def, htail_km1 p hsum, htail_km1 p' hsum', vecV4Fin_apply,
      suffixWeight_three_zero, suffixCollapseSeq_zero, suffixCollapseSeq_one,
      suffixCollapseSeq_two]; ring
  · simp only [Fin.mk_one, suffixCollapseEllOne_apply_one, vecV4EllOne_apply, suffixWeightInf_def,
      htail_k p hsum, htail_k p' hsum', vecV4Fin_apply, suffixWeight_three_one,
      suffixCollapseSeq_one, suffixCollapseSeq_two]; ring
  · simp only [Fin.reduceFinMk, suffixCollapseEllOne_apply_two, vecV4EllOne_apply,
      tsum_suffixWeightInf_nat_add hp hp' hsum hsum' (k + 1), vecV4Fin_apply,
      suffixWeight_three_two, suffixCollapseSeq_two]

/-! ### Proposition 4(a) (`PON4` a) and sharp non-degeneracy analysis -/

private theorem linearIndependent_of_scalarTriple_ne_zero
    {u v w : EuclideanSpace ℝ (Fin 3)} (hst : scalarTriple u v w ≠ 0) :
    LinearIndependent ℝ ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have hst0 : scalarTriple u v (g 0 • u + g 1 • v + g 2 • w) = 0 := by
    rw [hg]; simp only [scalarTriple_def, PiLp.zero_apply]; ring
  rw [scalarTriple_add_right, scalarTriple_add_right, scalarTriple_smul_right,
    scalarTriple_smul_right, scalarTriple_smul_right, scalarTriple_self_left,
    scalarTriple_self_right] at hst0
  have hg2 : g 2 = 0 := by
    have hmul : g 2 * scalarTriple u v w = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hst
  have e0 : g 0 * u 0 + g 1 * v 0 = 0 := by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hg2,
      zero_mul, add_zero] at h0
    exact h0
  have e1 : g 0 * u 1 + g 1 * v 1 = 0 := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hg2,
      zero_mul, add_zero] at h1
    exact h1
  have e2 : g 0 * u 2 + g 1 * v 2 = 0 := by
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hg2,
      zero_mul, add_zero] at h2
    exact h2
  have hg0 : g 0 = 0 := by
    have hmul : g 0 * scalarTriple u v w = 0 := by
      simp only [scalarTriple_def]
      linear_combination (v 1 * w 2 - v 2 * w 1) * e0 -
        (v 0 * w 2 - v 2 * w 0) * e1 + (v 0 * w 1 - v 1 * w 0) * e2
    exact (mul_eq_zero.mp hmul).resolve_right hst
  have hg1 : g 1 = 0 := by
    have hmul : g 1 * scalarTriple u v w = 0 := by
      simp only [scalarTriple_def]
      linear_combination -(u 1 * w 2 - u 2 * w 1) * e0 +
        (u 0 * w 2 - u 2 * w 0) * e1 - (u 0 * w 1 - u 1 * w 0) * e2
    exact (mul_eq_zero.mp hmul).resolve_right hst
  intro i; fin_cases i <;> assumption

private theorem vecV4EllOne_mem_span_v123 {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p') :
    let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
    let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
    vecV4EllOne hp₀ hp'₀ hsum hsum' ∈
      Submodule.span ℝ
        ({vecV1EllOne hp₀ hsum, vecV2EllOne hp'₀ hsum',
          vecV3EllOne hp₀ hp'₀ hsum hsum'} : Set EllOne) := by
  intro hp₀ hp'₀
  have hv1 : vecV1EllOne hp₀ hsum ∈ Submodule.span ℝ
      ({vecV1EllOne hp₀ hsum, vecV2EllOne hp'₀ hsum',
        vecV3EllOne hp₀ hp'₀ hsum hsum'} : Set EllOne) := Submodule.subset_span (by simp)
  have hv2 : vecV2EllOne hp'₀ hsum' ∈ Submodule.span ℝ
      ({vecV1EllOne hp₀ hsum, vecV2EllOne hp'₀ hsum',
        vecV3EllOne hp₀ hp'₀ hsum hsum'} : Set EllOne) := Submodule.subset_span (by simp)
  have hv3 : vecV3EllOne hp₀ hp'₀ hsum hsum' ∈ Submodule.span ℝ
      ({vecV1EllOne hp₀ hsum, vecV2EllOne hp'₀ hsum',
        vecV3EllOne hp₀ hp'₀ hsum hsum'} : Set EllOne) := Submodule.subset_span (by simp)
  rw [eq_sub_of_add_eq' (vecV3EllOne_add_vecV4EllOne hp₀ hp'₀ hsum hsum')]
  exact sub_mem (add_mem (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)) hv3

/-- **Proposition 4(a), forward direction for `𝒜'` (`PON4`, `main.tex`, lines 476–482)**:
unconditionally, whenever `k ≥ 1` and `Δ_k ≠ 0`, every `x ∈ AreaAttainableQ1EllOne p p'`
satisfies `(9)` for all `i ∉ {k - 1, k, k + 1}` and projects under `prefixCollapseEllOne k`
into `AreaAttainableQ1Fin 3 (prefixCollapseSeq p k) (prefixCollapseSeq p' k)`. -/
theorem prop_four_a_q1_forward {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) (hdelta : deltaAt p p' k ≠ 0) {x : EllOne}
    (hx : x ∈ AreaAttainableQ1EllOne p p') :
    (∀ i : ℕ, i ≠ k - 1 → i ≠ k → i ≠ k + 1 → hyperplane9At p p' (fun j ↦ x j) k i) ∧
    prefixCollapseEllOne k x ∈
      AreaAttainableQ1Fin 3 (prefixCollapseSeq p k) (prefixCollapseSeq p' k) := by
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  rw [areaAttainableQ1EllOne_eq_openTrihedralAngle hp₀ hp'₀ hsum hsum' hP hP'] at hx
  rcases hx with ⟨a, b, c, ha, hb, hc, rfl⟩
  have hsp : subspace9EllOne p p' k = Submodule.span ℝ
      ({vecV1EllOne hp₀ hsum, vecV2EllOne hp'₀ hsum',
        vecV3EllOne hp₀ hp'₀ hsum hsum'} : Set EllOne) :=
    subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' hk hdelta
  have hmem9 : a • vecV1EllOne hp₀ hsum + b • vecV2EllOne hp'₀ hsum' +
      c • vecV3EllOne hp₀ hp'₀ hsum hsum' ∈ subspace9EllOne p p' k := by
    rw [hsp]
    exact add_mem (add_mem (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
  refine ⟨(mem_subspace9EllOne_iff p p' k _).mp hmem9, ?_⟩
  rw [areaAttainableQ1Fin_eq_openTrihedralAngle (prefixCollapseSeq_pos hp hk)
    (prefixCollapseSeq_pos hp' hk)]
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  simp only [map_add, map_smul, prefixCollapseEllOne_vecV1EllOne,
    prefixCollapseEllOne_vecV2EllOne, prefixCollapseEllOne_vecV3EllOne]

/-- **Proposition 4(a), sharp equivalence for `𝒜'` (`PON4`, `main.tex`, lines 476–482)**:
when `k ≥ 1`, `Δ_k ≠ 0`, and the collapsed `3`-term determinant
`Δ(prefixCollapseSeq p k, prefixCollapseSeq p' k) ≠ 0` (which is automatic for `k = 1` and
necessary for `k ≥ 2`), `x ∈ AreaAttainableQ1EllOne p p'` holds if and only if `(9)` holds
for all `i ∉ {k - 1, k, k + 1}` and `prefixCollapseEllOne k x` lies in
`AreaAttainableQ1Fin 3 (prefixCollapseSeq p k) (prefixCollapseSeq p' k)`. -/
theorem prop_four_a_q1_iff {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) (hdelta : deltaAt p p' k ≠ 0)
    (hdelta_red : delta3 (prefixCollapseSeq p k) (prefixCollapseSeq p' k) ≠ 0)
    (x : EllOne) :
    x ∈ AreaAttainableQ1EllOne p p' ↔
      (∀ i : ℕ, i ≠ k - 1 → i ≠ k → i ≠ k + 1 → hyperplane9At p p' (fun j ↦ x j) k i) ∧
      prefixCollapseEllOne k x ∈
        AreaAttainableQ1Fin 3 (prefixCollapseSeq p k) (prefixCollapseSeq p' k) := by
  refine ⟨prop_four_a_q1_forward hp hp' hsum hsum' hk hdelta, ?_⟩
  rintro ⟨h9, hproj⟩
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  have hx9 : x ∈ subspace9EllOne p p' k := (mem_subspace9EllOne_iff p p' k x).mpr h9
  rw [subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' hk hdelta] at hx9
  rcases Submodule.mem_span_triple.mp hx9 with ⟨a, b, c, rfl⟩
  rw [areaAttainableQ1Fin_eq_openTrihedralAngle (prefixCollapseSeq_pos hp hk)
    (prefixCollapseSeq_pos hp' hk)] at hproj
  rcases hproj with ⟨a', b', c', ha', hb', hc', hproj_eq⟩
  simp only [map_add, map_smul, prefixCollapseEllOne_vecV1EllOne,
    prefixCollapseEllOne_vecV2EllOne, prefixCollapseEllOne_vecV3EllOne] at hproj_eq
  have hli : LinearIndependent ℝ
      ![vecV1Fin (prefixCollapseSeq p k), vecV2Fin (prefixCollapseSeq p' k),
        vecV3Fin (prefixCollapseSeq p k) (prefixCollapseSeq p' k)] :=
    linearIndependent_of_scalarTriple_ne_zero (by
      rw [scalarTriple_v1_v2_v3]; exact neg_ne_zero.mpr hdelta_red)
  have hcomb0 : (a - a') • vecV1Fin (prefixCollapseSeq p k) +
      (b - b') • vecV2Fin (prefixCollapseSeq p' k) +
      (c - c') • vecV3Fin (prefixCollapseSeq p k) (prefixCollapseSeq p' k) = 0 := by
    calc _ = (a • vecV1Fin (prefixCollapseSeq p k) + b • vecV2Fin (prefixCollapseSeq p' k) +
              c • vecV3Fin (prefixCollapseSeq p k) (prefixCollapseSeq p' k)) -
            (a' • vecV1Fin (prefixCollapseSeq p k) + b' • vecV2Fin (prefixCollapseSeq p' k) +
              c' • vecV3Fin (prefixCollapseSeq p k) (prefixCollapseSeq p' k)) := by module
      _ = 0 := sub_eq_zero.mpr hproj_eq
  have hfun : ∑ m : Fin 3, (![a - a', b - b', c - c'] m) •
      (![vecV1Fin (prefixCollapseSeq p k), vecV2Fin (prefixCollapseSeq p' k),
        vecV3Fin (prefixCollapseSeq p k) (prefixCollapseSeq p' k)] m) = 0 := by
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_assoc] using hcomb0
  have hcoeffs := Fintype.linearIndependent_iff.mp hli ![a - a', b - b', c - c'] hfun
  have ha_eq : a = a' := sub_eq_zero.mp (hcoeffs 0)
  have hb_eq : b = b' := sub_eq_zero.mp (hcoeffs 1)
  have hc_eq : c = c' := sub_eq_zero.mp (hcoeffs 2)
  rw [areaAttainableQ1EllOne_eq_openTrihedralAngle hp₀ hp'₀ hsum hsum' hP hP']
  exact ⟨a, b, c, ha_eq ▸ ha', hb_eq ▸ hb', hc_eq ▸ hc', rfl⟩

/-- When `k = 1` (1-indexed `k = 2`), `prefixCollapseSeq p 1 = ![p 0, p 1, p 2]` preserves `Δ_1`,
so Proposition 4(a) for `𝒜'` holds with no additional non-degeneracy assumption. -/
theorem prop_four_a_q1_iff_of_eq_one {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hdelta : deltaAt p p' 1 ≠ 0) (x : EllOne) :
    x ∈ AreaAttainableQ1EllOne p p' ↔
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → hyperplane9At p p' (fun j ↦ x j) 1 i) ∧
      prefixCollapseEllOne 1 x ∈
        AreaAttainableQ1Fin 3 (prefixCollapseSeq p 1) (prefixCollapseSeq p' 1) := by
  have hred : delta3 (prefixCollapseSeq p 1) (prefixCollapseSeq p' 1) ≠ 0 := by
    rwa [delta3_prefixCollapseSeq_one]
  exact prop_four_a_q1_iff hp hp' hsum hsum' le_rfl hdelta hred x

/-- **Proposition 4(a), forward direction for `𝒜''` (`PON4`, `main.tex`, lines 484–490)**:
unconditionally, whenever `k ≥ 1` and `Δ_k ≠ 0`, every `x ∈ AreaAttainableQ2EllOne p p'`
satisfies `(9)` for all `i ∉ {k - 1, k, k + 1}` and projects under `suffixCollapseEllOne k`
into `AreaAttainableQ2Fin 3 (suffixCollapseSeq p k) (suffixCollapseSeq p' k)`. -/
theorem prop_four_a_q2_forward {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) (hdelta : deltaAt p p' k ≠ 0) {x : EllOne}
    (hx : x ∈ AreaAttainableQ2EllOne p p') :
    (∀ i : ℕ, i ≠ k - 1 → i ≠ k → i ≠ k + 1 → hyperplane9At p p' (fun j ↦ x j) k i) ∧
    suffixCollapseEllOne k x ∈
      AreaAttainableQ2Fin 3 (suffixCollapseSeq p k) (suffixCollapseSeq p' k) := by
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  rw [areaAttainableQ2EllOne_eq_openTrihedralAngle hp₀ hp'₀ hsum hsum' hP hP'] at hx
  rcases hx with ⟨a, b, c, ha, hb, hc, rfl⟩
  have hsp : subspace9EllOne p p' k = Submodule.span ℝ
      ({vecV1EllOne hp₀ hsum, vecV2EllOne hp'₀ hsum',
        vecV3EllOne hp₀ hp'₀ hsum hsum'} : Set EllOne) :=
    subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' hk hdelta
  have hv4 : vecV4EllOne hp₀ hp'₀ hsum hsum' ∈ subspace9EllOne p p' k := by
    rw [hsp]; exact vecV4EllOne_mem_span_v123 hp hp' hsum hsum'
  have hmem9 : a • vecV1EllOne hp₀ hsum + b • vecV2EllOne hp'₀ hsum' +
      c • vecV4EllOne hp₀ hp'₀ hsum hsum' ∈ subspace9EllOne p p' k := by
    refine add_mem (add_mem (Submodule.smul_mem _ a ?_) (Submodule.smul_mem _ b ?_))
      (Submodule.smul_mem _ c hv4)
    · rw [hsp]; exact Submodule.subset_span (by simp)
    · rw [hsp]; exact Submodule.subset_span (by simp)
  refine ⟨(mem_subspace9EllOne_iff p p' k _).mp hmem9, ?_⟩
  rw [areaAttainableQ2Fin_eq_openTrihedralAngle (suffixCollapseSeq_pos hp hsum k)
    (suffixCollapseSeq_pos hp' hsum' k)]
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  simp only [map_add, map_smul, suffixCollapseEllOne_vecV1EllOne,
    suffixCollapseEllOne_vecV2EllOne, suffixCollapseEllOne_vecV4EllOne hp₀ hp'₀ hsum hsum' hk]

/-- **Proposition 4(a), sharp equivalence for `𝒜''` (`PON4`, `main.tex`, lines 484–490)**:
when `k ≥ 1`, `Δ_k ≠ 0`, and the collapsed `3`-term determinant
`Δ(suffixCollapseSeq p k, suffixCollapseSeq p' k) ≠ 0`, `x ∈ AreaAttainableQ2EllOne p p'` holds
if and only if `(9)` holds for all `i ∉ {k - 1, k, k + 1}` and `suffixCollapseEllOne k x` lies in
`AreaAttainableQ2Fin 3 (suffixCollapseSeq p k) (suffixCollapseSeq p' k)`. -/
theorem prop_four_a_q2_iff {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) (hdelta : deltaAt p p' k ≠ 0)
    (hdelta_red : delta3 (suffixCollapseSeq p k) (suffixCollapseSeq p' k) ≠ 0)
    (x : EllOne) :
    x ∈ AreaAttainableQ2EllOne p p' ↔
      (∀ i : ℕ, i ≠ k - 1 → i ≠ k → i ≠ k + 1 → hyperplane9At p p' (fun j ↦ x j) k i) ∧
      suffixCollapseEllOne k x ∈
        AreaAttainableQ2Fin 3 (suffixCollapseSeq p k) (suffixCollapseSeq p' k) := by
  refine ⟨prop_four_a_q2_forward hp hp' hsum hsum' hk hdelta, ?_⟩
  rintro ⟨h9, hproj⟩
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  have hx9 : x ∈ subspace9EllOne p p' k := (mem_subspace9EllOne_iff p p' k x).mpr h9
  rw [subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' hk hdelta] at hx9
  rcases Submodule.mem_span_triple.mp hx9 with ⟨a₀, b₀, c₀, rfl⟩
  have hv3_eq : vecV3EllOne hp₀ hp'₀ hsum hsum' =
      (∑' j, p' j) • vecV1EllOne hp₀ hsum + (∑' j, p j) • vecV2EllOne hp'₀ hsum' -
      vecV4EllOne hp₀ hp'₀ hsum hsum' :=
    eq_sub_of_add_eq (vecV3EllOne_add_vecV4EllOne hp₀ hp'₀ hsum hsum')
  set a := a₀ + c₀ * ∑' j, p' j
  set b := b₀ + c₀ * ∑' j, p j
  set c := -c₀
  have hx_comb : a₀ • vecV1EllOne hp₀ hsum + b₀ • vecV2EllOne hp'₀ hsum' +
      c₀ • vecV3EllOne hp₀ hp'₀ hsum hsum' =
      a • vecV1EllOne hp₀ hsum + b • vecV2EllOne hp'₀ hsum' +
      c • vecV4EllOne hp₀ hp'₀ hsum hsum' := by
    rw [hv3_eq]; dsimp [a, b, c]; module
  rw [hx_comb] at hproj ⊢
  rw [areaAttainableQ2Fin_eq_openTrihedralAngle (suffixCollapseSeq_pos hp hsum k)
    (suffixCollapseSeq_pos hp' hsum' k)] at hproj
  rcases hproj with ⟨a', b', c', ha', hb', hc', hproj_eq⟩
  simp only [map_add, map_smul, suffixCollapseEllOne_vecV1EllOne,
    suffixCollapseEllOne_vecV2EllOne, suffixCollapseEllOne_vecV4EllOne hp₀ hp'₀ hsum hsum' hk]
    at hproj_eq
  have hli : LinearIndependent ℝ
      ![vecV1Fin (suffixCollapseSeq p k), vecV2Fin (suffixCollapseSeq p' k),
        vecV4Fin (suffixCollapseSeq p k) (suffixCollapseSeq p' k)] :=
    linearIndependent_of_scalarTriple_ne_zero (by
      rw [scalarTriple_v1_v2_v4]; exact hdelta_red)
  have hcomb0 : (a - a') • vecV1Fin (suffixCollapseSeq p k) +
      (b - b') • vecV2Fin (suffixCollapseSeq p' k) +
      (c - c') • vecV4Fin (suffixCollapseSeq p k) (suffixCollapseSeq p' k) = 0 := by
    calc _ = (a • vecV1Fin (suffixCollapseSeq p k) + b • vecV2Fin (suffixCollapseSeq p' k) +
              c • vecV4Fin (suffixCollapseSeq p k) (suffixCollapseSeq p' k)) -
            (a' • vecV1Fin (suffixCollapseSeq p k) + b' • vecV2Fin (suffixCollapseSeq p' k) +
              c' • vecV4Fin (suffixCollapseSeq p k) (suffixCollapseSeq p' k)) := by module
      _ = 0 := sub_eq_zero.mpr hproj_eq
  have hfun : ∑ m : Fin 3, (![a - a', b - b', c - c'] m) •
      (![vecV1Fin (suffixCollapseSeq p k), vecV2Fin (suffixCollapseSeq p' k),
        vecV4Fin (suffixCollapseSeq p k) (suffixCollapseSeq p' k)] m) = 0 := by
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_assoc] using hcomb0
  have hcoeffs := Fintype.linearIndependent_iff.mp hli ![a - a', b - b', c - c'] hfun
  have ha_eq : a = a' := sub_eq_zero.mp (hcoeffs 0)
  have hb_eq : b = b' := sub_eq_zero.mp (hcoeffs 1)
  have hc_eq : c = c' := sub_eq_zero.mp (hcoeffs 2)
  rw [areaAttainableQ2EllOne_eq_openTrihedralAngle hp₀ hp'₀ hsum hsum' hP hP']
  exact ⟨a, b, c, ha_eq ▸ ha', hb_eq ▸ hb', hc_eq ▸ hc', rfl⟩

/-- Explicit `ℓ¹` counterexample to the unconditioned converse of Proposition 4(a) for `𝒜'` at
`k = 2` (1-indexed `k = 3`): `p = (1/2, 1/2, 1, 3, 2⁻⁴, ...)` and
`p' = (2/7, 1, 1, 2, 2⁻⁴, ...)` have `Δ_2 = 3 ≠ 0`, while the collapsed `3`-term determinant
`Δ((1, 1, 3), (9/7, 1, 2)) = 0`; thus `x = v₁ + v₂ ∈ 𝒜_∥` satisfies `(9)` for all
`i ∉ {1, 2, 3}` and projects into `𝒜'_{ℝ³}`, yet `x ∉ 𝒜'_{ℓ¹}`. -/
theorem prop_four_a_q1_counterexample :
    ∃ (p p' : ℕ → ℝ), (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
      Summable p ∧ Summable p' ∧ ∃ x : EllOne,
      deltaAt p p' 2 ≠ 0 ∧
      (∀ i : ℕ, i ≠ 1 → i ≠ 2 → i ≠ 3 → hyperplane9At p p' (fun j ↦ x j) 2 i) ∧
      prefixCollapseEllOne 2 x ∈
        AreaAttainableQ1Fin 3 (prefixCollapseSeq p 2) (prefixCollapseSeq p' 2) ∧
      x ∉ AreaAttainableQ1EllOne p p' := by
  let p : ℕ → ℝ := fun j ↦ match j with
    | 0 => 1 / 2
    | 1 => 1 / 2
    | 2 => 1
    | 3 => 3
    | n + 4 => (1 / 2 : ℝ) ^ (n + 4)
  let p' : ℕ → ℝ := fun j ↦ match j with
    | 0 => 2 / 7
    | 1 => 1
    | 2 => 1
    | 3 => 2
    | n + 4 => (1 / 2 : ℝ) ^ (n + 4)
  have hp : ∀ i, 0 < p i := by
    intro i; rcases i with _ | _ | _ | _ | n <;> dsimp [p] <;> positivity
  have hp' : ∀ i, 0 < p' i := by
    intro i; rcases i with _ | _ | _ | _ | n <;> dsimp [p'] <;> positivity
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable p := by
    rw [← summable_nat_add_iff 4]
    simpa only [p, add_comm 4] using (summable_nat_add_iff 4).mpr hgeom
  have hsum' : Summable p' := by
    rw [← summable_nat_add_iff 4]
    simpa only [p', add_comm 4] using (summable_nat_add_iff 4).mpr hgeom
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  let x : EllOne := vecV1EllOne hp₀ hsum + vecV2EllOne hp'₀ hsum'
  have hdelta2 : deltaAt p p' 2 ≠ 0 := by
    simp only [deltaAt_def, p, p']; norm_num
  have h9 : ∀ i : ℕ, i ≠ 1 → i ≠ 2 → i ≠ 3 → hyperplane9At p p' (fun j ↦ x j) 2 i := by
    have hsp := subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' (by omega : 1 ≤ 2) hdelta2
    have hx9 : x ∈ subspace9EllOne p p' 2 := by
      rw [hsp]; exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    exact (mem_subspace9EllOne_iff p p' 2 x).mp hx9
  have hproj : prefixCollapseEllOne 2 x ∈
      AreaAttainableQ1Fin 3 (prefixCollapseSeq p 2) (prefixCollapseSeq p' 2) := by
    rw [areaAttainableQ1Fin_eq_openTrihedralAngle (prefixCollapseSeq_pos hp (by omega))
      (prefixCollapseSeq_pos hp' (by omega))]
    refine ⟨7 / 25, 149 / 100, 7 / 100, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [x, map_add, prefixCollapseEllOne_vecV1EllOne, prefixCollapseEllOne_vecV2EllOne]
    ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply, prefixWeight_three_zero,
        prefixWeight_three_one, prefixWeight_three_two, prefixCollapseSeq_zero,
        prefixCollapseSeq_one, prefixCollapseSeq_two, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, p, p'] <;>
      norm_num
  have hnot : x ∉ AreaAttainableQ1EllOne p p' := by
    have hdelta1 : deltaAt p p' 1 ≠ 0 := by
      simp only [deltaAt_def, p, p']; norm_num
    intro hx1
    have hproj2 := (prop_four_a_q1_forward hp hp' hsum hsum' le_rfl hdelta1 hx1).2
    rw [areaAttainableQ1Fin_eq_openTrihedralAngle (prefixCollapseSeq_pos hp le_rfl)
      (prefixCollapseSeq_pos hp' le_rfl)] at hproj2
    rcases hproj2 with ⟨a, b, c, _, _, hc, heq⟩
    simp only [x, map_add, prefixCollapseEllOne_vecV1EllOne,
      prefixCollapseEllOne_vecV2EllOne] at heq
    have hst := congrArg
      (scalarTriple (vecV1Fin (prefixCollapseSeq p 1)) (vecV2Fin (prefixCollapseSeq p' 1))) heq
    simp only [scalarTriple_add_right, scalarTriple_smul_right, scalarTriple_self_left,
      scalarTriple_self_right, scalarTriple_v1_v2_v3, mul_zero, zero_add] at hst
    have hdel3 : delta3 (prefixCollapseSeq p 1) (prefixCollapseSeq p' 1) ≠ 0 := by
      rwa [delta3_prefixCollapseSeq_one]
    exact hdel3 (neg_eq_zero.mp ((mul_eq_zero.mp hst.symm).resolve_left (ne_of_gt hc)))
  exact ⟨p, p', hp, hp', hsum, hsum', x, hdelta2, h9, hproj, hnot⟩

/-- Explicit `ℓ¹` counterexample to the unconditioned converse of Proposition 4(a) for `𝒜''` even
at `k = 1` (1-indexed `k = 2`): `p = (2, 1, (3/10)·2⁻ⁿ)` and `p' = (1, 1, (1/2)·2⁻ⁿ)` have
`Δ_1 = 3/20 ≠ 0`, while the collapsed `3`-term determinant `Δ((2, 1, 3/5), (1, 1, 1)) = 0`; thus
`x = v₁ + v₂ ∈ 𝒜_∥` satisfies `(9)` for all `i ∉ {0, 1, 2}` and projects into `𝒜''_{ℝ³}`, yet
`x ∉ 𝒜''_{ℓ¹}`. -/
theorem prop_four_a_q2_counterexample :
    ∃ (p p' : ℕ → ℝ), (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
      Summable p ∧ Summable p' ∧ ∃ x : EllOne,
      deltaAt p p' 1 ≠ 0 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → hyperplane9At p p' (fun j ↦ x j) 1 i) ∧
      suffixCollapseEllOne 1 x ∈
        AreaAttainableQ2Fin 3 (suffixCollapseSeq p 1) (suffixCollapseSeq p' 1) ∧
      x ∉ AreaAttainableQ2EllOne p p' := by
  let p : ℕ → ℝ := fun j ↦ match j with
    | 0 => 2
    | 1 => 1
    | n + 2 => (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ n
  let p' : ℕ → ℝ := fun j ↦ match j with
    | 0 => 1
    | 1 => 1
    | n + 2 => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n
  have hp : ∀ i, 0 < p i := by
    intro i; rcases i with _ | _ | n <;> dsimp [p] <;> positivity
  have hp' : ∀ i, 0 < p' i := by
    intro i; rcases i with _ | _ | n <;> dsimp [p'] <;> positivity
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable p := by
    rw [← summable_nat_add_iff 2]
    have hshift : (fun n : ℕ ↦ p (n + 2)) = fun n : ℕ ↦ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ n := rfl
    rw [hshift]; exact hgeom.mul_left _
  have hsum' : Summable p' := by
    rw [← summable_nat_add_iff 2]
    have hshift : (fun n : ℕ ↦ p' (n + 2)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := rfl
    rw [hshift]; exact hgeom.mul_left _
  have htail_p : (∑' j : ℕ, p (2 + j)) = 3 / 5 := by
    have hshift : (fun j : ℕ ↦ p (2 + j)) = fun j : ℕ ↦ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ j := by
      ext j; simp only [add_comm 2 j, p]
    rw [hshift, tsum_mul_left, tsum_geometric_two]; norm_num
  have htail_p' : (∑' j : ℕ, p' (2 + j)) = 1 := by
    have hshift : (fun j : ℕ ↦ p' (2 + j)) = fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
      ext j; simp only [add_comm 2 j, p']
    rw [hshift, tsum_mul_left, tsum_geometric_two]; norm_num
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  let x : EllOne := vecV1EllOne hp₀ hsum + vecV2EllOne hp'₀ hsum'
  have hdelta1 : deltaAt p p' 1 ≠ 0 := by
    simp only [deltaAt_def, p, p']; norm_num
  have h9 : ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → hyperplane9At p p' (fun j ↦ x j) 1 i := by
    have hsp := subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' le_rfl hdelta1
    have hx9 : x ∈ subspace9EllOne p p' 1 := by
      rw [hsp]; exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    exact (mem_subspace9EllOne_iff p p' 1 x).mp hx9
  have hproj : suffixCollapseEllOne 1 x ∈
      AreaAttainableQ2Fin 3 (suffixCollapseSeq p 1) (suffixCollapseSeq p' 1) := by
    rw [areaAttainableQ2Fin_eq_openTrihedralAngle (suffixCollapseSeq_pos hp hsum 1)
      (suffixCollapseSeq_pos hp' hsum' 1)]
    refine ⟨1 / 2, 31 / 25, 1 / 10, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [x, map_add, suffixCollapseEllOne_vecV1EllOne, suffixCollapseEllOne_vecV2EllOne]
    ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vecV1Fin_apply, vecV2Fin_apply, vecV4Fin_apply, suffixWeight_three_zero,
        suffixWeight_three_one, suffixWeight_three_two, suffixCollapseSeq_zero,
        suffixCollapseSeq_one, suffixCollapseSeq_two, Nat.sub_self, Nat.reduceAdd,
        htail_p, htail_p', p, p'] <;>
      norm_num
  have hnot : x ∉ AreaAttainableQ2EllOne p p' := by
    have h1_p : (∑' j : ℕ, p (1 + j)) = 8 / 5 := by
      have h := tsum_nat_add_eq_add_succ hsum 1
      simp only [Nat.reduceAdd, htail_p, p] at h; linarith
    have h0_p : (∑' j : ℕ, p (0 + j)) = 18 / 5 := by
      have hp0 : p 0 = 2 := rfl
      have h := tsum_nat_add_eq_add_succ hsum 0
      simp only [Nat.reduceAdd, h1_p, hp0] at h
      linarith
    have h1_p' : (∑' j : ℕ, p' (1 + j)) = 2 := by
      have h := tsum_nat_add_eq_add_succ hsum' 1
      simp only [Nat.reduceAdd, htail_p', p'] at h; linarith
    have h0_p' : (∑' j : ℕ, p' (0 + j)) = 3 := by
      have hp'0 : p' 0 = 1 := rfl
      have h := tsum_nat_add_eq_add_succ hsum' 0
      simp only [Nat.reduceAdd, h1_p', hp'0] at h
      linarith
    intro hx2
    rw [areaAttainableQ2EllOne_eq_openTrihedralAngle hp₀ hp'₀ hsum hsum' hP hP'] at hx2
    rcases hx2 with ⟨a, b, c, _, _, hc, heq⟩
    have e0 := congrArg (fun z : EllOne ↦ z 0) heq
    have e1 := congrArg (fun z : EllOne ↦ z 1) heq
    have e2 := congrArg (fun z : EllOne ↦ z 2) heq
    simp only [x, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecV1EllOne_apply, vecV2EllOne_apply, vecV4EllOne_apply, suffixWeightInf_def,
      h0_p, h1_p, htail_p, h0_p', h1_p', htail_p', p, p'] at e0 e1 e2
    linarith
  exact ⟨p, p', hp, hp', hsum, hsum', x, hdelta1, h9, hproj, hnot⟩

/-! ### Proposition 4(b) (`PON4` b), case (b) formulas, and Corollary 4 (`CON4`) -/

/-- **Proposition 4(b) (`PON4`, `main.tex`, lines 491–500)**: when `Δ_k = 0` for all `k ≥ 1`,
a sequence `x : EllOne` belongs to `AreaAttainableEllOne p p'` if and only if `x 0 > 0`,
`(5)` or `(6)` holds for all `i ≥ 1`, and
`Σ₂ / Σ₁ < x 1 / x 0 < (p₁ p'₁ + p₁ p'₀ + p'₁ p₀)/(p₀ p'₀)`, where
`Σ₁ = suffixWeightInf p p' 0` and `Σ₂ = suffixWeightInf p p' 1`. -/
theorem prop_four_b {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hdelta : ∀ k, 1 ≤ k → deltaAt p p' k = 0) (x : EllOne) :
    x ∈ AreaAttainableEllOne p p' ↔
      0 < x 0 ∧
      (¬ IsProportionalSeq p p' → ∀ i : ℕ, 1 ≤ i → hyperplane5At p p' (fun j ↦ x j) i) ∧
      (IsProportionalSeq p p' → ∀ i : ℕ, 1 ≤ i → hyperplane6At p (fun j ↦ x j) i) ∧
      suffixWeightInf p p' 1 / suffixWeightInf p p' 0 < x 1 / x 0 ∧
      x 1 / x 0 < (p 1 * p' 1 + p 1 * p' 0 + p' 1 * p 0) / (p 0 * p' 0) := by
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  let v₃ := vecV3EllOne hp₀ hp'₀ hsum hsum'; let v₄ := vecV4EllOne hp₀ hp'₀ hsum hsum'
  obtain ⟨hatt, _, hnp_all, hp_all⟩ := prop_three_b hp hp' hsum hsum' hdelta
  have hs0 : seqPrefixWeight p p' 0 = p 0 * p' 0 := by simp [seqPrefixWeight_def]; ring
  have hs1 : seqPrefixWeight p p' 1 = p 1 * p' 1 + p 1 * p' 0 + p' 1 * p 0 := by
    simp [seqPrefixWeight_def, Finset.sum_range_succ]; ring
  have hs0_pos : 0 < seqPrefixWeight p p' 0 := seqPrefixWeight_pos hp hp' 0
  have ht0_pos : 0 < suffixWeightInf p p' 0 := suffixWeightInf_pos hp hp' hsum hsum' 0
  have hD_pos : 0 < suffixWeightInf p p' 0 * seqPrefixWeight p p' 1 -
      seqPrefixWeight p p' 0 * suffixWeightInf p p' 1 :=
    det_weights_zero_one_pos hp hp' hsum hsum'
  constructor
  · intro hx
    have hx_sub5 : ¬ IsProportionalSeq p p' → x ∈ subspace5EllOne p p' :=
      fun hnp ↦ (hnp_all hnp).2.1 hx
    have hx_sub6 : IsProportionalSeq p p' → x ∈ subspace6EllOne p :=
      fun hpr ↦ (hp_all hpr).2.1 hx
    rw [hatt] at hx
    rcases hx with ⟨α, β, hα, hβ, rfl⟩
    have hx0 : 0 < (α • v₃ + β • v₄) 0 := by
      simp only [v₃, v₄, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecV3EllOne_apply, vecV4EllOne_apply]
      nlinarith
    refine ⟨hx0,
      fun hnp ↦ (mem_subspace5EllOne_iff p p' _).mp (hx_sub5 hnp),
      fun hpr ↦ (mem_subspace6EllOne_iff p _).mp (hx_sub6 hpr), ?_, ?_⟩
    · rw [div_lt_div_iff₀ ht0_pos hx0]
      simp only [v₃, v₄, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecV3EllOne_apply, vecV4EllOne_apply]
      nlinarith
    · rw [← hs0, ← hs1, div_lt_div_iff₀ hx0 hs0_pos]
      simp only [v₃, v₄, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecV3EllOne_apply, vecV4EllOne_apply]
      nlinarith
  · rintro ⟨hx0, h5, h6, hlow, hhigh⟩
    have hx_span : x ∈ Submodule.span ℝ ({v₃, v₄} : Set EllOne) := by
      by_cases hpr : IsProportionalSeq p p'
      · rw [← (hp_all hpr).2.2.1, mem_subspace6EllOne_iff]; exact h6 hpr
      · rw [← (hnp_all hpr).2.2.1, mem_subspace5EllOne_iff]; exact h5 hpr
    rcases Submodule.mem_span_pair.mp hx_span with ⟨α, β, hab⟩
    have he0 := congrArg (fun z : EllOne ↦ z 0) hab
    have he1 := congrArg (fun z : EllOne ↦ z 1) hab
    simp only [v₃, v₄, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecV3EllOne_apply, vecV4EllOne_apply] at he0 he1
    rw [div_lt_div_iff₀ ht0_pos hx0] at hlow
    rw [← hs0, ← hs1, div_lt_div_iff₀ hx0 hs0_pos] at hhigh
    set D := suffixWeightInf p p' 0 * seqPrefixWeight p p' 1 -
      seqPrefixWeight p p' 0 * suffixWeightInf p p' 1
    have hDα : D * α = x 1 * suffixWeightInf p p' 0 - x 0 * suffixWeightInf p p' 1 := by
      dsimp [D]; linear_combination suffixWeightInf p p' 0 * he1 - suffixWeightInf p p' 1 * he0
    have hDβ : D * β = seqPrefixWeight p p' 1 * x 0 - seqPrefixWeight p p' 0 * x 1 := by
      dsimp [D]; linear_combination seqPrefixWeight p p' 1 * he0 - seqPrefixWeight p p' 0 * he1
    have hα : 0 < α := by
      by_contra hle; push Not at hle
      have : D * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD_pos) hle
      linarith
    have hβ : 0 < β := by
      by_contra hle; push Not at hle
      have : D * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD_pos) hle
      linarith
    rw [hatt]; exact ⟨α, β, hα, hβ, hab.symm⟩

/-- Determinant identity and explicit coordinate formula in case (b) (`main.tex`,
lines 505–514): when `Δ_k = 0` for all `k ≥ 1` and `x ∈ AreaAttainableEllOne p p'`, for every
`i : ℕ` the `3 × 3` determinant with rows `(p 0, p 1, p i)`, `(p' 0, p' 1, p' i)`,
`(x 0, x 1, x i)` vanishes, and when `p` and `p'` are not proportional,
`p 1 * p' 0 - p 0 * p' 1 ≠ 0` and
`x i = (x 0 * (p 1 * p' i - p i * p' 1) + x 1 * (p i * p' 0 - p 0 * p' i)) /`
`(p 1 * p' 0 - p 0 * p' 1)`. (The displayed formula at `main.tex`, line 512 has a minor
typographic missing prime in its final term, writing `p_1 p_{i+1}` for `p_1 p'_{i+1}`,
unambiguously determined by expanding the `3 × 3` determinant on lines 506–510.) -/
theorem det3_zero_and_coord_eq_of_prop_four_b {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hdelta : ∀ k, 1 ≤ k → deltaAt p p' k = 0) {x : EllOne}
    (hx : x ∈ AreaAttainableEllOne p p') :
    (∀ i : ℕ, Matrix.det ![![p 0, p 1, p i], ![p' 0, p' 1, p' i], ![x 0, x 1, x i]] = 0) ∧
    (¬ IsProportionalSeq p p' →
      p 1 * p' 0 - p 0 * p' 1 ≠ 0 ∧
      ∀ i : ℕ, x i =
        (x 0 * (p 1 * p' i - p i * p' 1) + x 1 * (p i * p' 0 - p 0 * p' i)) /
          (p 1 * p' 0 - p 0 * p' 1)) := by
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  obtain ⟨hatt, _, hnp_all, hp_all⟩ := prop_three_b hp hp' hsum hsum' hdelta
  by_cases hpr : IsProportionalSeq p p'
  · refine ⟨fun i ↦ ?_, fun hnp ↦ absurd hpr hnp⟩
    have h01 : p 0 * p' 1 = p 1 * p' 0 := hpr 0 1
    have h0i : p 0 * p' i = p i * p' 0 := hpr 0 i
    have h1i : p 1 * p' i = p i * p' 1 := hpr 1 i
    rw [Matrix.det_fin_three (A := ![![p 0, p 1, p i], ![p' 0, p' 1, p' i], ![x 0, x 1, x i]])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination x 0 * h1i - x 1 * h0i + x i * h01
  · have hdet01 : p 1 * p' 0 - p 0 * p' 1 ≠ 0 := by
      rcases deltaAt_eq_zero_inf_dichotomy hp hp' hdelta with hprop | hsm | hsa
      · exact absurd hprop hpr
      · have hlt := hsm zero_lt_one
        rw [div_lt_div_iff₀ (hp' 0) (hp' 1)] at hlt
        linarith
      · have hlt := hsa zero_lt_one
        rw [div_lt_div_iff₀ (hp' 1) (hp' 0)] at hlt
        linarith
    let v₁ := vecV1EllOne hp₀ hsum; let v₂ := vecV2EllOne hp'₀ hsum'
    have hli12 : LinearIndependent ℝ ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have e0 := congrArg (fun z : EllOne ↦ z 0) hg
      have e1 := congrArg (fun z : EllOne ↦ z 1) hg
      simp only [v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one, lp.coeFn_add, lp.coeFn_smul,
        lp.coeFn_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        vecV1EllOne_apply, vecV2EllOne_apply] at e0 e1
      have hg0 : g 0 * (p 1 * p' 0 - p 0 * p' 1) = 0 := by
        linear_combination p' 0 * e1 - p' 1 * e0
      have hg1 : g 1 * (p 1 * p' 0 - p 0 * p' 1) = 0 := by
        linear_combination p 1 * e0 - p 0 * e1
      intro idx; fin_cases idx
      · exact (mul_eq_zero.mp hg0).resolve_right hdet01
      · exact (mul_eq_zero.mp hg1).resolve_right hdet01
    have hsp_le : Submodule.span ℝ ({v₁, v₂} : Set EllOne) ≤ subspace5EllOne p p' := by
      refine Submodule.span_le.mpr ?_
      rintro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [SetLike.mem_coe, mem_subspace5EllOne_iff]
        exact fun i _ ↦ hyperplane5At_left p p' i
      · rw [SetLike.mem_coe, mem_subspace5EllOne_iff]
        exact fun i _ ↦ hyperplane5At_right p p' i
    have hfin_sp : Module.finrank ℝ (Submodule.span ℝ ({v₁, v₂} : Set EllOne)) = 2 := by
      have hrange : ({v₁, v₂} : Set EllOne) = Set.range ![v₁, v₂] := by ext z; simp [or_comm]
      rw [hrange, finrank_span_eq_card hli12, Fintype.card_fin]
    have : FiniteDimensional ℝ (subspace5EllOne p p') :=
      Module.finite_of_finrank_pos (by linarith [(hnp_all hpr).2.2.2])
    have hsp_eq : Submodule.span ℝ ({v₁, v₂} : Set EllOne) = subspace5EllOne p p' :=
      Submodule.eq_of_le_of_finrank_eq hsp_le (hfin_sp.trans (hnp_all hpr).2.2.2.symm)
    have hx_mem : x ∈ Submodule.span ℝ ({v₁, v₂} : Set EllOne) :=
      hsp_eq ▸ (hnp_all hpr).2.1 hx
    rcases Submodule.mem_span_pair.mp hx_mem with ⟨c₁, c₂, hab⟩
    have hcoord : ∀ j : ℕ, x j = c₁ * p j + c₂ * p' j := by
      intro j
      have hj := congrArg (fun z : EllOne ↦ z j) hab
      simpa only [v₁, v₂, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecV1EllOne_apply, vecV2EllOne_apply] using hj.symm
    refine ⟨fun i ↦ ?_, fun _ ↦ ⟨hdet01, fun i ↦ ?_⟩⟩
    · rw [Matrix.det_fin_three (A := ![![p 0, p 1, p i], ![p' 0, p' 1, p' i], ![x 0, x 1, x i]])]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hcoord 0, hcoord 1, hcoord i]
      ring
    · rw [eq_div_iff hdet01]
      simp only [hcoord 0, hcoord 1, hcoord i]
      ring

/-- Normalized strip area `x̃_i = x_i / p_i` (`main.tex`, line 515). -/
noncomputable def normalizedAreaSeq (p : ℕ → ℝ) (x : EllOne) (i : ℕ) : ℝ :=
  x i / p i

theorem normalizedAreaSeq_def (p : ℕ → ℝ) (x : EllOne) (i : ℕ) :
    normalizedAreaSeq p x i = x i / p i := rfl

/-- Scale factor `s_i = (p_0 + p_i)/(p_0 + p_1) + (2/(p_0 + p_1)) * ∑_{j=1}^{i-1} p_j`
(`main.tex`, line 516, 0-indexed). -/
noncomputable def corFourScale (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  (p 0 + p i) / (p 0 + p 1) + (2 / (p 0 + p 1)) * ∑ j ∈ Finset.Ico 1 i, p j

theorem corFourScale_def (p : ℕ → ℝ) (i : ℕ) :
    corFourScale p i =
      (p 0 + p i) / (p 0 + p 1) + (2 / (p 0 + p 1)) * ∑ j ∈ Finset.Ico 1 i, p j := rfl

theorem corFourScale_two {p : ℕ → ℝ} (hp01 : p 0 + p 1 ≠ 0) :
    corFourScale p 2 = 1 + (p 2 + p 1) / (p 1 + p 0) := by
  have hico : Finset.Ico 1 2 = {1} := by ext j; simp
  simp only [corFourScale_def, hico, Finset.sum_singleton]
  have hp10 : p 1 + p 0 ≠ 0 := by rwa [add_comm]
  field_simp [hp01, hp10]
  ring

theorem corFourScale_succ_sub (p : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    corFourScale p (m + 1) - corFourScale p m = (p (m + 1) + p m) / (p 1 + p 0) := by
  have hico : ∑ j ∈ Finset.Ico 1 (m + 1), p j = (∑ j ∈ Finset.Ico 1 m, p j) + p m :=
    Finset.sum_Ico_succ_top hm p
  rw [corFourScale_def, corFourScale_def, hico]
  ring

/-- Rewriting `(6)` in normalized coordinates `x̃_i = x_i / p_i` (`main.tex`, line 531). -/
theorem hyperplane6At_iff_normalized_ratio {p : ℕ → ℝ} (hp : ∀ i, 0 < p i)
    (x : EllOne) {m : ℕ} :
    hyperplane6At p (fun j ↦ x j) m ↔
      (normalizedAreaSeq p x (m + 1) - normalizedAreaSeq p x m) / (p (m + 1) + p m) =
      (normalizedAreaSeq p x m - normalizedAreaSeq p x (m - 1)) / (p m + p (m - 1)) := by
  have hm1_ne : p (m - 1) ≠ 0 := ne_of_gt (hp (m - 1))
  have hm0_ne : p m ≠ 0 := ne_of_gt (hp m)
  have hp1_ne : p (m + 1) ≠ 0 := ne_of_gt (hp (m + 1))
  have hs1 : p (m + 1) + p m ≠ 0 := by linarith [hp (m + 1), hp m]
  have hs0 : p m + p (m - 1) ≠ 0 := by linarith [hp m, hp (m - 1)]
  simp only [hyperplane6At_def, normalizedAreaSeq_def]
  constructor
  · intro h6
    field_simp [hm1_ne, hm0_ne, hp1_ne] at h6
    field_simp [hs1, hs0, hm1_ne, hm0_ne, hp1_ne]
    linear_combination h6
  · intro hrat
    field_simp [hs1, hs0, hm1_ne, hm0_ne, hp1_ne] at hrat
    field_simp [hm1_ne, hm0_ne, hp1_ne]
    linear_combination hrat

theorem hyperplane6At_all_iff_corFourScale {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (x : EllOne) :
    (∀ m : ℕ, 1 ≤ m → hyperplane6At p (fun j ↦ x j) m) ↔
      ∀ i : ℕ, 2 ≤ i →
        normalizedAreaSeq p x i =
          normalizedAreaSeq p x 0 +
            corFourScale p i * (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0) := by
  have h01_pos : 0 < p 1 + p 0 := by linarith [hp 1, hp 0]
  have h01_ne : p 1 + p 0 ≠ 0 := ne_of_gt h01_pos
  have hp01_ne : p 0 + p 1 ≠ 0 := by linarith
  have hstep_iff :
      (∀ m : ℕ, 1 ≤ m → hyperplane6At p (fun j ↦ x j) m) ↔
      (∀ m : ℕ, 1 ≤ m →
        (normalizedAreaSeq p x (m + 1) - normalizedAreaSeq p x m) * (p 1 + p 0) =
          (p (m + 1) + p m) * (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0)) := by
    constructor
    · intro hall m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with h1 | hgt
        · have hm0 : m = 0 := by omega
          subst hm0
          have hrat := (hyperplane6At_iff_normalized_ratio hp x).mp (hall 1 le_rfl)
          simp only [Nat.reduceAdd, Nat.sub_self, zero_add] at hrat ⊢
          have hs21 : p 2 + p 1 ≠ 0 := by linarith [hp 2, hp 1]
          rw [div_eq_div_iff hs21 h01_ne] at hrat
          linarith
        · have hm1 : 1 ≤ m := by omega
          have hs_succ : p (m + 2) + p (m + 1) ≠ 0 := by linarith [hp (m + 2), hp (m + 1)]
          have hs_curr : p (m + 1) + p m ≠ 0 := by linarith [hp (m + 1), hp m]
          have hrat :=
            (hyperplane6At_iff_normalized_ratio hp x).mp (hall (m + 1) (by omega))
          simp only [Nat.add_sub_cancel] at hrat
          rw [div_eq_div_iff hs_succ hs_curr] at hrat
          have hih := ih hm1
          have hmul : ((normalizedAreaSeq p x (m + 2) - normalizedAreaSeq p x (m + 1)) *
              (p 1 + p 0) - (p (m + 2) + p (m + 1)) *
              (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0)) *
              (p (m + 1) + p m) = 0 := by
            linear_combination (p 1 + p 0) * hrat + (p (m + 2) + p (m + 1)) * hih
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs_curr)
    · intro hstep m hm
      rw [hyperplane6At_iff_normalized_ratio hp x]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · have h1 := hstep 1 le_rfl
        simp only [Nat.reduceAdd, Nat.sub_self] at h1 ⊢
        rw [div_eq_div_iff (by linarith [hp 2, hp 1]) h01_ne]
        linarith
      · have hm1 : 1 ≤ m - 1 := by omega
        have h1 := hstep m hm
        have h2 := hstep (m - 1) hm1
        have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [hm_eq] at h2
        rw [div_eq_div_iff (by linarith [hp (m + 1), hp m]) (by linarith [hp m, hp (m - 1)])]
        have hmul : ((normalizedAreaSeq p x (m + 1) - normalizedAreaSeq p x m) *
            (p m + p (m - 1)) - (normalizedAreaSeq p x m - normalizedAreaSeq p x (m - 1)) *
            (p (m + 1) + p m)) * (p 1 + p 0) = 0 := by
          linear_combination (p m + p (m - 1)) * h1 - (p (m + 1) + p m) * h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h01_ne)
  rw [hstep_iff]
  constructor
  · intro hstep i hi
    induction i with
    | zero => omega
    | succ i ih =>
      rcases eq_or_lt_of_le hi with h2 | hgt
      · have hi1 : i = 1 := by omega
        subst hi1
        have h1 := hstep 1 le_rfl
        simp only [Nat.reduceAdd] at h1 ⊢
        have hc2 : (corFourScale p 2 - 1) * (p 1 + p 0) = p 2 + p 1 := by
          rw [corFourScale_two hp01_ne, add_sub_cancel_left, div_mul_cancel₀ _ h01_ne]
        have hmul : (normalizedAreaSeq p x 2 - (normalizedAreaSeq p x 0 +
            corFourScale p 2 * (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0))) *
            (p 1 + p 0) = 0 := by
          linear_combination h1 - (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0) * hc2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h01_ne)
      · have hi2 : 2 ≤ i := by omega
        have hs := hstep i (by omega)
        have hih := ih hi2
        have hsc : (corFourScale p (i + 1) - corFourScale p i) * (p 1 + p 0) = p (i + 1) + p i := by
          rw [corFourScale_succ_sub p (by omega : 1 ≤ i), div_mul_cancel₀ _ h01_ne]
        have hmul : (normalizedAreaSeq p x (i + 1) - (normalizedAreaSeq p x 0 +
            corFourScale p (i + 1) * (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0))) *
            (p 1 + p 0) = 0 := by
          linear_combination hs + (p 1 + p 0) * hih -
            (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0) * hsc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h01_ne)
  · intro hform m hm
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have h2 := hform 2 le_rfl
      have hc2 : (corFourScale p 2 - 1) * (p 1 + p 0) = p 2 + p 1 := by
        rw [corFourScale_two hp01_ne, add_sub_cancel_left, div_mul_cancel₀ _ h01_ne]
      linear_combination (p 1 + p 0) * h2 +
        (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0) * hc2
    · have hm2 : 2 ≤ m := by omega
      have h1 := hform (m + 1) (by omega)
      have h2 := hform m hm2
      have hsc : (corFourScale p (m + 1) - corFourScale p m) * (p 1 + p 0) = p (m + 1) + p m := by
        rw [corFourScale_succ_sub p hm, div_mul_cancel₀ _ h01_ne]
      linear_combination (p 1 + p 0) * h1 - (p 1 + p 0) * h2 +
        (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0) * hsc

/-- **Corollary 4 (`CON4`, `main.tex`, lines 518–535)**: when `p' = p ∈ ℓ¹` is positive, an
element `x : EllOne` belongs to `AreaAttainableEllOne p p` if and only if `x 0 > 0`,
`x̃_i = x̃_0 + s_i (x̃_1 - x̃_0)` for all `i ≥ 2` (1-indexed `i ≥ 3`), and
`1 - (p_0 + p_1)/(p_0 + 2 ∑_{j ≥ 1} p_j) < x̃_1 / x̃_0 < 2 + p_1 / p_0`. -/
theorem cor_four {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hsum : Summable p) (x : EllOne) :
    x ∈ AreaAttainableEllOne p p ↔
      0 < x 0 ∧
      (∀ i : ℕ, 2 ≤ i →
        normalizedAreaSeq p x i =
          normalizedAreaSeq p x 0 +
            corFourScale p i * (normalizedAreaSeq p x 1 - normalizedAreaSeq p x 0)) ∧
      1 - (p 0 + p 1) / (p 0 + 2 * ∑' j : ℕ, p (1 + j)) <
        normalizedAreaSeq p x 1 / normalizedAreaSeq p x 0 ∧
      normalizedAreaSeq p x 1 / normalizedAreaSeq p x 0 < 2 + p 1 / p 0 := by
  have hdelta : ∀ k, 1 ≤ k → deltaAt p p k = 0 := by
    intro k _; simp only [deltaAt_def]; ring
  rw [prop_four_b hp hp hsum hsum hdelta x]
  have hprop : IsProportionalSeq p p := fun i j ↦ mul_comm _ _
  have hp0_pos : 0 < p 0 := hp 0
  have hp1_pos : 0 < p 1 := hp 1
  have hp0_ne : p 0 ≠ 0 := ne_of_gt hp0_pos
  have hp1_ne : p 1 ≠ 0 := ne_of_gt hp1_pos
  have hs1_sum : Summable (fun j : ℕ ↦ p (1 + j)) := by
    simpa only [add_comm _ 1] using (summable_nat_add_iff 1).mpr hsum
  have ht1_nn : 0 ≤ ∑' j : ℕ, p (1 + j) := tsum_nonneg (fun j ↦ le_of_lt (hp (1 + j)))
  have hden_pos : 0 < p 0 + 2 * ∑' j : ℕ, p (1 + j) := by linarith
  have hden_ne : p 0 + 2 * ∑' j : ℕ, p (1 + j) ≠ 0 := ne_of_gt hden_pos
  have h0_eq : (∑' j : ℕ, p (0 + j)) = p 0 + ∑' j : ℕ, p (1 + j) := by
    simpa only [zero_add] using tsum_nat_add_eq_add_succ hsum 0
  have h1_eq : (∑' j : ℕ, p (1 + j)) = p 1 + ∑' j : ℕ, p (2 + j) := by
    simpa only [Nat.reduceAdd] using tsum_nat_add_eq_add_succ hsum 1
  have hsig1 : suffixWeightInf p p 0 = p 0 * (p 0 + 2 * ∑' j : ℕ, p (1 + j)) := by
    rw [suffixWeightInf_def, h0_eq]; ring
  have hsig2 : suffixWeightInf p p 1 =
      p 1 * ((p 0 + 2 * ∑' j : ℕ, p (1 + j)) - (p 0 + p 1)) := by
    rw [suffixWeightInf_def, h1_eq]; ring
  have hratio_eq : ∀ hx0 : x 0 ≠ 0,
      normalizedAreaSeq p x 1 / normalizedAreaSeq p x 0 = (p 0 / p 1) * (x 1 / x 0) := by
    intro hx0; simp only [normalizedAreaSeq_def]; field_simp [hp0_ne, hp1_ne, hx0]
  have hlow_eq :
      1 - (p 0 + p 1) / (p 0 + 2 * ∑' j : ℕ, p (1 + j)) =
        (p 0 / p 1) * (suffixWeightInf p p 1 / suffixWeightInf p p 0) := by
    rw [hsig1, hsig2]; field_simp [hp0_ne, hp1_ne, hden_ne]
  have hhigh_eq :
      2 + p 1 / p 0 = (p 0 / p 1) * ((p 1 * p 1 + p 1 * p 0 + p 1 * p 0) / (p 0 * p 0)) := by
    field_simp [hp0_ne, hp1_ne]
    ring
  constructor
  · rintro ⟨hx0, _, h6, hlow, hhigh⟩
    have hx0_ne : x 0 ≠ 0 := ne_of_gt hx0
    refine ⟨hx0, (hyperplane6At_all_iff_corFourScale hp x).mp (h6 hprop), ?_, ?_⟩
    · rw [hratio_eq hx0_ne, hlow_eq]
      exact mul_lt_mul_of_pos_left hlow (div_pos hp0_pos hp1_pos)
    · rw [hratio_eq hx0_ne, hhigh_eq]
      exact mul_lt_mul_of_pos_left hhigh (div_pos hp0_pos hp1_pos)
  · rintro ⟨hx0, hform, hlow, hhigh⟩
    have hx0_ne : x 0 ≠ 0 := ne_of_gt hx0
    refine ⟨hx0, fun hnp ↦ absurd hprop hnp,
      fun _ ↦ (hyperplane6At_all_iff_corFourScale hp x).mpr hform, ?_, ?_⟩
    · rw [hratio_eq hx0_ne, hlow_eq] at hlow
      exact (mul_lt_mul_iff_of_pos_left (div_pos hp0_pos hp1_pos)).mp hlow
    · rw [hratio_eq hx0_ne, hhigh_eq] at hhigh
      exact (mul_lt_mul_iff_of_pos_left (div_pos hp0_pos hp1_pos)).mp hhigh

/-! ### Non-vacuity witnesses on intended `ℓ¹` domain objects -/

/-- Non-vacuity witness for Proposition 3(a) and Proposition 4(a): geometric sequences
`p i = (1/2)^i` and `p' i = (1/3)^i` are strictly positive and summable with `Δ_k ≠ 0` for all
`k ≥ 1`, and `AreaAttainableEllOne p p'` is nonempty. -/
theorem nonvacuity_delta_ne_zero :
    ∃ (p p' : ℕ → ℝ), (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
      Summable p ∧ Summable p' ∧
      (∀ k, 1 ≤ k → deltaAt p p' k ≠ 0) ∧
      (AreaAttainableEllOne p p').Nonempty := by
  let p : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i
  let p' : ℕ → ℝ := fun i ↦ (1 / 3 : ℝ) ^ i
  have hp : ∀ i, 0 < p i := fun i ↦ by dsimp [p]; positivity
  have hp' : ∀ i, 0 < p' i := fun i ↦ by dsimp [p']; positivity
  have hsum : Summable p := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum' : Summable p' := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  refine ⟨p, p', hp, hp', hsum, hsum', fun k hk ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    have hfac : deltaAt p p' (m + 1) =
        -((5 / 36 : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 3 : ℝ) ^ m) ^ 2 *
          (1 / 2 : ℝ) * (1 / 3 : ℝ)) := by
      simp only [deltaAt_def, Nat.add_sub_cancel, pow_succ, p, p']
      ring
    have hpos : 0 < (5 / 36 : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 3 : ℝ) ^ m) ^ 2 *
        (1 / 2 : ℝ) * (1 / 3 : ℝ) := by positivity
    rw [hfac]; linarith
  · obtain ⟨_, _, hray, _, _, _⟩ := prop_three_a hp hp' hsum hsum'
      ⟨1, le_rfl, by simp only [deltaAt_def, p, p']; norm_num⟩
    refine ⟨vecV1EllOne hp₀ hsum + vecV2EllOne hp'₀ hsum', ?_⟩
    rw [areaAttainableEllOne_eq_union hp₀ hp'₀ hsum hsum' hP hP']
    exact Or.inl (Or.inl (hray ⟨1, zero_lt_one, (one_smul _ _).symm⟩))

/-- Non-vacuity witness for Proposition 3(b), Proposition 4(b), and Corollary 4:
`p i = p' i = (1/2)^i` is strictly positive and summable with `Δ_k = 0` for all `k ≥ 1`, and
`AreaAttainableEllOne p p` is nonempty. -/
theorem nonvacuity_delta_eq_zero_prop :
    ∃ (p : ℕ → ℝ), (∀ i, 0 < p i) ∧ Summable p ∧
      (∀ k, 1 ≤ k → deltaAt p p k = 0) ∧
      (AreaAttainableEllOne p p).Nonempty := by
  let p : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i
  have hp : ∀ i, 0 < p i := fun i ↦ by dsimp [p]; positivity
  have hsum : Summable p := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  have hdelta0 : ∀ k, 1 ≤ k → deltaAt p p k = 0 := fun k _ ↦ by simp only [deltaAt_def]; ring
  refine ⟨p, hp, hsum, hdelta0, ?_⟩
  refine ⟨vecV3EllOne hp₀ hp₀ hsum hsum + vecV4EllOne hp₀ hp₀ hsum hsum, ?_⟩
  rw [(prop_three_b hp hp hsum hsum hdelta0).1]
  exact ⟨1, 1, zero_lt_one, zero_lt_one, by module⟩

/-- Non-vacuity witness for Proposition 2(a) (`n = 4`): `p = (1, 2, 1, 1)` and `p' = (1, 1, 2, 1)`
are strictly positive with `Δ₁ = 12 ≠ 0` and `(AreaAttainableFin 4 p p').Nonempty`. -/
theorem nonvacuity_fin_delta_ne_zero :
    ∃ (p p' : Fin 4 → ℝ), (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
      (∃ k, 1 ≤ k ∧ k + 1 < 4 ∧ deltaAtFin p p' k ≠ 0) ∧
      (AreaAttainableFin 4 p p').Nonempty := by
  let p : Fin 4 → ℝ := ![1, 2, 1, 1]
  let p' : Fin 4 → ℝ := ![1, 1, 2, 1]
  have hp : ∀ i, 0 < p i := by intro i; fin_cases i <;> norm_num [p]
  have hp' : ∀ i, 0 < p' i := by intro i; fin_cases i <;> norm_num [p']
  refine ⟨p, p', hp, hp', ⟨1, le_rfl, by omega, ?_⟩, ?_⟩
  · simp only [deltaAtFin_def]
    dsimp [p, p']
    norm_num
  · exact ⟨vecV3Fin p p' + vecV4Fin p p',
      openAngle_vecV3Fin_vecV4Fin_subset hp hp' ⟨1, 1, zero_lt_one, zero_lt_one, by module⟩⟩

/-- Non-vacuity witness for Proposition 2(b) (`n = 4`): `p = p' = (1, 1, 1, 1)` is strictly
positive with `Δ_i = 0` for all interior indices and `(AreaAttainableFin 4 p p).Nonempty`. -/
theorem nonvacuity_fin_delta_eq_zero :
    ∃ (p : Fin 4 → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, 1 ≤ i → i + 1 < 4 → deltaAtFin p p i = 0) ∧
      (AreaAttainableFin 4 p p).Nonempty := by
  let p : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hp : ∀ i, 0 < p i := by intro i; fin_cases i <;> norm_num [p]
  refine ⟨p, hp, fun i _ _ ↦ ?_, ?_⟩
  · simp only [deltaAtFin_def]
    split_ifs <;> ring
  · exact ⟨vecV3Fin p p + vecV4Fin p p,
      openAngle_vecV3Fin_vecV4Fin_subset hp hp ⟨1, 1, zero_lt_one, zero_lt_one, by module⟩⟩

/-- Non-vacuity witness for Proposition 1(a) and Corollary 1 (`n = 3`, `Δ ≠ 0`):
`p = (1, 2, 1)` and `p' = (1, 1, 2)` satisfy `Δ = 12 ≠ 0` and
`(AreaAttainableFin 3 p p').Nonempty`. -/
theorem nonvacuity_three_delta_ne_zero :
    ∃ (p p' : Fin 3 → ℝ), (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
      delta3 p p' ≠ 0 ∧ (AreaAttainableFin 3 p p').Nonempty := by
  let p : Fin 3 → ℝ := ![1, 2, 1]
  let p' : Fin 3 → ℝ := ![1, 1, 2]
  have hp : ∀ i, 0 < p i := by intro i; fin_cases i <;> norm_num [p]
  have hp' : ∀ i, 0 < p' i := by intro i; fin_cases i <;> norm_num [p']
  refine ⟨p, p', hp, hp', ?_, ?_⟩
  · simp only [delta3_def]; dsimp [p, p']; norm_num
  · exact ⟨vecV3Fin p p' + vecV4Fin p p',
      openAngle_vecV3Fin_vecV4Fin_subset hp hp' ⟨1, 1, zero_lt_one, zero_lt_one, by module⟩⟩

/-- Non-vacuity witness for Proposition 1(b) non-proportional branch and Remark (b):
`p = (1, 2, 6)` and `p' = (1, 1, 1)` satisfy `Δ = 0`, `p₀ * p'₂ ≠ p₂ * p'₀`, and
`(AreaAttainableFin 3 p p').Nonempty`. -/
theorem nonvacuity_three_delta_eq_zero_nonprop :
    ∃ (p p' : Fin 3 → ℝ), (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
      delta3 p p' = 0 ∧ p 0 * p' 2 ≠ p 2 * p' 0 ∧ (AreaAttainableFin 3 p p').Nonempty := by
  let p : Fin 3 → ℝ := ![1, 2, 6]
  let p' : Fin 3 → ℝ := ![1, 1, 1]
  have hp : ∀ i, 0 < p i := by intro i; fin_cases i <;> norm_num [p]
  have hp' : ∀ i, 0 < p' i := by intro i; fin_cases i <;> norm_num [p']
  refine ⟨p, p', hp, hp', ?_, ?_, ?_⟩
  · simp only [delta3_def]; dsimp [p, p']; norm_num
  · dsimp [p, p']; norm_num
  · exact ⟨vecV3Fin p p' + vecV4Fin p p',
      openAngle_vecV3Fin_vecV4Fin_subset hp hp' ⟨1, 1, zero_lt_one, zero_lt_one, by module⟩⟩

/-- Non-vacuity witness for Proposition 3(b) and Proposition 4(b) in the non-proportional regime:
`p i = 1 / ((i + 1) * (i + 2))` and `p' i = 1 / ((i + 2) * (i + 3))` are strictly positive and
summable in `ℓ¹`, non-proportional (`p 0 * p' 1 ≠ p 1 * p' 0`), satisfy `Δ_k = 0` for all `k ≥ 1`,
and have `(AreaAttainableEllOne p p').Nonempty`. -/
theorem nonvacuity_delta_eq_zero_nonprop :
    ∃ (p p' : ℕ → ℝ), (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
      Summable p ∧ Summable p' ∧ ¬ IsProportionalSeq p p' ∧
      (∀ k, 1 ≤ k → deltaAt p p' k = 0) ∧
      (AreaAttainableEllOne p p').Nonempty := by
  let p : ℕ → ℝ := fun i ↦ 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))
  let p' : ℕ → ℝ := fun i ↦ 1 / (((i : ℝ) + 2) * ((i : ℝ) + 3))
  have hp : ∀ i, 0 < p i := fun i ↦ by dsimp [p]; positivity
  have hp' : ∀ i, 0 < p' i := fun i ↦ by dsimp [p']; positivity
  have hsum : Summable p := by
    refine summable_of_sum_range_le (c := 1) (fun i ↦ le_of_lt (hp i)) (fun n ↦ ?_)
    have htel : ∀ i : ℕ, p i = 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := fun i ↦ by
      dsimp [p]
      have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    have hs : ∑ i ∈ Finset.range n, p i = 1 - 1 / ((n : ℝ) + 1) := by
      simp only [htel, Finset.sum_sub_distrib]
      have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) n
      simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one, add_assoc] at hsub
      norm_num at hsub
      simpa using hsub
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hsum' : Summable p' := by
    have hshift : (fun i : ℕ ↦ p (i + 1)) = p' := by
      ext i; dsimp [p, p']; push_cast; ring
    rw [← hshift]
    simpa only [add_comm _ 1] using (summable_nat_add_iff 1).mpr hsum
  have hnprop : ¬ IsProportionalSeq p p' := by
    intro hpr; have h01 := hpr 0 1; dsimp [p, p'] at h01; norm_num at h01
  have hdelta0 : ∀ k, 1 ≤ k → deltaAt p p' k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    simp only [deltaAt_def, Nat.add_sub_cancel, p, p']
    push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (m : ℝ) + 4 ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    ring
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  refine ⟨p, p', hp, hp', hsum, hsum', hnprop, hdelta0, ?_⟩
  refine ⟨vecV3EllOne hp₀ hp'₀ hsum hsum' + vecV4EllOne hp₀ hp'₀ hsum hsum', ?_⟩
  rw [(prop_three_b hp hp' hsum hsum' hdelta0).1]
  exact ⟨1, 1, zero_lt_one, zero_lt_one, by module⟩

end Papers.arxiv_2305_13070

