module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Michael Wilson, "Growth and decay of
   H\"older moduli", arXiv:2307.09525, https://arxiv.org/abs/2307.09525. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09525.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Dyadic Kernel and Schur Row-Sum Bounds for Vaguelet Families

This module establishes the kernel decay and weighted Schur row-sum estimates underlying the
Coifman–Meyer almost-orthogonality theorem (`\label{almostorthog}` in
`main.tex`).

## Main declarations

* `Papers.arxiv_2307_09525.tsum_int_shift_rpow_le`: uniform 1D lattice sum bound for
  `(1 + δ |n + 1/2 - c|)^(-p)` (`p > 1`).
* `Papers.arxiv_2307_09525.tsum_dyadic_center_decay_le`: `d`-dimensional dyadic lattice sum
  bound for `(1 + ‖x_(k', m) - x₀‖ / 2^k)^(-d - η)` (`η > 0`).
* `Papers.arxiv_2307_09525.vaguelet_gram_bound`: off-diagonal scale and spatial decay of the
  Gram entries `⟨g^(Q), g^(Q')⟩`.
* `Papers.arxiv_2307_09525.vaguelet_weighted_schur_sum_le`: uniform weighted Schur row-sum
  bound with weights `|Q|^(1/2)`.

## Source correspondence

* Coifman–Meyer vaguelet almost-orthogonality:
  `main.tex` (lines 86–94), citing R. R. Coifman and Y. Meyer,
  *Wavelets: Calderón–Zygmund and multilinear operators*, Cambridge Univ. Press (1997), p. 56,
  Theorem 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09525

open MeasureTheory Finset Filter
open scoped Topology

/-- Elementary telescoping bound `(m + 1)^(-p) ≤ (m^(1 - p) - (m + 1)^(1 - p)) / (p - 1)`
for `1 < p` and `1 ≤ m`. -/
private lemma nat_add_one_rpow_neg_le_sub {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-p) ≤
      ((m : ℝ) ^ (1 - p) - ((m + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let c : ℝ := (p - 1) * ((m + 1 : ℕ) : ℝ) ^ (-p)
  let F : ℝ → ℝ := fun t ↦ c * (t - (m : ℝ))
  let B : ℝ → ℝ := fun t ↦ (m : ℝ) ^ (1 - p) - t ^ (1 - p)
  have hF_deriv : ∀ x ∈ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivWithinAt F c (Set.Ici x) x := by
    intro x _
    have hd : HasDerivAt F c x := by
      simpa [F] using ((hasDerivAt_id x).sub_const (m : ℝ)).const_mul c
    exact hd.hasDerivWithinAt
  have hB_deriv : ∀ x ∈ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivWithinAt B ((p - 1) * x ^ (-p)) (Set.Ici x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
    have hd0 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - p)) ((1 - p) * x ^ (1 - p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hexp : 1 - p - 1 = -p := by ring
    rw [hexp] at hd0
    have hd : HasDerivAt B ((p - 1) * x ^ (-p)) x := by
      convert (hasDerivAt_const x ((m : ℝ) ^ (1 - p))).sub hd0 using 1
      ring
    exact hd.hasDerivWithinAt
  have hB_cont : ContinuousOn B (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    refine continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ ?_)
    exact Or.inl (lt_of_lt_of_le hm_pos hx.1).ne'
  have hfence := image_le_of_deriv_right_le_deriv_boundary
    (f := F) (f' := fun _ ↦ c) (B := B) (B' := fun x ↦ (p - 1) * x ^ (-p))
    (by
      have hd : Continuous F := continuous_const.mul (continuous_id.sub continuous_const)
      exact hd.continuousOn)
    hF_deriv
    (by simp [F, B])
    hB_cont
    hB_deriv
    (fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
      dsimp [c]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx_pos hx.2.le (by linarith)) hp1.le)
    ⟨hle, le_rfl⟩
  have hden : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  have hFb : F ((m + 1 : ℕ) : ℝ) = (p - 1) * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
    dsimp [F, c]; rw [hden, mul_one]
  rw [hFb] at hfence
  rw [le_div_iff₀ hp1, mul_comm]
  exact hfence

/-- One-sided `ℕ` sum bound `∑' m : ℕ, (1 + a * (m + 1))^(-p) ≤ (2 + 1 / (p - 1)) * max 1 a⁻¹`
for `1 < p` and `0 < a`. -/
private lemma summable_and_tsum_one_add_mul_nat {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    Summable (fun m : ℕ ↦ (1 + a * ((m + 1 : ℕ) : ℝ)) ^ (-p)) ∧
      (∑' m : ℕ, (1 + a * ((m + 1 : ℕ) : ℝ)) ^ (-p)) ≤
        (2 + 1 / (p - 1)) * max 1 a⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hdom_nat : Summable (fun m : ℕ ↦ a ^ (-p) * ((m + 1 : ℕ) : ℝ) ^ (-p)) := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h2 : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using h2.mul_left (a ^ (-p))
  have hbound_all : ∀ m : ℕ,
      (1 + a * ((m + 1 : ℕ) : ℝ)) ^ (-p) ≤ a ^ (-p) * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
    intro m
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc (1 + a * ((m + 1 : ℕ) : ℝ)) ^ (-p)
        ≤ (a * ((m + 1 : ℕ) : ℝ)) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = a ^ (-p) * ((m + 1 : ℕ) : ℝ) ^ (-p) := Real.mul_rpow ha.le hm1.le
  have hsum : Summable (fun m : ℕ ↦ (1 + a * ((m + 1 : ℕ) : ℝ)) ^ (-p)) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) hbound_all hdom_nat
  refine ⟨hsum, ?_⟩
  let N : ℕ := max 1 (Nat.floor a⁻¹ + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNa : a⁻¹ ≤ (N : ℝ) := by
    have hfl : a⁻¹ < (Nat.floor a⁻¹ : ℝ) + 1 := Nat.lt_floor_add_one a⁻¹
    have hle : (Nat.floor a⁻¹ + 1 : ℕ) ≤ N := le_max_right _ _
    have hleR : ((Nat.floor a⁻¹ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hle
    push_cast at hleR
    linarith
  have hN_le : (N : ℝ) ≤ 2 * max 1 a⁻¹ := by
    have h1 : (1 : ℝ) ≤ max 1 a⁻¹ := le_max_left _ _
    have h2 : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
    have hfl : (Nat.floor a⁻¹ : ℝ) ≤ a⁻¹ := Nat.floor_le (inv_nonneg.mpr ha.le)
    have hmax : (N : ℝ) = max (1 : ℝ) ((Nat.floor a⁻¹ : ℝ) + 1) := by
      dsimp [N]
      push_cast
      rfl
    rw [hmax]
    apply max_le <;> linarith
  have hhead : ∑ m ∈ range N, (1 + a * ((m + 1 : ℕ) : ℝ)) ^ (-p) ≤ (N : ℝ) := by
    calc ∑ m ∈ range N, (1 + a * ((m + 1 : ℕ) : ℝ)) ^ (-p)
        ≤ ∑ _m ∈ range N, (1 : ℝ) := by
          refine sum_le_sum fun m _ ↦ ?_
          have hpos_term : 0 ≤ a * ((m : ℝ) + 1) := by positivity
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)
      _ = (N : ℝ) := by simp
  have htail_shift : Summable (fun k : ℕ ↦ (1 + a * ((k + N + 1 : ℕ) : ℝ)) ^ (-p)) := by
    have h := (summable_nat_add_iff N).mpr hsum
    convert h using 2
  have htail_partial : ∀ K : ℕ,
      (∑ k ∈ range K, (1 + a * ((k + N + 1 : ℕ) : ℝ)) ^ (-p)) ≤ a⁻¹ / (p - 1) := by
    intro K
    have hpt : ∀ k : ℕ,
        (1 + a * ((k + N + 1 : ℕ) : ℝ)) ^ (-p) ≤
          (a ^ (-p) / (p - 1)) *
            (((k + N : ℕ) : ℝ) ^ (1 - p) - ((k + N + 1 : ℕ) : ℝ) ^ (1 - p)) := by
      intro k
      calc (1 + a * ((k + N + 1 : ℕ) : ℝ)) ^ (-p)
          ≤ a ^ (-p) * ((k + N + 1 : ℕ) : ℝ) ^ (-p) := hbound_all (k + N)
        _ ≤ a ^ (-p) * ((((k + N : ℕ) : ℝ) ^ (1 - p) -
              ((k + N + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1)) :=
            mul_le_mul_of_nonneg_left
              (nat_add_one_rpow_neg_le_sub hp (le_add_of_nonneg_of_le (Nat.zero_le k) hN1))
              (Real.rpow_nonneg ha.le _)
        _ = (a ^ (-p) / (p - 1)) *
              (((k + N : ℕ) : ℝ) ^ (1 - p) - ((k + N + 1 : ℕ) : ℝ) ^ (1 - p)) := by ring
    have htel :
        (∑ k ∈ range K, (((k + N : ℕ) : ℝ) ^ (1 - p) - ((k + N + 1 : ℕ) : ℝ) ^ (1 - p))) =
          (N : ℝ) ^ (1 - p) - ((K + N : ℕ) : ℝ) ^ (1 - p) := by
      have htel0 := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + N : ℕ) : ℝ) ^ (1 - p)) K
      convert htel0 using 3
      · simp only [Nat.cast_add]; ring
      · simp only [zero_add]
    have hN_pow : (N : ℝ) ^ (1 - p) ≤ (a⁻¹) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ha) hNa (by linarith)
    have ha_mul : (a ^ (-p) / (p - 1)) * (a⁻¹) ^ (1 - p) = a⁻¹ / (p - 1) := by
      rw [← Real.rpow_neg_one a, ← Real.rpow_mul ha.le, div_mul_eq_mul_div, ← Real.rpow_add ha]
      have hexp : -p + -1 * (1 - p) = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
    calc ∑ k ∈ range K, (1 + a * ((k + N + 1 : ℕ) : ℝ)) ^ (-p)
        ≤ ∑ k ∈ range K, (a ^ (-p) / (p - 1)) *
            (((k + N : ℕ) : ℝ) ^ (1 - p) - ((k + N + 1 : ℕ) : ℝ) ^ (1 - p)) :=
          sum_le_sum fun k _ ↦ hpt k
      _ = (a ^ (-p) / (p - 1)) *
            ∑ k ∈ range K, (((k + N : ℕ) : ℝ) ^ (1 - p) - ((k + N + 1 : ℕ) : ℝ) ^ (1 - p)) := by
          rw [← mul_sum]
      _ = (a ^ (-p) / (p - 1)) * ((N : ℝ) ^ (1 - p) - ((K + N : ℕ) : ℝ) ^ (1 - p)) := by
          rw [htel]
      _ ≤ (a ^ (-p) / (p - 1)) * (N : ℝ) ^ (1 - p) := by
          gcongr
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (K + N)) (1 - p)]
      _ ≤ (a ^ (-p) / (p - 1)) * (a⁻¹) ^ (1 - p) := by gcongr
      _ = a⁻¹ / (p - 1) := ha_mul
  have htail : ∑' k : ℕ, (1 + a * ((k + N + 1 : ℕ) : ℝ)) ^ (-p) ≤ a⁻¹ / (p - 1) :=
    htail_shift.tsum_le_of_sum_range_le htail_partial
  rw [← hsum.sum_add_tsum_nat_add N]
  have htail_le : a⁻¹ / (p - 1) ≤ (1 / (p - 1)) * max 1 a⁻¹ := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_max_right 1 a⁻¹) hp1.le
  linarith

/-- **1D shifted integer lattice sum bound**: for `p > 1`, `δ > 0`, and any `c : ℝ`,
`∑' n : ℤ, (1 + δ * |(n : ℝ) + 1/2 - c|)^(-p) ≤ (9 + 4 / (p - 1)) * max 1 δ⁻¹`. -/
theorem tsum_int_shift_rpow_le {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) (c : ℝ) :
    Summable (fun n : ℤ ↦ (1 + δ * |(n : ℝ) + 2⁻¹ - c|) ^ (-p)) ∧
      (∑' n : ℤ, (1 + δ * |(n : ℝ) + 2⁻¹ - c|) ^ (-p)) ≤
        (9 + 4 / (p - 1)) * max 1 δ⁻¹ := by
  let n₀ : ℤ := ⌊c⌋
  let u : ℝ := c - (n₀ : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le c)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one c)
  let g : ℤ → ℝ := fun j ↦ (1 + δ * |(j : ℝ) + 2⁻¹ - u|) ^ (-p)
  have hshift : (fun n : ℤ ↦ (1 + δ * |(n : ℝ) + 2⁻¹ - c|) ^ (-p)) =
      fun n ↦ g (Equiv.subRight n₀ n) := by
    ext n
    dsimp [Equiv.subRight, g, u]
    push_cast
    ring_nf
  obtain ⟨hsum_nat, htsum_nat⟩ := summable_and_tsum_one_add_mul_nat hp (half_pos hδ)
  have hpos_le : ∀ m : ℕ, g ((m + 1 : ℕ) : ℤ) ≤
      (1 + (δ / 2) * ((m + 1 : ℕ) : ℝ)) ^ (-p) := by
    intro m
    dsimp [g]
    have habs : (2⁻¹ : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ |(((m + 1 : ℕ) : ℤ) : ℝ) + 2⁻¹ - u| := by
      have hval : (((m + 1 : ℕ) : ℤ) : ℝ) + 2⁻¹ - u = (m : ℝ) + 1 + 2⁻¹ - u := by push_cast; ring
      rw [hval, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul : (δ / 2) * ((m + 1 : ℕ) : ℝ) ≤ δ * |(((m + 1 : ℕ) : ℤ) : ℝ) + 2⁻¹ - u| := by
      nlinarith
    push_cast at hmul ⊢
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hneg_le : ∀ m : ℕ, g (Int.negSucc m) ≤
      (1 + (δ / 2) * ((m + 1 : ℕ) : ℝ)) ^ (-p) := by
    intro m
    dsimp [g]
    have habs : (2⁻¹ : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ |(Int.negSucc m : ℝ) + 2⁻¹ - u| := by
      have hval : (Int.negSucc m : ℝ) + 2⁻¹ - u = -((m : ℝ) + 2⁻¹ + u) := by
        rw [Int.cast_negSucc]
        push_cast
        ring
      rw [hval, abs_neg, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul : (δ / 2) * ((m + 1 : ℕ) : ℝ) ≤ δ * |(Int.negSucc m : ℝ) + 2⁻¹ - u| := by
      nlinarith
    push_cast at hmul ⊢
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hsum_pos : Summable (fun m : ℕ ↦ g (m : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) ?_ hsum_nat
    intro m
    simpa [Nat.cast_add] using hpos_le m
  have hsum_neg : Summable (fun m : ℕ ↦ g (Int.negSucc m)) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) hneg_le hsum_nat
  let eZ : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Nat.cast Int.negSucc
      invFun := fun z ↦ match z with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  have hsum_int : Summable g := by
    rw [← Equiv.summable_iff eZ]
    exact Summable.sum (f := g ∘ eZ) hsum_pos hsum_neg
  rw [hshift]
  refine ⟨(Equiv.summable_iff (Equiv.subRight n₀)).mpr hsum_int, ?_⟩
  rw [Equiv.tsum_eq (Equiv.subRight n₀), ← Equiv.tsum_eq eZ, hsum_pos.tsum_sum hsum_neg]
  dsimp [eZ]
  rw [← hsum_pos.sum_add_tsum_nat_add 1]
  simp only [range_one, sum_singleton, Nat.cast_add, Nat.cast_one]
  have hg0 : g 0 ≤ 1 := by
    dsimp [g]
    have hnonneg_term : 0 ≤ δ * |((0 : ℤ) : ℝ) + 2⁻¹ - u| := by positivity
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)
  have hts1 : (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) ≤ (2 + 1 / (p - 1)) * max 1 (δ / 2)⁻¹ :=
    (Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      hpos_le hsum_nat).tsum_le_tsum hpos_le hsum_nat |>.trans htsum_nat
  have hts2 : (∑' k : ℕ, g (Int.negSucc k)) ≤ (2 + 1 / (p - 1)) * max 1 (δ / 2)⁻¹ :=
    hsum_neg.tsum_le_tsum hneg_le hsum_nat |>.trans htsum_nat
  have hmax_half : max 1 (δ / 2)⁻¹ ≤ 2 * max 1 δ⁻¹ := by
    have h1 : (1 : ℝ) ≤ 2 * max 1 δ⁻¹ := by linarith [le_max_left (1 : ℝ) δ⁻¹]
    have h2 : (δ / 2)⁻¹ ≤ 2 * max 1 δ⁻¹ := by
      have heq : (δ / 2)⁻¹ = 2 * δ⁻¹ := by field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 δ⁻¹) zero_le_two
    exact max_le h1 h2
  have h1_le : (1 : ℝ) ≤ max 1 δ⁻¹ := le_max_left _ _
  have hts1' : (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) ≤ (2 + 1 / (p - 1)) * (2 * max 1 δ⁻¹) := by
    simpa [Nat.cast_add] using hts1.trans (mul_le_mul_of_nonneg_left hmax_half (by positivity))
  have hts2' : (∑' k : ℕ, g (Int.negSucc k)) ≤ (2 + 1 / (p - 1)) * (2 * max 1 δ⁻¹) :=
    hts2.trans (mul_le_mul_of_nonneg_left hmax_half (by positivity))
  have hcomb : max 1 δ⁻¹ + (2 + 1 / (p - 1)) * (2 * max 1 δ⁻¹) +
      (2 + 1 / (p - 1)) * (2 * max 1 δ⁻¹) = (9 + 4 / (p - 1)) * max 1 δ⁻¹ := by ring
  norm_cast at hg0 hts1' ⊢
  linarith [hcomb]

/-- Splitting `Fin (n + 1) → ℤ` into head `ℤ` and tail `Fin n → ℤ`. -/
private def piFinSuccEquiv (n : ℕ) : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) where
  toFun m := (m 0, fun j ↦ m j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv m := by ext i; cases i using Fin.cases <;> rfl
  right_inv p := by ext <;> rfl

/-- Product factorization of nonnegative infinite sums over `Fin d → ℤ`. -/
private lemma summable_and_tsum_pi_int {d : ℕ} (F : Fin d → ℤ → ℝ)
    (hnonneg : ∀ i n, 0 ≤ F i n) (hsum : ∀ i, Summable (F i)) :
    Summable (fun m : Fin d → ℤ ↦ ∏ i : Fin d, F i (m i)) ∧
      (∑' m : Fin d → ℤ, ∏ i : Fin d, F i (m i)) = ∏ i : Fin d, ∑' n : ℤ, F i n := by
  induction d with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ n ih =>
    have hprod : (fun m : Fin (n + 1) → ℤ ↦ ∏ i : Fin (n + 1), F i (m i)) =
        (fun p : ℤ × (Fin n → ℤ) ↦ F 0 p.1 * ∏ j : Fin n, F j.succ (p.2 j)) ∘
          piFinSuccEquiv n := by
      ext m
      dsimp [piFinSuccEquiv]
      rw [Fin.prod_univ_succ]
    obtain ⟨hsum_tail, htsum_tail⟩ := ih (fun j ↦ F j.succ) (fun j ↦ hnonneg j.succ)
      (fun j ↦ hsum j.succ)
    have hmul_sum : Summable (fun p : ℤ × (Fin n → ℤ) ↦ F 0 p.1 * ∏ j : Fin n, F j.succ (p.2 j)) :=
      Summable.mul_of_nonneg (hsum 0) hsum_tail (hnonneg 0)
        (fun m' ↦ Finset.prod_nonneg fun j _ ↦ hnonneg j.succ (m' j))
    refine ⟨?_, ?_⟩
    · rw [hprod]
      exact hmul_sum.comp_injective (piFinSuccEquiv n).injective
    · calc (∑' m : Fin (n + 1) → ℤ, ∏ i : Fin (n + 1), F i (m i))
          = ∑' m : Fin (n + 1) → ℤ,
              (fun p : ℤ × (Fin n → ℤ) ↦ F 0 p.1 * ∏ j : Fin n, F j.succ (p.2 j))
                (piFinSuccEquiv n m) := by rw [hprod]; rfl
        _ = ∑' p : ℤ × (Fin n → ℤ), F 0 p.1 * ∏ j : Fin n, F j.succ (p.2 j) :=
              (piFinSuccEquiv n).tsum_eq
                (fun p : ℤ × (Fin n → ℤ) ↦ F 0 p.1 * ∏ j : Fin n, F j.succ (p.2 j))
        _ = ∑' a : ℤ, ∑' b : Fin n → ℤ, F 0 a * ∏ j : Fin n, F j.succ (b j) :=
              hmul_sum.tsum_prod
        _ = ∑' a : ℤ, F 0 a * ∑' b : Fin n → ℤ, ∏ j : Fin n, F j.succ (b j) :=
              tsum_congr fun _ ↦ tsum_mul_left
        _ = (∑' a : ℤ, F 0 a) * ∑' b : Fin n → ℤ, ∏ j : Fin n, F j.succ (b j) :=
              tsum_mul_right
        _ = (∑' a : ℤ, F 0 a) * ∏ j : Fin n, ∑' m : ℤ, F j.succ m := by rw [htsum_tail]
        _ = ∏ i : Fin (n + 1), ∑' m : ℤ, F i m :=
              (Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ ∑' m : ℤ, F i m)).symm

/-- Monotonicity of finite products of nonnegative real numbers. -/
private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Pointwise comparison between the Euclidean radial weight `(1 + ‖x‖)^(-d - η)` and the
coordinatewise product `∏ i : Fin d, (1 + |x i|)^(-(1 + η / d))`. -/
private lemma rpow_neg_one_add_norm_le_prod {d : ℕ} {η : ℝ} (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖x‖) ^ (-(d : ℝ) - η) ≤
      ∏ i : Fin d, (1 + |WithLp.ofLp x i|) ^ (-(1 + η / (d : ℝ))) := by
  by_cases hd : d = 0
  · subst hd
    simp only [Nat.cast_zero, neg_zero, zero_sub, Finset.univ_eq_empty, Finset.prod_empty]
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [norm_nonneg x]) (by linarith)
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hterm : ∀ i : Fin d,
        (1 + ‖x‖) ^ (-(1 + η / (d : ℝ))) ≤
          (1 + |WithLp.ofLp x i|) ^ (-(1 + η / (d : ℝ))) := by
      intro i
      have hi : |WithLp.ofLp x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hexp_neg : -(1 + η / (d : ℝ)) ≤ 0 := by
        have := div_pos hη hd_pos
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp_neg
    calc (1 + ‖x‖) ^ (-(d : ℝ) - η)
        = (1 + ‖x‖) ^ ((d : ℝ) * (-(1 + η / (d : ℝ)))) := by
          congr 1
          field_simp [hd_pos.ne']
          ring
      _ = ((1 + ‖x‖) ^ (-(1 + η / (d : ℝ)))) ^ d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
      _ = ∏ _i : Fin d, (1 + ‖x‖) ^ (-(1 + η / (d : ℝ))) := by simp
      _ ≤ ∏ i : Fin d, (1 + |WithLp.ofLp x i|) ^ (-(1 + η / (d : ℝ))) :=
          prod_le_prod_nonneg Finset.univ (fun _ _ ↦ by positivity) (fun i _ ↦ hterm i)

/-- **`d`-dimensional dyadic lattice sum bound**: for any `η > 0`, levels `k, k' : ℤ`, and
`x₀ : EuclideanSpace ℝ (Fin d)`,
`∑' m : Fin d → ℤ, (1 + ‖x_(k', m) - x₀‖ / 2^k)^(-d - η) ≤ C_lat d η * max 1 ((2^(k - k'))^d)`. -/
theorem tsum_dyadic_center_decay_le {d : ℕ} {η : ℝ} (hη : 0 < η) (k k' : ℤ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Summable (fun m : Fin d → ℤ ↦
      (1 + ‖dyadicCenter (k', m) - x₀‖ / (2 : ℝ) ^ k) ^ (-(d : ℝ) - η)) ∧
    (∑' m : Fin d → ℤ,
      (1 + ‖dyadicCenter (k', m) - x₀‖ / (2 : ℝ) ^ k) ^ (-(d : ℝ) - η)) ≤
      (9 + 4 * (d : ℝ) / η) ^ d * max 1 (((2 : ℝ) ^ (k - k')) ^ d) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨Summable.of_finite, ?_⟩
    let m₀ : Fin 0 → ℤ := Fin.elim0
    rw [tsum_eq_single m₀ (fun m hm ↦ False.elim (hm (Subsingleton.elim m m₀)))]
    simp only [Nat.cast_zero, neg_zero, zero_sub, pow_zero, mul_zero, zero_div, add_zero,
      max_self, mul_one]
    have hdiv : 0 ≤ ‖dyadicCenter (k', m₀) - x₀‖ / (2 : ℝ) ^ k :=
      div_nonneg (norm_nonneg _) (zpow_nonneg zero_le_two k)
    have hge1 : (1 : ℝ) ≤ 1 + ‖dyadicCenter (k', m₀) - x₀‖ / (2 : ℝ) ^ k := by linarith
    have hneg : -η ≤ 0 := by linarith
    have hr := Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 hneg
    rw [Real.one_rpow] at hr
    exact hr
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let p : ℝ := 1 + η / (d : ℝ)
    have hp : 1 < p := by dsimp [p]; linarith [div_pos hη hd_pos]
    let δ : ℝ := (2 : ℝ) ^ (k' - k)
    have hδ : 0 < δ := zpow_pos two_pos _
    let c : Fin d → ℝ := fun i ↦ WithLp.ofLp x₀ i / (2 : ℝ) ^ k'
    let F : Fin d → ℤ → ℝ := fun i n ↦ (1 + δ * |(n : ℝ) + 2⁻¹ - c i|) ^ (-p)
    have h1d : ∀ i : Fin d, Summable (F i) ∧
        (∑' n : ℤ, F i n) ≤ (9 + 4 * (d : ℝ) / η) * max 1 δ⁻¹ := by
      intro i
      obtain ⟨hs, ht⟩ := tsum_int_shift_rpow_le hp hδ (c i)
      refine ⟨hs, ?_⟩
      have hp_sub : 4 / (p - 1) = 4 * (d : ℝ) / η := by
        dsimp [p]
        field_simp [hd_pos.ne', hη.ne']
        ring
      rwa [hp_sub] at ht
    obtain ⟨hsum_prod, htsum_prod⟩ :=
      summable_and_tsum_pi_int F (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        (fun i ↦ (h1d i).1)
    have hpt : ∀ m : Fin d → ℤ,
        (1 + ‖dyadicCenter (k', m) - x₀‖ / (2 : ℝ) ^ k) ^ (-(d : ℝ) - η) ≤
          ∏ i : Fin d, F i (m i) := by
      intro m
      let v : EuclideanSpace ℝ (Fin d) := ((2 : ℝ) ^ (-k)) • (dyadicCenter (k', m) - x₀)
      have hv_norm : ‖v‖ = ‖dyadicCenter (k', m) - x₀‖ / (2 : ℝ) ^ k := by
        dsimp [v]
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
          inv_mul_eq_div]
      have hv_coord : ∀ i : Fin d, |WithLp.ofLp v i| = δ * |(m i : ℝ) + 2⁻¹ - c i| := by
        intro i
        have hv_i : WithLp.ofLp v i =
            (2 : ℝ) ^ (-k) * (((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k' - WithLp.ofLp x₀ i) := rfl
        dsimp [δ, c]
        rw [hv_i]
        have h2k' : (2 : ℝ) ^ k' ≠ 0 := (zpow_pos two_pos k').ne'
        have hpow : (2 : ℝ) ^ (k' - k) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k' := by
          rw [sub_eq_neg_add, zpow_add₀ two_ne_zero]
        have heq : (2 : ℝ) ^ (-k) * (((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k' - WithLp.ofLp x₀ i) =
            (2 : ℝ) ^ (k' - k) * ((m i : ℝ) + 2⁻¹ - WithLp.ofLp x₀ i / (2 : ℝ) ^ k') := by
          rw [hpow]
          field_simp [h2k']
        rw [heq, abs_mul, abs_of_pos (zpow_pos two_pos _)]
      rw [← hv_norm]
      calc (1 + ‖v‖) ^ (-(d : ℝ) - η)
          ≤ ∏ i : Fin d, (1 + |WithLp.ofLp v i|) ^ (-p) :=
            rpow_neg_one_add_norm_le_prod hη v
        _ = ∏ i : Fin d, F i (m i) := by
            refine prod_congr rfl fun i _ ↦ ?_
            dsimp [F]
            rw [hv_coord i]
    have hsum_lhs : Summable (fun m : Fin d → ℤ ↦
        (1 + ‖dyadicCenter (k', m) - x₀‖ / (2 : ℝ) ^ k) ^ (-(d : ℝ) - η)) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) hpt hsum_prod
    refine ⟨hsum_lhs, ?_⟩
    have hδ_inv : δ⁻¹ = (2 : ℝ) ^ (k - k') := by
      dsimp [δ]
      rw [← zpow_neg, neg_sub]
    have hmax_pow : (max 1 δ⁻¹) ^ d = max 1 (((2 : ℝ) ^ (k - k')) ^ d) := by
      rw [hδ_inv]
      rcases le_total 1 ((2 : ℝ) ^ (k - k')) with hle | hge
      · rw [max_eq_right hle, max_eq_right (one_le_pow₀ hle)]
      · rw [max_eq_left hge, max_eq_left (pow_le_one₀ (zpow_nonneg zero_le_two _) hge), one_pow]
    calc (∑' m : Fin d → ℤ,
          (1 + ‖dyadicCenter (k', m) - x₀‖ / (2 : ℝ) ^ k) ^ (-(d : ℝ) - η))
        ≤ ∑' m : Fin d → ℤ, ∏ i : Fin d, F i (m i) :=
          hsum_lhs.tsum_le_tsum hpt hsum_prod
      _ = ∏ i : Fin d, ∑' n : ℤ, F i n := htsum_prod
      _ ≤ ∏ _i : Fin d, ((9 + 4 * (d : ℝ) / η) * max 1 δ⁻¹) :=
          prod_le_prod_nonneg Finset.univ (fun _ _ ↦ by positivity) (fun i _ ↦ (h1d i).2)
      _ = ((9 + 4 * (d : ℝ) / η) * max 1 δ⁻¹) ^ d := by simp
      _ = (9 + 4 * (d : ℝ) / η) ^ d * max 1 (((2 : ℝ) ^ (k - k')) ^ d) := by
          rw [mul_pow, hmax_pow]

/-- Continuity of an `α`-Hölder function (`0 < α`) on a normed space. -/
private lemma continuous_of_holder_rpow {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    {g : E → F} (hg : ∀ x x', ‖g x - g x'‖ ≤ C * ‖x - x'‖ ^ α) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro x₀ ε₀ hε₀
  let δ₀ : ℝ := min 1 ((ε₀ / (2 * C)) ^ α⁻¹)
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ₀, hδ₀, fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx_le : ‖x - x₀‖ ≤ (ε₀ / (2 * C)) ^ α⁻¹ := hx.le.trans (min_le_right _ _)
  have hpow : ‖x - x₀‖ ^ α ≤ ε₀ / (2 * C) := by
    calc ‖x - x₀‖ ^ α ≤ ((ε₀ / (2 * C)) ^ α⁻¹) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) hx_le hα.le
      _ = ε₀ / (2 * C) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
  calc ‖g x - g x₀‖ ≤ C * ‖x - x₀‖ ^ α := hg x x₀
    _ ≤ C * (ε₀ / (2 * C)) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = ε₀ / 2 := by field_simp [hC.ne']
    _ < ε₀ := half_lt_self hε₀

/-- Small-shift cross-scale bound (`δ * ‖y‖ ≤ (1 + ‖z‖) / 2`). -/
private lemma small_shift_integrand_le {d : ℕ} {ε α C₁ C₂ δ : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hαε : α < ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hδ0 : 0 < δ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁_decay : ∀ x, ‖f₁ x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε))
    (hf₁_holder : ∀ x x', ‖f₁ x - f₁ x'‖ ≤ C₂ * ‖x - x'‖ ^ α)
    (hf₂_decay : ∀ x, ‖f₂ x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε))
    {z y : EuclideanSpace ℝ (Fin d)} (hsmall : δ * ‖y‖ ≤ (1 + ‖z‖) / 2) :
    let θ : ℝ := ε / (2 * ((d : ℝ) + ε))
    ‖f₁ (z + δ • y) - f₁ z‖ * ‖f₂ y‖ ≤
      (max C₂ ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) * C₁) *
        δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) *
        (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) := by
  intro θ
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hde_pos : 0 < (d : ℝ) + ε := by linarith
  have hθ_pos : 0 < θ := div_pos hε (by linarith)
  have hθ_le_half : θ ≤ 2⁻¹ := by
    dsimp [θ]
    rw [div_le_iff₀ (by linarith)]
    have h2 : 2⁻¹ * (2 * ((d : ℝ) + ε)) = (d : ℝ) + ε := by ring
    rw [h2]
    exact le_add_of_nonneg_left hd_nonneg
  have hθα_lt : θ * α < ε / 2 := by
    calc θ * α ≤ 2⁻¹ * α := mul_le_mul_of_nonneg_right hθ_le_half hα.le
      _ < 2⁻¹ * ε := mul_lt_mul_of_pos_left hαε (by norm_num)
      _ = ε / 2 := by ring
  let K : ℝ := max C₂ ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁)
  have hK_pos : 0 < K := lt_of_lt_of_le hC₂ (le_max_left _ _)
  have hz_shift : (1 + ‖z‖) / 2 ≤ 1 + ‖z + δ • y‖ := by
    have htri : ‖z‖ ≤ ‖z + δ • y‖ + ‖δ • y‖ := by
      calc ‖z‖ = ‖(z + δ • y) - δ • y‖ := by simp
        _ ≤ ‖z + δ • y‖ + ‖δ • y‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hδ0.le] at htri
    linarith
  have hdecay_shift : ‖f₁ (z + δ • y) - f₁ z‖ ≤
      ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) * (1 + ‖z‖) ^ (-(d : ℝ) - ε) := by
    have h1 : (1 + ‖z + δ • y‖) ^ (-(d : ℝ) - ε) ≤ ((1 + ‖z‖) / 2) ^ (-(d : ℝ) - ε) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hz_shift (by linarith)
    have h2 : ((1 + ‖z‖) / 2) ^ (-(d : ℝ) - ε) =
        (2 : ℝ) ^ ((d : ℝ) + ε) * (1 + ‖z‖) ^ (-(d : ℝ) - ε) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
      have hexp : -(-(d : ℝ) - ε) = (d : ℝ) + ε := by ring
      rw [hexp, mul_comm]
    have h3 : (1 + ‖z‖) ^ (-(d : ℝ) - ε) ≤
        (2 : ℝ) ^ ((d : ℝ) + ε) * (1 + ‖z‖) ^ (-(d : ℝ) - ε) := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) + ε) := Real.one_le_rpow one_le_two hde_pos.le
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z‖) (-(d : ℝ) - ε)]
    have h2pow : (2 : ℝ) ^ ((d : ℝ) + ε + 1) = 2 * (2 : ℝ) ^ ((d : ℝ) + ε) := by
      rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
    calc ‖f₁ (z + δ • y) - f₁ z‖ ≤ ‖f₁ (z + δ • y)‖ + ‖f₁ z‖ := norm_sub_le _ _
      _ ≤ C₁ * (1 + ‖z + δ • y‖) ^ (-(d : ℝ) - ε) + C₁ * (1 + ‖z‖) ^ (-(d : ℝ) - ε) :=
          add_le_add (hf₁_decay _) (hf₁_decay _)
      _ ≤ C₁ * ((2 : ℝ) ^ ((d : ℝ) + ε) * (1 + ‖z‖) ^ (-(d : ℝ) - ε)) +
            C₁ * ((2 : ℝ) ^ ((d : ℝ) + ε) * (1 + ‖z‖) ^ (-(d : ℝ) - ε)) := by
          rw [h2] at h1; gcongr
      _ = ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) * (1 + ‖z‖) ^ (-(d : ℝ) - ε) := by
          rw [h2pow]; ring
  have hholder_shift : ‖f₁ (z + δ • y) - f₁ z‖ ≤ C₂ * δ ^ α * (1 + ‖y‖) ^ α := by
    have hsub : z + δ • y - z = δ • y := add_sub_cancel_left z (δ • y)
    calc ‖f₁ (z + δ • y) - f₁ z‖ ≤ C₂ * ‖z + δ • y - z‖ ^ α := hf₁_holder _ _
      _ = C₂ * (δ * ‖y‖) ^ α := by rw [hsub, norm_smul, Real.norm_of_nonneg hδ0.le]
      _ = C₂ * δ ^ α * ‖y‖ ^ α := by rw [Real.mul_rpow hδ0.le (norm_nonneg _), mul_assoc]
      _ ≤ C₂ * δ ^ α * (1 + ‖y‖) ^ α := by gcongr; linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hp1 := Real.rpow_le_rpow (norm_nonneg _) hholder_shift hθ_pos.le
  have hp2 := Real.rpow_le_rpow (norm_nonneg _) hdecay_shift h1θ.le
  have hmul := mul_le_mul hp1 hp2 (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (by positivity) _)
  have hnorm_id : ‖f₁ (z + δ • y) - f₁ z‖ ^ θ * ‖f₁ (z + δ • y) - f₁ z‖ ^ (1 - θ) =
      ‖f₁ (z + δ • y) - f₁ z‖ := by
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : θ + (1 - θ) ≠ 0)]; simp
  rw [hnorm_id] at hmul
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
    Real.mul_rpow hC₂.le (Real.rpow_nonneg hδ0.le _),
    ← Real.rpow_mul hδ0.le, ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity)] at hmul
  have hK_rpow : C₂ ^ θ * ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) ^ (1 - θ) ≤ K := by
    calc C₂ ^ θ * ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) ^ (1 - θ)
        ≤ K ^ θ * K ^ (1 - θ) :=
          mul_le_mul (Real.rpow_le_rpow hC₂.le (le_max_left _ _) hθ_pos.le)
            (Real.rpow_le_rpow (by positivity) (le_max_right _ _) h1θ.le)
            (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hK_pos.le _)
      _ = K := by rw [← Real.rpow_add hK_pos, add_sub_cancel, Real.rpow_one]
  have hz_exp : (-(d : ℝ) - ε) * (1 - θ) = -(d : ℝ) - ε / 2 := by
    dsimp [θ]; field_simp [hde_pos.ne']; ring
  rw [hz_exp, mul_comm α θ] at hmul
  have hy_exp : (1 + ‖y‖) ^ (θ * α - (d : ℝ) - ε) ≤ (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith)
  calc ‖f₁ (z + δ • y) - f₁ z‖ * ‖f₂ y‖
      ≤ (C₂ ^ θ * δ ^ (θ * α) * (1 + ‖y‖) ^ (θ * α) *
          (((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) ^ (1 - θ) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2))) *
          (C₁ * (1 + ‖y‖) ^ (-(d : ℝ) - ε)) :=
        mul_le_mul hmul (hf₂_decay y) (norm_nonneg _) (by positivity)
    _ = (C₂ ^ θ * ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) ^ (1 - θ)) * C₁ *
          δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) *
          ((1 + ‖y‖) ^ (θ * α) * (1 + ‖y‖) ^ (-(d : ℝ) - ε)) := by ring
    _ = (C₂ ^ θ * ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) ^ (1 - θ)) * C₁ *
          δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) *
          (1 + ‖y‖) ^ (θ * α - (d : ℝ) - ε) := by
        rw [← Real.rpow_add (by positivity)]; congr 2; ring
    _ ≤ K * C₁ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) *
          (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) := by
        gcongr

/-- **Gram-matrix inner product bound** (`k' ≤ k`): for `0 < α < ε`, `C₁, C₂ > 0`, and
`Q = (k, m)`, `Q' = (k', m')` with `k' ≤ k`,
`‖∫ x, vaguelet f Q x * star (vaguelet f Q' x)‖ ≤`
`C_gram * 2^((k' - k)*(d/2 + θ*α)) * (1 + ‖x_Q - x_Q'‖ / 2^k)^(-d - ε/2)`. -/
theorem vaguelet_gram_bound_of_le {d : ℕ} {ε α C₁ C₂ : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hαε : α < ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_zero : ∀ Q, ∫ x : EuclideanSpace ℝ (Fin d), f Q x = 0)
    (hf_decay : ∀ Q x, ‖f Q x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε))
    (hf_holder : ∀ Q x x', ‖f Q x - f Q x'‖ ≤ C₂ * ‖x - x'‖ ^ α)
    {Q Q' : DyadicCubeIdx d} (hk : Q'.1 ≤ Q.1) :
    let θ : ℝ := ε / (2 * ((d : ℝ) + ε))
    let I₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2)
    let K₀ : ℝ := max C₂ ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) * C₁
    let C_gram : ℝ :=
      (C₂ * C₁ + K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 +
        (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) * (3 : ℝ) ^ ((d : ℝ) + ε / 2) * max 1 I₀
    ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)‖ ≤
      C_gram * (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2 + θ * α)) *
        (1 + ‖dyadicCenter Q - dyadicCenter Q'‖ / dyadicSidelength Q) ^ (-(d : ℝ) - ε / 2) := by
  intro θ I₀ K₀ C_gram
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hde_pos : 0 < (d : ℝ) + ε := by linarith
  have hθ_pos : 0 < θ := div_pos hε (by linarith)
  have hθ_le_half : θ ≤ 2⁻¹ := by
    dsimp [θ]
    rw [div_le_iff₀ (by linarith)]
    have h2 : 2⁻¹ * (2 * ((d : ℝ) + ε)) = (d : ℝ) + ε := by ring
    rw [h2]
    exact le_add_of_nonneg_left hd_nonneg
  have hθα_lt : θ * α < ε / 2 := by
    calc θ * α ≤ 2⁻¹ * α := mul_le_mul_of_nonneg_right hθ_le_half hα.le
      _ < 2⁻¹ * ε := mul_lt_mul_of_pos_left hαε (by norm_num)
      _ = ε / 2 := by ring
  have hI₀_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2)) volume :=
    integrable_rpow_neg_one_add_norm (half_pos hε)
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hK₀_pos : 0 < K₀ := by
    dsimp [K₀]
    exact mul_pos (lt_of_lt_of_le hC₂ (le_max_left _ _)) hC₁
  let δ : ℝ := (2 : ℝ) ^ (Q'.1 - Q.1)
  have hδ0 : 0 < δ := zpow_pos two_pos _
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    calc (2 : ℝ) ^ (Q'.1 - Q.1) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ one_le_two (sub_nonpos.mpr hk)
      _ = 1 := zpow_zero 2
  let z : EuclideanSpace ℝ (Fin d) := (dyadicSidelength Q)⁻¹ • (dyadicCenter Q' - dyadicCenter Q)
  have hz_norm : ‖z‖ = ‖dyadicCenter Q - dyadicCenter Q'‖ / dyadicSidelength Q := by
    dsimp [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (dyadicSidelength_pos Q).le),
      norm_sub_rev, inv_mul_eq_div]
  have hscale_rel : ∀ y : EuclideanSpace ℝ (Fin d),
      (dyadicSidelength Q)⁻¹ • (dyadicCenter Q' + dyadicSidelength Q' • y - dyadicCenter Q) =
        z + δ • y := by
    intro y
    have h1 : dyadicCenter Q' + dyadicSidelength Q' • y - dyadicCenter Q =
        (dyadicCenter Q' - dyadicCenter Q) + dyadicSidelength Q' • y := by abel
    rw [h1, smul_add, ← mul_smul]
    congr 1
    dsimp [δ]
    rw [dyadicSidelength_def, dyadicSidelength_def, sub_eq_neg_add, zpow_add₀ two_ne_zero, zpow_neg]
  have hmeas_scale :
      (dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * (dyadicMeasure Q') ^ (-(2⁻¹ : ℝ)) * dyadicMeasure Q' =
        (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)) := by
    rw [dyadicMeasure_def, dyadicMeasure_def, dyadicSidelength_def, dyadicSidelength_def]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ Q.1) d, ← Real.rpow_natCast ((2 : ℝ) ^ Q'.1) d,
      ← Real.rpow_mul (zpow_nonneg zero_le_two _),
      ← Real.rpow_mul (zpow_nonneg zero_le_two _)]
    have h2Q : ((2 : ℝ) ^ Q.1) = (2 : ℝ) ^ (Q.1 : ℝ) := (Real.rpow_intCast 2 Q.1).symm
    have h2Q' : ((2 : ℝ) ^ Q'.1) = (2 : ℝ) ^ (Q'.1 : ℝ) := (Real.rpow_intCast 2 Q'.1).symm
    rw [h2Q, h2Q', ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  have hf_int : ∀ R : DyadicCubeIdx d, Integrable (f R) volume := fun R ↦ by
    refine ((integrable_rpow_neg_one_add_norm hε).const_mul C₁).mono'
      (continuous_of_holder_rpow hC₂ hα (hf_holder R)).aestronglyMeasurable ?_
    filter_upwards with x
    exact hf_decay R x
  have hvag_int : ∀ R : DyadicCubeIdx d, Integrable (vaguelet f R) volume := fun R ↦ by
    change Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((dyadicMeasure R) ^ (-(2⁻¹ : ℝ)) : ℝ) *
        f R ((dyadicSidelength R)⁻¹ • (x - dyadicCenter R))) volume
    have h1 : Integrable (fun x ↦ f R ((dyadicSidelength R)⁻¹ • (x - dyadicCenter R))) volume := by
      have hsub := (hf_int R).comp_smul (inv_ne_zero (dyadicSidelength_pos R).ne')
      exact hsub.comp_sub_right (dyadicCenter R)
    exact h1.const_mul _
  have hzero_term :
      ∫ x : EuclideanSpace ℝ (Fin d),
        vaguelet f Q (dyadicCenter Q') * star (vaguelet f Q' x) = 0 := by
    rw [integral_const_mul]
    have hstar : (∫ x : EuclideanSpace ℝ (Fin d), star (vaguelet f Q' x)) =
        star (∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q' x) := by
      change (∫ x : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (vaguelet f Q' x)) =
        starRingEnd ℂ (∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q' x)
      exact integral_conj
    rw [hstar, integral_vaguelet_eq_zero Q' (hf_zero Q'), star_zero, mul_zero]
  have hint_sub :
      (∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)) =
        ∫ x : EuclideanSpace ℝ (Fin d),
          (vaguelet f Q x - vaguelet f Q (dyadicCenter Q')) * star (vaguelet f Q' x) := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (vaguelet f Q x - vaguelet f Q (dyadicCenter Q')) * star (vaguelet f Q' x)) =
        fun x ↦ vaguelet f Q x * star (vaguelet f Q' x) -
          vaguelet f Q (dyadicCenter Q') * star (vaguelet f Q' x) := by
      ext x; ring
    have hcont_vag : ∀ R : DyadicCubeIdx d, Continuous (vaguelet f R) := fun R ↦ by
      have haff : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
          (dyadicSidelength R)⁻¹ • (x - dyadicCenter R)) :=
        (continuous_id.sub continuous_const).const_smul (dyadicSidelength R)⁻¹
      change Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((dyadicMeasure R) ^ (-(2⁻¹ : ℝ)) : ℝ) *
          f R ((dyadicSidelength R)⁻¹ • (x - dyadicCenter R)))
      exact continuous_const.mul ((continuous_of_holder_rpow hC₂ hα (hf_holder R)).comp haff)
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        vaguelet f Q x * star (vaguelet f Q' x)) volume := by
      refine ((hvag_int Q').norm.const_mul
        ((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * C₁)).mono'
        ((hcont_vag Q).mul (hcont_vag Q').star).aestronglyMeasurable ?_
      filter_upwards with x
      rw [norm_mul, norm_star]
      have hbQ : ‖vaguelet f Q x‖ ≤ (dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * C₁ := by
        simp only [vaguelet_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (dyadicMeasure_pos Q).le _)]
        have hn : 0 ≤ ‖(dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q)‖ := norm_nonneg _
        have hle1 : (1 + ‖(dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q)‖) ^ (-(d : ℝ) - ε) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith)
            (by linarith [hd_nonneg])
        have hfx : ‖f Q ((dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q))‖ ≤ C₁ := by
          simpa using (hf_decay Q _).trans (mul_le_mul_of_nonneg_left hle1 hC₁.le)
        exact mul_le_mul_of_nonneg_left hfx (Real.rpow_nonneg (dyadicMeasure_pos Q).le _)
      exact mul_le_mul_of_nonneg_right hbQ (norm_nonneg _)
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        vaguelet f Q (dyadicCenter Q') * star (vaguelet f Q' x)) volume := by
      refine ((hvag_int Q').norm.const_mul ‖vaguelet f Q (dyadicCenter Q')‖).mono'
        (continuous_const.mul (hcont_vag Q').star).aestronglyMeasurable ?_
      filter_upwards with x
      rw [norm_mul, norm_star]
    rw [hlin, integral_sub hint1 hint2, hzero_term, sub_zero]
  have hcov :
      (∫ x : EuclideanSpace ℝ (Fin d),
        (vaguelet f Q x - vaguelet f Q (dyadicCenter Q')) * star (vaguelet f Q' x)) =
      (((2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ y : EuclideanSpace ℝ (Fin d), (f Q (z + δ • y) - f Q z) * star (f Q' y) := by
    have hstep := integral_comp_sidelength_add_center Q' (fun x ↦
      (vaguelet f Q x - vaguelet f Q (dyadicCenter Q')) * star (vaguelet f Q' x))
    have hsimp : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (vaguelet f Q (dyadicCenter Q' + dyadicSidelength Q' • y) -
          vaguelet f Q (dyadicCenter Q')) *
          star (vaguelet f Q' (dyadicCenter Q' + dyadicSidelength Q' • y))) =
        fun y ↦ (((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * (dyadicMeasure Q') ^ (-(2⁻¹ : ℝ)) : ℝ) : ℂ) *
          ((f Q (z + δ • y) - f Q z) * star (f Q' y)) := by
      ext y
      simp only [vaguelet_def, add_sub_cancel_left,
        inv_smul_smul₀ (dyadicSidelength_pos Q').ne']
      rw [hscale_rel y]
      dsimp [z]
      push_cast
      simp only [map_mul, Complex.conj_ofReal]
      ring
    rw [hsimp, integral_const_mul] at hstep
    have hm_ne : (dyadicMeasure Q') ≠ 0 := (dyadicMeasure_pos Q').ne'
    have hstep' :
        (((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * (dyadicMeasure Q') ^ (-(2⁻¹ : ℝ)) : ℝ) : ℂ) *
          ∫ y : EuclideanSpace ℝ (Fin d), (f Q (z + δ • y) - f Q z) * star (f Q' y) =
        (dyadicMeasure Q')⁻¹ •
          ∫ x : EuclideanSpace ℝ (Fin d),
            (vaguelet f Q x - vaguelet f Q (dyadicCenter Q')) * star (vaguelet f Q' x) := hstep
    have hmul_eq : (dyadicMeasure Q') •
        ((((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * (dyadicMeasure Q') ^ (-(2⁻¹ : ℝ)) : ℝ) : ℂ) *
          ∫ y : EuclideanSpace ℝ (Fin d), (f Q (z + δ • y) - f Q z) * star (f Q' y)) =
        ∫ x : EuclideanSpace ℝ (Fin d),
          (vaguelet f Q x - vaguelet f Q (dyadicCenter Q')) * star (vaguelet f Q' x) := by
      rw [hstep', smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    rw [← hmul_eq, Complex.real_smul, ← mul_assoc]
    congr 1
    push_cast
    exact_mod_cast (by linarith [hmeas_scale] :
      dyadicMeasure Q' * ((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * (dyadicMeasure Q') ^ (-(2⁻¹ : ℝ))) =
        (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)))
  rw [hint_sub, hcov, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), ← hz_norm]
  have hδ_rpow : δ ^ (θ * α) = (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * (θ * α)) := by
    dsimp [δ]
    rw [← Real.rpow_intCast 2 (Q'.1 - Q.1), ← Real.rpow_mul two_pos.le]
    congr 1
    push_cast
    ring
  have hsplit_pow : (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2 + θ * α)) =
      (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)) * δ ^ (θ * α) := by
    rw [hδ_rpow, ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [hsplit_pow]
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | δ * ‖y‖ ≤ (1 + ‖z‖) / 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_const.mul continuous_norm).measurable measurable_const
  have hbQ : ∀ w, ‖f Q w‖ ≤ C₁ := fun w ↦ by
    have hle1 : (1 + ‖w‖) ^ (-(d : ℝ) - ε) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [norm_nonneg w])
        (by linarith)
    exact (hf_decay Q w).trans (by simpa using mul_le_mul_of_nonneg_left hle1 hC₁.le)
  have hcont_fQ_shift : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ f Q (z + δ • y)) :=
    (continuous_of_holder_rpow hC₂ hα (hf_holder Q)).comp
      (continuous_const.add (continuous_id.const_smul δ))
  have hcont_fQ' : Continuous (f Q') := continuous_of_holder_rpow hC₂ hα (hf_holder Q')
  have hint_prod : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (f Q (z + δ • y) - f Q z) * star (f Q' y)) volume := by
    refine ((hf_int Q').norm.const_mul (2 * C₁)).mono'
      ((hcont_fQ_shift.sub continuous_const).mul hcont_fQ'.star).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul, norm_star]
    have hdiff : ‖f Q (z + δ • y) - f Q z‖ ≤ 2 * C₁ := by
      calc ‖f Q (z + δ • y) - f Q z‖ ≤ ‖f Q (z + δ • y)‖ + ‖f Q z‖ := norm_sub_le _ _
        _ ≤ C₁ + C₁ := add_le_add (hbQ _) (hbQ _)
        _ = 2 * C₁ := by ring
    exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
  have hpiece1 : ‖∫ y in S, (f Q (z + δ • y) - f Q z) * star (f Q' y)‖ ≤
      K₀ * I₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
    calc ‖∫ y in S, (f Q (z + δ • y) - f Q z) * star (f Q' y)‖
        ≤ ∫ y in S, ‖(f Q (z + δ • y) - f Q z) * star (f Q' y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in S, K₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) *
            (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) := by
          refine setIntegral_mono_on (hint_prod.norm.integrableOn)
            ((hI₀_int.const_mul _).integrableOn) hS_meas fun y hyS ↦ ?_
          rw [norm_mul, norm_star]
          exact small_shift_integrand_le hε hα hαε hC₁ hC₂ hδ0
            (hf_decay Q) (hf_holder Q) (hf_decay Q') hyS
      _ ≤ ∫ y, K₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) *
            (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) :=
          setIntegral_le_integral (hI₀_int.const_mul _)
            (Eventually.of_forall fun _ ↦ by positivity)
      _ = K₀ * I₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
          rw [integral_const_mul]; ring
  have hint_2a : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ f Q (z + δ • y) * star (f Q' y)) volume := by
    refine ((hf_int Q').norm.const_mul C₁).mono'
      (hcont_fQ_shift.mul hcont_fQ'.star).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hbQ _) (norm_nonneg _)
  have hint_2b : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ f Q z * star (f Q' y)) volume := by
    refine ((hf_int Q').norm.const_mul ‖f Q z‖).mono'
      (continuous_const.mul hcont_fQ'.star).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul, norm_star]
  have hpiece2a : ‖∫ y in Sᶜ, f Q (z + δ • y) * star (f Q' y)‖ ≤
      (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 * I₀ * δ ^ (θ * α) *
        (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
    have hy_bound : ∀ y ∈ Sᶜ, ‖f Q' y‖ ≤
        (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ * δ ^ ((d : ℝ) + ε) *
          (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
      intro y hySc
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hySc
      have hy_gt : (1 + ‖z‖) / (2 * δ) < 1 + ‖y‖ := by
        have : (1 + ‖z‖) / (2 * δ) < ‖y‖ := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        linarith
      have hpow : (1 + ‖y‖) ^ (-(d : ℝ) - ε) ≤
          ((1 + ‖z‖) / (2 * δ)) ^ (-(d : ℝ) - ε) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hy_gt.le (by linarith)
      have hsplit : ((1 + ‖z‖) / (2 * δ)) ^ (-(d : ℝ) - ε) =
          (2 : ℝ) ^ ((d : ℝ) + ε) * δ ^ ((d : ℝ) + ε) * (1 + ‖z‖) ^ (-(d : ℝ) - ε) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          mul_inv_rev 2 δ, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hδ0.le, Real.inv_rpow zero_le_two,
          ← Real.rpow_neg hδ0.le, ← Real.rpow_neg zero_le_two]
        have hexp : -(-(d : ℝ) - ε) = (d : ℝ) + ε := by ring
        rw [hexp]
        ring
      have hz_exp : (1 + ‖z‖) ^ (-(d : ℝ) - ε) ≤ (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)
      calc ‖f Q' y‖ ≤ C₁ * (1 + ‖y‖) ^ (-(d : ℝ) - ε) := hf_decay Q' y
        _ ≤ C₁ * ((2 : ℝ) ^ ((d : ℝ) + ε) * δ ^ ((d : ℝ) + ε) *
              (1 + ‖z‖) ^ (-(d : ℝ) - ε)) := by
            rw [hsplit] at hpow
            exact mul_le_mul_of_nonneg_left hpow hC₁.le
        _ ≤ C₁ * ((2 : ℝ) ^ ((d : ℝ) + ε) * δ ^ ((d : ℝ) + ε) *
              (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_exp (by positivity)) hC₁.le
        _ = (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ * δ ^ ((d : ℝ) + ε) *
              (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by ring
    have hint_fQ_shift : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖f Q (z + δ • y)‖) volume :=
      ((hf_int Q).norm.comp_add_left z).comp_smul hδ0.ne'
    have hint_fQ_scale :
        (∫ y : EuclideanSpace ℝ (Fin d), ‖f Q (z + δ • y)‖) ≤
          δ ^ (-(d : ℝ)) * (C₁ * I₀) := by
      have h1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖f Q (z + δ • y)‖) =
          fun y ↦ ‖f Q (δ • (y + δ⁻¹ • z))‖ := by
        ext y
        rw [smul_add, smul_inv_smul₀ hδ0.ne', add_comm]
      rw [h1, integral_add_right_eq_self (fun w ↦ ‖f Q (δ • w)‖) (δ⁻¹ • z),
        Measure.integral_comp_smul_of_nonneg volume (fun w ↦ ‖f Q w‖) δ (hR := hδ0.le),
        finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast δ d,
        ← Real.rpow_neg hδ0.le]
      have hint_w : (∫ w : EuclideanSpace ℝ (Fin d), ‖f Q w‖) ≤ C₁ * I₀ := by
        calc (∫ w : EuclideanSpace ℝ (Fin d), ‖f Q w‖)
            ≤ ∫ w : EuclideanSpace ℝ (Fin d), C₁ * (1 + ‖w‖) ^ (-(d : ℝ) - ε / 2) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hI₀_int.const_mul _) (Eventually.of_forall fun w ↦ ?_)
              have hexp : (1 + ‖w‖) ^ (-(d : ℝ) - ε) ≤ (1 + ‖w‖) ^ (-(d : ℝ) - ε / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) (by linarith)
              exact (hf_decay Q w).trans (mul_le_mul_of_nonneg_left hexp hC₁.le)
          _ = C₁ * I₀ := integral_const_mul _ _
      exact mul_le_mul_of_nonneg_left hint_w (Real.rpow_nonneg hδ0.le _)
    have hδ_comb : δ ^ ((d : ℝ) + ε) * δ ^ (-(d : ℝ)) ≤ δ ^ (θ * α) := by
      rw [← Real.rpow_add hδ0]
      have hexp : (d : ℝ) + ε + -(d : ℝ) = ε := by ring
      rw [hexp]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)
    calc ‖∫ y in Sᶜ, f Q (z + δ • y) * star (f Q' y)‖
        ≤ ∫ y in Sᶜ, ‖f Q (z + δ • y) * star (f Q' y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Sᶜ, ((2 : ℝ) ^ ((d : ℝ) + ε) * C₁ * δ ^ ((d : ℝ) + ε) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2)) * ‖f Q (z + δ • y)‖ := by
          refine setIntegral_mono_on hint_2a.norm.integrableOn
            (hint_fQ_shift.const_mul _).integrableOn
            hS_meas.compl fun y hySc ↦ ?_
          rw [norm_mul, norm_star, mul_comm]
          exact mul_le_mul_of_nonneg_right (hy_bound y hySc) (norm_nonneg _)
      _ ≤ ∫ y, ((2 : ℝ) ^ ((d : ℝ) + ε) * C₁ * δ ^ ((d : ℝ) + ε) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2)) * ‖f Q (z + δ • y)‖ :=
          setIntegral_le_integral
            (hint_fQ_shift.const_mul _)
            (Eventually.of_forall fun _ ↦ by positivity)
      _ = ((2 : ℝ) ^ ((d : ℝ) + ε) * C₁ * δ ^ ((d : ℝ) + ε) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2)) *
            ∫ y, ‖f Q (z + δ • y)‖ := integral_const_mul _ _
      _ ≤ ((2 : ℝ) ^ ((d : ℝ) + ε) * C₁ * δ ^ ((d : ℝ) + ε) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2)) * (δ ^ (-(d : ℝ)) * (C₁ * I₀)) := by
          gcongr
      _ = (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 * I₀ *
            (δ ^ ((d : ℝ) + ε) * δ ^ (-(d : ℝ))) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by ring
      _ ≤ (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 * I₀ * δ ^ (θ * α) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by gcongr
  have hpiece2b : ‖∫ y in Sᶜ, f Q z * star (f Q' y)‖ ≤
      (2 : ℝ) ^ (ε / 2) * C₁ ^ 2 * I₀ * δ ^ (θ * α) *
        (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
    have hy_tail : ∀ y ∈ Sᶜ, ‖f Q' y‖ ≤
        (2 : ℝ) ^ (ε / 2) * C₁ * δ ^ (ε / 2) * (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) := by
      intro y hySc
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hySc
      have hy_gt : (2 * δ)⁻¹ < 1 + ‖y‖ := by
        have h2δy : 1 < 2 * δ * ‖y‖ := by linarith [norm_nonneg z]
        have h2δ_pos : 0 < 2 * δ := by positivity
        have h1 : (2 * δ)⁻¹ < ‖y‖ := by
          calc (2 * δ)⁻¹ = 1 * (2 * δ)⁻¹ := (one_mul _).symm
            _ < (2 * δ * ‖y‖) * (2 * δ)⁻¹ := mul_lt_mul_of_pos_right h2δy (inv_pos.mpr h2δ_pos)
            _ = ‖y‖ := by field_simp [h2δ_pos.ne']
        linarith
      have hpow : (1 + ‖y‖) ^ (-ε / 2) ≤ ((2 * δ)⁻¹) ^ (-ε / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hy_gt.le (by linarith)
      have hpow_eq : ((2 * δ)⁻¹) ^ (-ε / 2) = (2 : ℝ) ^ (ε / 2) * δ ^ (ε / 2) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          Real.mul_rpow zero_le_two hδ0.le]
        have hexp : -(-ε / 2) = ε / 2 := by ring
        rw [hexp]
      have hsplit : (1 + ‖y‖) ^ (-(d : ℝ) - ε) =
          (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) * (1 + ‖y‖) ^ (-ε / 2) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      calc ‖f Q' y‖ ≤ C₁ * (1 + ‖y‖) ^ (-(d : ℝ) - ε) := hf_decay Q' y
        _ = C₁ * ((1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) * (1 + ‖y‖) ^ (-ε / 2)) := by rw [hsplit]
        _ ≤ C₁ * ((1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) *
              ((2 : ℝ) ^ (ε / 2) * δ ^ (ε / 2))) := by
            rw [hpow_eq] at hpow; gcongr
        _ = (2 : ℝ) ^ (ε / 2) * C₁ * δ ^ (ε / 2) * (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) := by ring
    have hδ_le : δ ^ (ε / 2) ≤ δ ^ (θ * α) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hθα_lt.le
    have hz_decay : ‖f Q z‖ ≤ C₁ * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
      have hexp : (1 + ‖z‖) ^ (-(d : ℝ) - ε) ≤ (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)
      exact (hf_decay Q z).trans (mul_le_mul_of_nonneg_left hexp hC₁.le)
    let c2b : ℝ := ‖f Q z‖ * ((2 : ℝ) ^ (ε / 2) * C₁ * δ ^ (ε / 2))
    calc ‖∫ y in Sᶜ, f Q z * star (f Q' y)‖
        ≤ ∫ y in Sᶜ, ‖f Q z * star (f Q' y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Sᶜ, c2b * (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) := by
          refine setIntegral_mono_on hint_2b.norm.integrableOn
            (hI₀_int.const_mul c2b).integrableOn hS_meas.compl fun y hySc ↦ ?_
          rw [norm_mul, norm_star]
          dsimp [c2b]
          calc ‖f Q z‖ * ‖f Q' y‖
              ≤ ‖f Q z‖ * ((2 : ℝ) ^ (ε / 2) * C₁ * δ ^ (ε / 2) *
                  (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2)) :=
                mul_le_mul_of_nonneg_left (hy_tail y hySc) (norm_nonneg _)
            _ = (‖f Q z‖ * ((2 : ℝ) ^ (ε / 2) * C₁ * δ ^ (ε / 2))) *
                  (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) := by ring
      _ ≤ ∫ y, c2b * (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2) :=
          setIntegral_le_integral (hI₀_int.const_mul c2b)
            (Eventually.of_forall fun _ ↦ by positivity)
      _ = c2b * I₀ := integral_const_mul _ _
      _ ≤ (C₁ * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2)) *
            ((2 : ℝ) ^ (ε / 2) * C₁ * δ ^ (θ * α)) * I₀ := by
          dsimp [c2b]
          gcongr
      _ = (2 : ℝ) ^ (ε / 2) * C₁ ^ 2 * I₀ * δ ^ (θ * α) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by ring
  have hpiece2 : ‖∫ y in Sᶜ, (f Q (z + δ • y) - f Q z) * star (f Q' y)‖ ≤
      ((2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) *
        I₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
    have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (f Q (z + δ • y) - f Q z) * star (f Q' y)) =
        fun y ↦ f Q (z + δ • y) * star (f Q' y) - f Q z * star (f Q' y) := by
      ext y; ring
    rw [hlin, integral_sub hint_2a.integrableOn hint_2b.integrableOn]
    calc ‖(∫ y in Sᶜ, f Q (z + δ • y) * star (f Q' y)) -
            ∫ y in Sᶜ, f Q z * star (f Q' y)‖
        ≤ ‖∫ y in Sᶜ, f Q (z + δ • y) * star (f Q' y)‖ +
            ‖∫ y in Sᶜ, f Q z * star (f Q' y)‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 * I₀ * δ ^ (θ * α) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) +
          (2 : ℝ) ^ (ε / 2) * C₁ ^ 2 * I₀ * δ ^ (θ * α) *
            (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := add_le_add hpiece2a hpiece2b
      _ = ((2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) *
            I₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by ring
  rw [← MeasureTheory.integral_add_compl hS_meas hint_prod]
  have hsum_pieces :
      ‖(∫ y in S, (f Q (z + δ • y) - f Q z) * star (f Q' y)) +
        ∫ y in Sᶜ, (f Q (z + δ • y) - f Q z) * star (f Q' y)‖ ≤
        C_gram * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by
    have htri := norm_add_le
      (∫ y in S, (f Q (z + δ • y) - f Q z) * star (f Q' y))
      (∫ y in Sᶜ, (f Q (z + δ • y) - f Q z) * star (f Q' y))
    have htot : (K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) *
        I₀ ≤ C_gram := by
      dsimp [C_gram]
      have h1 : K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2 ≤
          C₂ * C₁ + K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2 := by
        linarith [show 0 ≤ C₂ * C₁ by positivity]
      have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) + ε / 2) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h3 : I₀ ≤ max 1 I₀ := le_max_right _ _
      calc (K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) * I₀
          = (K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) * 1 * I₀ := by
            ring
        _ ≤ (C₂ * C₁ + K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 +
              (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) * (3 : ℝ) ^ ((d : ℝ) + ε / 2) * max 1 I₀ := by
            gcongr
    calc ‖(∫ y in S, (f Q (z + δ • y) - f Q z) * star (f Q' y)) +
            ∫ y in Sᶜ, (f Q (z + δ • y) - f Q z) * star (f Q' y)‖
        ≤ K₀ * I₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) +
            ((2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) *
              I₀ * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by linarith
      _ = ((K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 + (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) * I₀) *
            δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by ring
      _ ≤ C_gram * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by gcongr
  calc (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)) *
        ‖(∫ y in S, (f Q (z + δ • y) - f Q z) * star (f Q' y)) +
          ∫ y in Sᶜ, (f Q (z + δ • y) - f Q z) * star (f Q' y)‖
      ≤ (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)) *
          (C_gram * δ ^ (θ * α) * (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2)) := by gcongr
    _ = C_gram * ((2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)) * δ ^ (θ * α)) *
          (1 + ‖z‖) ^ (-(d : ℝ) - ε / 2) := by ring

/-- Symmetry of the Gram inner product norm `‖⟨g^(Q), g^(Q')⟩‖ = ‖⟨g^(Q'), g^(Q)⟩‖`. -/
theorem norm_integral_vaguelet_mul_star_symm {d : ℕ}
    (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ) (Q Q' : DyadicCubeIdx d) :
    ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)‖ =
      ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q' x * star (vaguelet f Q x)‖ := by
  have hconj :
      star (∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q' x * star (vaguelet f Q x)) =
        ∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x) := by
    have h1 :
        star (∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q' x * star (vaguelet f Q x)) =
          ∫ x : EuclideanSpace ℝ (Fin d), star (vaguelet f Q' x * star (vaguelet f Q x)) := by
      change starRingEnd ℂ
          (∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q' x * star (vaguelet f Q x)) =
        ∫ x : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (vaguelet f Q' x * star (vaguelet f Q x))
      exact integral_conj.symm
    rw [h1]
    congr 1
    ext x
    simp [mul_comm]
  rw [← hconj, norm_star]

/-- **Uniform weighted Schur row-sum bound** for Coifman–Meyer vaguelet families (`0 < α < ε`):
there exists `A > 0` depending only on `d, ε, α, C₁, C₂` such that for every finite set `S`
of dyadic cubes and every `Q ∈ S`,
`∑ Q' ∈ S, ‖∫ x, vaguelet f Q x * star (vaguelet f Q' x)‖ * (|Q'| / |Q|)^(1/2) ≤ A`. -/
theorem vaguelet_weighted_schur_sum_le {d : ℕ} {ε α C₁ C₂ : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hαε : α < ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ Q, ∫ x : EuclideanSpace ℝ (Fin d), f Q x = 0) →
      (∀ Q x, ‖f Q x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) →
      (∀ Q x x', ‖f Q x - f Q x'‖ ≤ C₂ * ‖x - x'‖ ^ α) →
      ∀ (S : Finset (DyadicCubeIdx d)), ∀ Q ∈ S,
        ∑ Q' ∈ S,
          ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)‖ *
            (dyadicMeasure Q' / dyadicMeasure Q) ^ (2⁻¹ : ℝ) ≤ A := by
  let θ : ℝ := ε / (2 * ((d : ℝ) + ε))
  let I₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), (1 + ‖y‖) ^ (-(d : ℝ) - ε / 2)
  let K₀ : ℝ := max C₂ ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) * C₁
  let C_gram : ℝ :=
    (C₂ * C₁ + K₀ + (2 : ℝ) ^ ((d : ℝ) + ε) * C₁ ^ 2 +
      (2 : ℝ) ^ (ε / 2) * C₁ ^ 2) * (3 : ℝ) ^ ((d : ℝ) + ε / 2) * max 1 I₀
  let C_lat : ℝ := (9 + 4 * (d : ℝ) / (ε / 2)) ^ d
  let r₀ : ℝ := (2 : ℝ) ^ (-(θ * α))
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hθ_pos : 0 < θ := div_pos hε (by linarith)
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hCgram_pos : 0 < C_gram := by
    dsimp [C_gram, K₀]
    have : 0 < max C₂ ((2 : ℝ) ^ ((d : ℝ) + ε + 1) * C₁) := lt_of_lt_of_le hC₂ (le_max_left _ _)
    positivity
  have hClat_pos : 0 < C_lat := by dsimp [C_lat]; positivity
  have hr₀_nonneg : 0 ≤ r₀ := Real.rpow_nonneg zero_le_two _
  have hr₀_lt_one : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  let G : ℝ := (1 - r₀)⁻¹
  have hG_pos : 0 < G := inv_pos.mpr (sub_pos.mpr hr₀_lt_one)
  refine ⟨2 * C_gram * C_lat * G, by positivity, ?_⟩
  intro f hf_zero hf_decay hf_holder S Q _hQ
  let K_S : Finset ℤ := S.image Prod.fst
  let M_S : Finset (Fin d → ℤ) := S.image Prod.snd
  have hsub_prod : S ⊆ K_S ×ˢ M_S := fun Q' hQ' ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hQ', Finset.mem_image_of_mem _ hQ'⟩
  have hsum_le_prod :
      (∑ Q' ∈ S,
        ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)‖ *
          (dyadicMeasure Q' / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) ≤
      ∑ k' ∈ K_S, ∑ m' ∈ M_S,
        ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
          (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ) := by
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun Q' _ _ ↦
      mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (div_nonneg (dyadicMeasure_pos Q').le (dyadicMeasure_pos Q).le) _)
  have hmeas_ratio : ∀ Q' : DyadicCubeIdx d,
      (dyadicMeasure Q' / dyadicMeasure Q) ^ (2⁻¹ : ℝ) =
        (2 : ℝ) ^ (((Q'.1 : ℝ) - Q.1) * ((d : ℝ) / 2)) := by
    intro Q'
    rw [dyadicMeasure_def, dyadicMeasure_def, dyadicSidelength_def, dyadicSidelength_def]
    rw [← div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ Q'.1 / (2 : ℝ) ^ Q.1) d,
      ← Real.rpow_mul (div_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))]
    have h2Q : ((2 : ℝ) ^ Q.1) = (2 : ℝ) ^ (Q.1 : ℝ) := (Real.rpow_intCast 2 Q.1).symm
    have h2Q' : ((2 : ℝ) ^ Q'.1) = (2 : ℝ) ^ (Q'.1 : ℝ) := (Real.rpow_intCast 2 Q'.1).symm
    rw [h2Q, h2Q', ← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le, div_eq_mul_inv]
  have hlow_sum :
      (∑ k' ∈ K_S with k' ≤ Q.1, ∑ m' ∈ M_S,
        ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
          (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) ≤
      C_gram * C_lat * G := by
    have hrow : ∀ k' ∈ K_S.filter (· ≤ Q.1),
        (∑ m' ∈ M_S,
          ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) ≤
          C_gram * C_lat * r₀ ^ (Q.1 - k').toNat := by
      intro k' hk'
      have hle : k' ≤ Q.1 := (Finset.mem_filter.mp hk').2
      obtain ⟨hlat_sum, hlat_bound⟩ :=
        tsum_dyadic_center_decay_le (half_pos hε) Q.1 k' (dyadicCenter Q)
      have hmax_eq : max 1 (((2 : ℝ) ^ (Q.1 - k')) ^ d) = ((2 : ℝ) ^ (Q.1 - k')) ^ d :=
        max_eq_right (one_le_pow₀ (one_le_zpow₀ one_le_two (sub_nonneg.mpr hle)))
      rw [hmax_eq] at hlat_bound
      have hpt : ∀ m' ∈ M_S,
          ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ) ≤
            (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α))) *
              (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ Q.1) ^
                (-(d : ℝ) - ε / 2) := by
        intro m' _
        have hg := vaguelet_gram_bound_of_le hε hα hαε hC₁ hC₂ hf_zero hf_decay hf_holder
          (Q := Q) (Q' := (k', m')) hle
        dsimp only at hg
        rw [hmeas_ratio (k', m')]
        have hnorm_symm : ‖dyadicCenter Q - dyadicCenter (k', m')‖ =
            ‖dyadicCenter (k', m') - dyadicCenter Q‖ := norm_sub_rev _ _
        rw [hnorm_symm] at hg
        calc ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
              (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2))
            ≤ (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2 + θ * α)) *
                (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / dyadicSidelength Q) ^
                  (-(d : ℝ) - ε / 2)) *
                (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg zero_le_two _)
          _ = C_gram * ((2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2 + θ * α)) *
                (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2))) *
                (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ Q.1) ^
                  (-(d : ℝ) - ε / 2) := by
              rw [dyadicSidelength_def]; ring
          _ = (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α))) *
                (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ Q.1) ^
                  (-(d : ℝ) - ε / 2) := by
              rw [← Real.rpow_add two_pos]
              congr 3; ring
      have hsum_M :
          (∑ m' ∈ M_S,
            ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
              (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) ≤
          (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α))) *
            (C_lat * ((2 : ℝ) ^ (Q.1 - k')) ^ d) := by
        calc ∑ m' ∈ M_S,
              ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
                (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)
            ≤ ∑ m' ∈ M_S,
                (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α))) *
                  (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ Q.1) ^
                    (-(d : ℝ) - ε / 2) := Finset.sum_le_sum hpt
          _ = (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α))) *
                ∑ m' ∈ M_S,
                  (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ Q.1) ^
                    (-(d : ℝ) - ε / 2) := by rw [← Finset.mul_sum]
          _ ≤ (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α))) *
                (C_lat * ((2 : ℝ) ^ (Q.1 - k')) ^ d) :=
              mul_le_mul_of_nonneg_left
                ((hlat_sum.sum_le_tsum M_S fun _ _ ↦ Real.rpow_nonneg (by positivity) _).trans
                  hlat_bound) (by positivity)
      have hexp_cancel :
          (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α)) * ((2 : ℝ) ^ (Q.1 - k')) ^ d =
            r₀ ^ (Q.1 - k').toNat := by
        have hnat : ((Q.1 - k').toNat : ℤ) = Q.1 - k' := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
        have hnatR : ((Q.1 - k').toNat : ℝ) = (Q.1 : ℝ) - k' := by exact_mod_cast hnat
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (Q.1 - k')) d, ← Real.rpow_intCast 2 (Q.1 - k'),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        dsimp [r₀]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(θ * α))) (Q.1 - k').toNat,
          ← Real.rpow_mul two_pos.le, hnatR]
        congr 1; push_cast; ring
      calc ∑ m' ∈ M_S,
            ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
              (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)
          ≤ (C_gram * (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α))) *
              (C_lat * ((2 : ℝ) ^ (Q.1 - k')) ^ d) := hsum_M
        _ = C_gram * C_lat *
              ((2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) + θ * α)) * ((2 : ℝ) ^ (Q.1 - k')) ^ d) := by
            ring
        _ = C_gram * C_lat * r₀ ^ (Q.1 - k').toNat := by rw [hexp_cancel]
    have hinj : Set.InjOn (fun k' : ℤ ↦ (Q.1 - k').toNat) ↑(K_S.filter (· ≤ Q.1)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 : k₁ ≤ Q.1 := (Finset.mem_filter.mp hk₁).2
      have h2 : k₂ ≤ Q.1 := (Finset.mem_filter.mp hk₂).2
      have hz1 : ((Q.1 - k₁).toNat : ℤ) = Q.1 - k₁ := Int.toNat_of_nonneg (sub_nonneg.mpr h1)
      have hz2 : ((Q.1 - k₂).toNat : ℤ) = Q.1 - k₂ := Int.toNat_of_nonneg (sub_nonneg.mpr h2)
      have hz : Q.1 - k₁ = Q.1 - k₂ := by rw [← hz1, ← hz2, heq]
      linarith
    calc ∑ k' ∈ K_S with k' ≤ Q.1, ∑ m' ∈ M_S,
          ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)
        ≤ ∑ k' ∈ K_S.filter (· ≤ Q.1), C_gram * C_lat * r₀ ^ (Q.1 - k').toNat :=
          Finset.sum_le_sum hrow
      _ = C_gram * C_lat * ∑ k' ∈ K_S.filter (· ≤ Q.1), r₀ ^ (Q.1 - k').toNat := by
          rw [← Finset.mul_sum]
      _ = C_gram * C_lat *
            ∑ n ∈ (K_S.filter (· ≤ Q.1)).image (fun k' : ℤ ↦ (Q.1 - k').toNat), r₀ ^ n := by
          rw [Finset.sum_image hinj]
      _ ≤ C_gram * C_lat * ∑' n : ℕ, r₀ ^ n := by
          gcongr
          exact (summable_geometric_of_lt_one hr₀_nonneg hr₀_lt_one).sum_le_tsum _
            fun _ _ ↦ pow_nonneg hr₀_nonneg _
      _ = C_gram * C_lat * G := by
          rw [tsum_geometric_of_lt_one hr₀_nonneg hr₀_lt_one]
  have hhigh_sum :
      (∑ k' ∈ K_S with ¬ k' ≤ Q.1, ∑ m' ∈ M_S,
        ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
          (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) ≤
      C_gram * C_lat * G := by
    have hrow : ∀ k' ∈ K_S.filter (fun k' ↦ ¬ k' ≤ Q.1),
        (∑ m' ∈ M_S,
          ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) ≤
          C_gram * C_lat * r₀ ^ (k' - Q.1).toNat := by
      intro k' hk'
      have hgt : Q.1 < k' := lt_of_not_ge (Finset.mem_filter.mp hk').2
      obtain ⟨hlat_sum, hlat_bound⟩ :=
        tsum_dyadic_center_decay_le (half_pos hε) k' k' (dyadicCenter Q)
      have hmax_eq : max 1 (((2 : ℝ) ^ (k' - k')) ^ d) = 1 := by
        simp
      rw [hmax_eq, mul_one] at hlat_bound
      have hpt : ∀ m' ∈ M_S,
          ‖∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ) ≤
            (C_gram * r₀ ^ (k' - Q.1).toNat) *
              (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ k') ^
                (-(d : ℝ) - ε / 2) := by
        intro m' _
        rw [norm_integral_vaguelet_mul_star_symm f Q (k', m')]
        have hg := vaguelet_gram_bound_of_le hε hα hαε hC₁ hC₂ hf_zero hf_decay hf_holder
          (Q := (k', m')) (Q' := Q) hgt.le
        dsimp only at hg
        rw [hmeas_ratio (k', m')]
        have hexp_cancel :
            (2 : ℝ) ^ (((Q.1 : ℝ) - k') * ((d : ℝ) / 2 + θ * α)) *
              (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2)) =
              r₀ ^ (k' - Q.1).toNat := by
          have hnat : ((k' - Q.1).toNat : ℤ) = k' - Q.1 :=
            Int.toNat_of_nonneg (sub_nonneg.mpr hgt.le)
          have hnatR : ((k' - Q.1).toNat : ℝ) = (k' : ℝ) - Q.1 := by exact_mod_cast hnat
          rw [← Real.rpow_add two_pos]
          dsimp [r₀]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(θ * α))) (k' - Q.1).toNat,
            ← Real.rpow_mul two_pos.le, hnatR]
          congr 1; ring
        calc ‖∫ x, vaguelet f (k', m') x * star (vaguelet f Q x)‖ *
              (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2))
            ≤ (C_gram * (2 : ℝ) ^ (((Q.1 : ℝ) - k') * ((d : ℝ) / 2 + θ * α)) *
                (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / dyadicSidelength (k', m')) ^
                  (-(d : ℝ) - ε / 2)) *
                (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg zero_le_two _)
          _ = C_gram * ((2 : ℝ) ^ (((Q.1 : ℝ) - k') * ((d : ℝ) / 2 + θ * α)) *
                (2 : ℝ) ^ (((k' : ℝ) - Q.1) * ((d : ℝ) / 2))) *
                (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ k') ^
                  (-(d : ℝ) - ε / 2) := by
              rw [dyadicSidelength_def]; ring
          _ = (C_gram * r₀ ^ (k' - Q.1).toNat) *
                (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ k') ^
                  (-(d : ℝ) - ε / 2) := by
              rw [hexp_cancel]
      have hsum_M :
          (∑ m' ∈ M_S,
            ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
              (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) ≤
          (C_gram * r₀ ^ (k' - Q.1).toNat) * C_lat := by
        calc ∑ m' ∈ M_S,
              ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
                (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)
            ≤ ∑ m' ∈ M_S,
                (C_gram * r₀ ^ (k' - Q.1).toNat) *
                  (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ k') ^
                    (-(d : ℝ) - ε / 2) := Finset.sum_le_sum hpt
          _ = (C_gram * r₀ ^ (k' - Q.1).toNat) *
                ∑ m' ∈ M_S,
                  (1 + ‖dyadicCenter (k', m') - dyadicCenter Q‖ / (2 : ℝ) ^ k') ^
                    (-(d : ℝ) - ε / 2) := by rw [← Finset.mul_sum]
          _ ≤ (C_gram * r₀ ^ (k' - Q.1).toNat) * C_lat :=
              mul_le_mul_of_nonneg_left
                ((hlat_sum.sum_le_tsum M_S fun _ _ ↦ Real.rpow_nonneg (by positivity) _).trans
                  hlat_bound) (by positivity)
      calc ∑ m' ∈ M_S,
            ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
              (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)
          ≤ (C_gram * r₀ ^ (k' - Q.1).toNat) * C_lat := hsum_M
        _ = C_gram * C_lat * r₀ ^ (k' - Q.1).toNat := by ring
    have hinj : Set.InjOn (fun k' : ℤ ↦ (k' - Q.1).toNat)
        ↑(K_S.filter (fun k' ↦ ¬ k' ≤ Q.1)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 : Q.1 ≤ k₁ := (lt_of_not_ge (Finset.mem_filter.mp hk₁).2).le
      have h2 : Q.1 ≤ k₂ := (lt_of_not_ge (Finset.mem_filter.mp hk₂).2).le
      have hz1 : ((k₁ - Q.1).toNat : ℤ) = k₁ - Q.1 := Int.toNat_of_nonneg (sub_nonneg.mpr h1)
      have hz2 : ((k₂ - Q.1).toNat : ℤ) = k₂ - Q.1 := Int.toNat_of_nonneg (sub_nonneg.mpr h2)
      have hz : k₁ - Q.1 = k₂ - Q.1 := by rw [← hz1, ← hz2, heq]
      linarith
    calc ∑ k' ∈ K_S with ¬ k' ≤ Q.1, ∑ m' ∈ M_S,
          ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)
        ≤ ∑ k' ∈ K_S.filter (fun k' ↦ ¬ k' ≤ Q.1), C_gram * C_lat * r₀ ^ (k' - Q.1).toNat :=
          Finset.sum_le_sum hrow
      _ = C_gram * C_lat * ∑ k' ∈ K_S.filter (fun k' ↦ ¬ k' ≤ Q.1), r₀ ^ (k' - Q.1).toNat := by
          rw [← Finset.mul_sum]
      _ = C_gram * C_lat *
            ∑ n ∈ (K_S.filter (fun k' ↦ ¬ k' ≤ Q.1)).image (fun k' : ℤ ↦ (k' - Q.1).toNat),
              r₀ ^ n := by
          rw [Finset.sum_image hinj]
      _ ≤ C_gram * C_lat * ∑' n : ℕ, r₀ ^ n := by
          gcongr
          exact (summable_geometric_of_lt_one hr₀_nonneg hr₀_lt_one).sum_le_tsum _
            fun _ _ ↦ pow_nonneg hr₀_nonneg _
      _ = C_gram * C_lat * G := by
          rw [tsum_geometric_of_lt_one hr₀_nonneg hr₀_lt_one]
  calc ∑ Q' ∈ S,
        ‖∫ x, vaguelet f Q x * star (vaguelet f Q' x)‖ *
          (dyadicMeasure Q' / dyadicMeasure Q) ^ (2⁻¹ : ℝ)
      ≤ ∑ k' ∈ K_S, ∑ m' ∈ M_S,
          ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ) := hsum_le_prod
    _ = (∑ k' ∈ K_S with k' ≤ Q.1, ∑ m' ∈ M_S,
          ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) +
        (∑ k' ∈ K_S with ¬ k' ≤ Q.1, ∑ m' ∈ M_S,
          ‖∫ x, vaguelet f Q x * star (vaguelet f (k', m') x)‖ *
            (dyadicMeasure (k', m') / dyadicMeasure Q) ^ (2⁻¹ : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not K_S (· ≤ Q.1) _).symm
    _ ≤ C_gram * C_lat * G + C_gram * C_lat * G := add_le_add hlow_sum hhigh_sum
    _ = 2 * C_gram * C_lat * G := by ring

end Papers.arxiv_2307_09525
