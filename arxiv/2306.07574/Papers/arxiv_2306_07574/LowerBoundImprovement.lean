module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Valjakas Djaljapayan, Yen-chi
   Roger Lin, Wei-Hsuan Yu, "Stability for hyperplane covers", arXiv:2306.07574,
   https://arxiv.org/abs/2306.07574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07574.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
import Papers.arxiv_2306_07574.GoodBadRedundant
import Papers.arxiv_2306_07574.WeightStability
import Papers.arxiv_2306_07574.SixDimCovers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improving the Clifton–Huang Lower Bound

This file formalizes the weight-`1` forcing remark for six-dimensional covers and the
lower-bound improvement results of *Stability for hyperplane covers*
(Das, Djaljapayan, Lin, Yu, `arXiv:2306.07574`), using only standard Lean axioms:

* Weight-`1` forcing for tight covers of `Q⁶` when `k ≡ 2, 11, 13 (mod 20)`
  (`six_dim_tight_cover_all_weight_one`).
* The exact slack identity relating `|ℋ| - k * H_n` to vertex over-coverage and hyperplane
  weight defects (`cover_card_sub_harmonic_mul`).
* Lower bounds on the minimum vertex weight and the weight-stability defect in terms of
  `(n * C(n - 1, ⌊n / 2⌋))⁻¹` (`inv_mul_choose_half_le_pointWeight`,
  `inv_mul_choose_half_le_inv`).
* Theorem 4.1, Part 1: whenever `0 < ⌈k * H_n⌉ - k * H_n < (n * C(n - 1, ⌊n / 2⌋))⁻¹`,
  the Clifton–Huang LP lower bound is strictly beaten
  (`ceil_harmonic_mul_add_one_le_almostCoverMin`).
* Prime divisibility and prime-number-theorem growth of the reduced denominator `d_n` of `H_n`
  (`prime_dvd_harmonic_den_of_quarter_lt`, `eventually_mul_choose_lt_harmonic_den`).
* The residue-class remark (`strict_lower_bound_of_modEq_neg_r`) and Theorem 4.1, Part 2:
  for all sufficiently large `n`, infinitely many `k ≥ 2` satisfy
  `f(n, k) ≥ ⌈k * H_n⌉ + 1` (`eventually_infinite_strict_lower_bound`).
-/

namespace Papers.arxiv_2306_07574

public section

open scoped BigOperators

/-! ### Weight-1 Forcing for Six-Dimensional Tight Covers -/

private lemma sum_hyperplaneWeight_le_card {n : ℕ} (ℋ : Multiset (Fin n → ℝ)) :
    (ℋ.map hyperplaneWeight).sum ≤ (ℋ.card : ℝ) := by
  induction ℋ using Multiset.induction_on with
  | empty => simp
  | cons c ℋ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith [cliftonHuang_weight_le_one c]

private lemma harmonic_mul_le_sum_hyperplaneWeight {n k : ℕ} {ℋ : Multiset (Fin n → ℝ)}
    (hℋ : IsAlmostCover n k ℋ) :
    (k : ℝ) * (harmonic n : ℝ) ≤ (ℋ.map hyperplaneWeight).sum := by
  classical
  rw [sum_hyperplaneWeight_eq_sum_cover_card, ← sum_pointWeight_eq_harmonic, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hcov : (k : ℝ) ≤ ((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) := by
    exact_mod_cast (isAlmostCover_iff.mp hℋ).2 S hS_ne
  exact mul_le_mul_of_nonneg_right hcov (pointWeight_nonneg n S)

/-- For `k ≡ 2, 11, 13 (mod 20)`, any almost `k`-cover of `Q⁶` achieving the Clifton–Huang lower
bound `⌈49 * k / 20⌉` must consist exclusively of weight-`1` hyperplanes. -/
theorem six_dim_tight_cover_all_weight_one {k : ℕ} {ℋ : Multiset (Fin 6 → ℝ)}
    (hℋ : IsAlmostCover 6 k ℋ)
    (hcard : ℋ.card = ⌈(49 * (k : ℝ)) / 20⌉₊)
    (hres : k % 20 = 2 ∨ k % 20 = 11 ∨ k % 20 = 13) :
    ∀ c ∈ ℋ, hyperplaneWeight c = 1 := by
  classical
  intro c hc_mem
  by_contra hne
  have hnot_w1 : ¬ IsWeightOneCoeff c :=
    (hyperplaneWeight_eq_one_iff (by omega) c).not.mp hne
  have hw_le : hyperplaneWeight c ≤ 1 - 1 / (6 : ℝ) :=
    (weight_stability_main (by omega) c).2 hnot_w1
  have hcons : c ::ₘ ℋ.erase c = ℋ := Multiset.cons_erase hc_mem
  have hsum_le : (ℋ.map hyperplaneWeight).sum ≤ (ℋ.card : ℝ) - 1 / 6 := by
    have hsplit : (ℋ.map hyperplaneWeight).sum =
        hyperplaneWeight c + ((ℋ.erase c).map hyperplaneWeight).sum := by
      conv_lhs => rw [← hcons]
      rw [Multiset.map_cons, Multiset.sum_cons]
    have herase_le : ((ℋ.erase c).map hyperplaneWeight).sum ≤ ((ℋ.erase c).card : ℝ) :=
      sum_hyperplaneWeight_le_card (ℋ.erase c)
    have hcard_erase : ((ℋ.erase c).card : ℝ) = (ℋ.card : ℝ) - 1 := by
      have heq : (ℋ.erase c).card + 1 = ℋ.card := by
        simpa [Multiset.card_cons] using congrArg Multiset.card hcons
      have hcast : (((ℋ.erase c).card + 1 : ℕ) : ℝ) = (ℋ.card : ℝ) := by exact_mod_cast heq
      push_cast at hcast
      linarith
    linarith
  have hlow : (49 * (k : ℝ)) / 20 ≤ (ℋ.map hyperplaneWeight).sum := by
    have h := harmonic_mul_le_sum_hyperplaneWeight hℋ
    rw [harmonic_six] at h
    linarith
  have hceil_eq : ⌈(49 * (k : ℝ)) / 20⌉₊ = (49 * k + 19) / 20 := ceil_49_mul_div_20 k
  have hnat_gap : 20 * ((49 * k + 19) / 20) ≤ 49 * k + 3 := by
    rcases hres with h2 | h11 | h13 <;> omega
  have hreal_gap : 20 * (ℋ.card : ℝ) ≤ 49 * (k : ℝ) + 3 := by
    rw [hcard, hceil_eq]
    have hcast : ((20 * ((49 * k + 19) / 20) : ℕ) : ℝ) ≤ ((49 * k + 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_gap
    push_cast at hcast
    exact hcast
  linarith

/-! ### Exact Slack Identity and Minimum Weight Bounds -/

private lemma sum_one_sub_hyperplaneWeight {n : ℕ} (ℋ : Multiset (Fin n → ℝ)) :
    (ℋ.map (fun c ↦ 1 - hyperplaneWeight c)).sum =
      (ℋ.card : ℝ) - (ℋ.map hyperplaneWeight).sum := by
  induction ℋ using Multiset.induction_on with
  | empty => simp
  | cons c ℋ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Exact slack identity relating `|ℋ| - k * H_n` to vertex over-coverage and hyperplane
weight defects. -/
theorem cover_card_sub_harmonic_mul {n k : ℕ} (ℋ : Multiset (Fin n → ℝ)) :
    (ℋ.card : ℝ) - (k : ℝ) * (harmonic n : ℝ) =
      (by
        classical
        exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
          (((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) - (k : ℝ)) * pointWeight n S) +
      (ℋ.map (fun c ↦ 1 - hyperplaneWeight c)).sum := by
  classical
  have hsum :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
          (((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) - (k : ℝ)) * pointWeight n S =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
          ((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) * pointWeight n S) -
        (k : ℝ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
          pointWeight n S := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum, ← sum_hyperplaneWeight_eq_sum_cover_card, sum_pointWeight_eq_harmonic,
    sum_one_sub_hyperplaneWeight]
  ring

private lemma choose_pred_div_two_eq (n : ℕ) (hn : 1 ≤ n) :
    (n - 1).choose ((n - 1) / 2) = (n - 1).choose (n / 2) := by
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h1 : (n - 1) / 2 = q - 1 := by omega
    have h2 : n / 2 = q := by omega
    have hsub : n - 1 - (q - 1) = q := by omega
    rw [h1, h2, ← Nat.choose_symm (by omega : q - 1 ≤ n - 1), hsub]
  · have h1 : (n - 1) / 2 = q := by omega
    have h2 : n / 2 = q := by omega
    rw [h1, h2]

private lemma mul_choose_le_mul_choose_half {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    t * n.choose t ≤ n * (n - 1).choose (n / 2) := by
  have hn : 1 ≤ n := le_trans ht1 htn
  have hident : t * n.choose t = n * (n - 1).choose (t - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (t - 1)
    have hn' : n - 1 + 1 = n := by omega
    have ht' : t - 1 + 1 = t := by omega
    rw [hn', ht'] at h
    linarith
  rw [hident]
  refine Nat.mul_le_mul_left n ?_
  calc (n - 1).choose (t - 1)
      ≤ (n - 1).choose ((n - 1) / 2) := Nat.choose_le_middle (t - 1) (n - 1)
    _ = (n - 1).choose (n / 2) := choose_pred_div_two_eq n hn

/-- Every nonempty subset `S ⊆ Fin n` has Clifton–Huang point weight at least
`(n * C(n - 1, ⌊n / 2⌋))⁻¹`. -/
theorem inv_mul_choose_half_le_pointWeight {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    ((n * (n - 1).choose (n / 2) : ℕ) : ℝ)⁻¹ ≤ pointWeight n S := by
  rw [pointWeight_of_nonempty hS]
  have ht1 : 1 ≤ S.card := Finset.Nonempty.card_pos hS
  have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpos : (0 : ℝ) < ((S.card * n.choose S.card : ℕ) : ℝ) := by
    have hch : 0 < n.choose S.card := Nat.choose_pos htn
    positivity
  have hle : ((S.card * n.choose S.card : ℕ) : ℝ) ≤
      ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (mul_choose_le_mul_choose_half ht1 htn)
  exact inv_anti₀ hpos hle

/-- For `n ≥ 1`, `(n * C(n - 1, ⌊n / 2⌋))⁻¹ ≤ n⁻¹`. -/
theorem inv_mul_choose_half_le_inv {n : ℕ} (hn : 1 ≤ n) :
    ((n * (n - 1).choose (n / 2) : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
  have hch_pos : 1 ≤ (n - 1).choose (n / 2) := Nat.choose_pos (by omega)
  have hle : (n : ℝ) ≤ ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) := by
    have hnat : n ≤ n * (n - 1).choose (n / 2) := Nat.le_mul_of_pos_right n hch_pos
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  exact inv_anti₀ hpos hle

/-! ### Theorem 4.1, Part 1: Strict Improvement over the LP Lower Bound -/

private lemma multiset_sum_nonneg_of_forall {α : Type*} (s : Multiset α) (f : α → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : 0 ≤ f a := h a (Multiset.mem_cons_self a s)
    have hs : 0 ≤ (s.map f).sum := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    linarith

private lemma single_le_multiset_sum {α : Type*} (s : Multiset α) (f : α → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x) {a : α} (ha : a ∈ s) : f a ≤ (s.map f).sum := by
  classical
  have hcons : a ::ₘ s.erase a = s := Multiset.cons_erase ha
  rw [← hcons, Multiset.map_cons, Multiset.sum_cons]
  have hrest : 0 ≤ ((s.erase a).map f).sum :=
    multiset_sum_nonneg_of_forall (s.erase a) f
      (fun x hx ↦ h x (Multiset.mem_of_mem_erase hx))
  linarith

/-- **Theorem 4.1, Part 1** (generalized to all `k : ℕ`): If
`0 < ⌈k * H_n⌉ - k * H_n < (n * C(n - 1, ⌊n / 2⌋))⁻¹`, then `f(n, k) ≥ ⌈k * H_n⌉ + 1`. -/
theorem ceil_harmonic_mul_add_one_le_almostCoverMin {n k : ℕ}
    (hpos : 0 < (⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ : ℝ) - (k : ℝ) * (harmonic n : ℝ))
    (hlt : (⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ : ℝ) - (k : ℝ) * (harmonic n : ℝ) <
      ((n * (n - 1).choose (n / 2) : ℕ) : ℝ)⁻¹) :
    ⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ + 1 ≤ almostCoverMin n k := by
  classical
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp [harmonic_zero] at hpos
  have hbase : ⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ ≤ almostCoverMin n k := by
    simpa [mul_comm] using ceil_harmonic_mul_le_almostCoverMin n k
  by_contra hnot
  have heq_min : almostCoverMin n k = ⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ := by omega
  rcases exists_optimal_almostCover n k with ⟨ℋ, hcard, hcov⟩
  have hcard_eq : ℋ.card = ⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ := hcard.trans heq_min
  let δ : ℝ := ((n * (n - 1).choose (n / 2) : ℕ) : ℝ)⁻¹
  let nonemp : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty)
  let vterm : Finset (Fin n) → ℝ := fun S ↦
    (((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) - (k : ℝ)) * pointWeight n S
  have hid : (ℋ.card : ℝ) - (k : ℝ) * (harmonic n : ℝ) =
      (∑ S ∈ nonemp, vterm S) + (ℋ.map (fun c ↦ 1 - hyperplaneWeight c)).sum :=
    cover_card_sub_harmonic_mul ℋ
  have hv_nonneg : ∀ S ∈ nonemp, 0 ≤ vterm S := by
    intro S hS
    have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hge : (k : ℝ) ≤ ((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) := by
      exact_mod_cast (isAlmostCover_iff.mp hcov).2 S hS_ne
    exact mul_nonneg (by linarith) (pointWeight_nonneg n S)
  have hh_nonneg : ∀ c ∈ ℋ, 0 ≤ 1 - hyperplaneWeight c := fun c _ ↦ by
    linarith [cliftonHuang_weight_le_one c]
  have hsum1_nonneg : 0 ≤ ∑ S ∈ nonemp, vterm S := Finset.sum_nonneg hv_nonneg
  have hsum2_nonneg : 0 ≤ (ℋ.map (fun c ↦ 1 - hyperplaneWeight c)).sum :=
    multiset_sum_nonneg_of_forall ℋ (fun c ↦ 1 - hyperplaneWeight c) hh_nonneg
  by_cases hv : ∃ S ∈ nonemp, k < (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card
  · rcases hv with ⟨S, hS, hS_gt⟩
    have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hdiff : (1 : ℝ) ≤ ((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) - (k : ℝ) := by
      have hnat : k + 1 ≤ (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card := hS_gt
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    have hterm_ge : δ ≤ vterm S := by
      calc δ ≤ pointWeight n S := inv_mul_choose_half_le_pointWeight hS_ne
        _ = 1 * pointWeight n S := (one_mul _).symm
        _ ≤ vterm S := mul_le_mul_of_nonneg_right hdiff (pointWeight_nonneg n S)
    have hle_sum : vterm S ≤ ∑ T ∈ nonemp, vterm T :=
      Finset.single_le_sum hv_nonneg hS
    rw [hcard_eq] at hid
    linarith
  · push Not at hv
    by_cases hh : ∃ c ∈ ℋ, hyperplaneWeight c ≠ 1
    · rcases hh with ⟨c, hc_mem, hc_ne⟩
      have hnot_w1 : ¬ IsWeightOneCoeff c :=
        (hyperplaneWeight_eq_one_iff hn c).not.mp hc_ne
      have hw_le : hyperplaneWeight c ≤ 1 - 1 / (n : ℝ) :=
        (weight_stability_main hn c).2 hnot_w1
      have hdefect_ge : δ ≤ 1 - hyperplaneWeight c := by
        calc δ ≤ (n : ℝ)⁻¹ := inv_mul_choose_half_le_inv hn
          _ = 1 / (n : ℝ) := (one_div (n : ℝ)).symm
          _ ≤ 1 - hyperplaneWeight c := by linarith
      have hle_sum : 1 - hyperplaneWeight c ≤ (ℋ.map (fun c ↦ 1 - hyperplaneWeight c)).sum :=
        single_le_multiset_sum ℋ (fun c ↦ 1 - hyperplaneWeight c) hh_nonneg hc_mem
      rw [hcard_eq] at hid
      linarith
    · push Not at hh
      have hsum1_zero : ∑ S ∈ nonemp, vterm S = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
        have hge : k ≤ (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card :=
          (isAlmostCover_iff.mp hcov).2 S hS_ne
        have hle : (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card ≤ k := hv S hS
        have heq : (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card = k := le_antisymm hle hge
        simp [vterm, heq]
      have hsum2_zero : (ℋ.map (fun c ↦ 1 - hyperplaneWeight c)).sum = 0 := by
        have hmap : ℋ.map (fun c ↦ 1 - hyperplaneWeight c) = ℋ.map (fun _ ↦ (0 : ℝ)) := by
          refine Multiset.map_congr rfl fun c hc ↦ ?_
          rw [hh c hc, sub_self]
        rw [hmap]
        simp
      rw [hcard_eq, hsum1_zero, hsum2_zero, add_zero] at hid
      linarith

/-! ### Prime Divisibility and Asymptotic Growth of the Harmonic Denominator -/

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ j ∈ Finset.Icc 1 n, (j : ℚ)⁻¹ := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ m ih =>
    rw [harmonic_succ, Finset.sum_Icc_succ_top (by omega), ih]

private lemma harmonic_nonneg (n : ℕ) : (0 : ℚ) ≤ harmonic n := by
  rw [harmonic_eq_sum_Icc]
  exact Finset.sum_nonneg fun j _ ↦ by positivity

private lemma harmonic_num_nonneg (n : ℕ) : 0 ≤ (harmonic n).num :=
  Rat.num_nonneg.mpr (harmonic_nonneg n)

private lemma filter_dvd_Icc_eq_one {n p : ℕ} (hp : 0 < p) (h1 : p ≤ n) (h2 : n < 2 * p) :
    (Finset.Icc 1 n).filter (fun j ↦ p ∣ j) = {p} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hj1, hjn⟩, ⟨m, rfl⟩⟩
    have hm : m = 1 := by nlinarith
    simp [hm]
  · intro hj
    rw [hj]
    exact ⟨⟨hp, h1⟩, dvd_refl p⟩

private lemma filter_dvd_Icc_eq_two {n p : ℕ} (hp : 0 < p) (h1 : 2 * p ≤ n) (h2 : n < 3 * p) :
    (Finset.Icc 1 n).filter (fun j ↦ p ∣ j) = {p, 2 * p} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hj1, hjn⟩, ⟨m, rfl⟩⟩
    have hm : m = 1 ∨ m = 2 := by
      have hm1 : 1 ≤ m := by nlinarith
      have hm2 : m ≤ 2 := by nlinarith
      omega
    rcases hm with rfl | rfl
    · left; ring
    · right; ring
  · rintro (hj | hj)
    · rw [hj]; exact ⟨⟨hp, by omega⟩, dvd_refl p⟩
    · rw [hj]; exact ⟨⟨by omega, h1⟩, ⟨2, by ring⟩⟩

private lemma filter_dvd_Icc_eq_three {n p : ℕ} (hp : 0 < p) (h1 : 3 * p ≤ n) (h2 : n < 4 * p) :
    (Finset.Icc 1 n).filter (fun j ↦ p ∣ j) = {p, 2 * p, 3 * p} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hj1, hjn⟩, ⟨m, rfl⟩⟩
    have hm : m = 1 ∨ m = 2 ∨ m = 3 := by
      have hm1 : 1 ≤ m := by nlinarith
      have hm3 : m ≤ 3 := by nlinarith
      omega
    rcases hm with rfl | rfl | rfl
    · left; ring
    · right; left; ring
    · right; right; ring
  · rintro (hj | hj | hj)
    · rw [hj]; exact ⟨⟨hp, by omega⟩, dvd_refl p⟩
    · rw [hj]; exact ⟨⟨by omega, by omega⟩, ⟨2, by ring⟩⟩
    · rw [hj]; exact ⟨⟨by omega, h1⟩, ⟨3, by ring⟩⟩

private lemma prime_not_dvd_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ j ∈ s, ¬ p ∣ j) : ¬ p ∣ ∏ j ∈ s, j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with ha_dvd | hs_dvd
    · exact hs a (Finset.mem_insert_self a s) ha_dvd
    · exact ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) hs_dvd

private lemma prod_primes_dvd_of_forall_dvd (s : Finset ℕ) (m : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ m) : ∏ p ∈ s, p ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      refine prime_not_dvd_prod hp_prime s fun q hq hqp ↦ ?_
      have hq_prime : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hqp
      exact hp (heq ▸ hq)
    have hp_m : p ∣ m := hdvd p (Finset.mem_insert_self p s)
    have hs_m : ∏ q ∈ s, q ∣ m :=
      ih (fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hp_m hs_m

/-- Every prime `p > 11` with `n / 4 < p ≤ n` divides the reduced denominator `(harmonic n).den`
of the `n`-th harmonic number. -/
theorem prime_dvd_harmonic_den_of_quarter_lt {n p : ℕ} (hp : p.Prime) (hp11 : 11 < p)
    (hlo : n < 4 * p) (hhi : p ≤ n) : p ∣ (harmonic n).den := by
  have hp_pos : 0 < p := hp.pos
  have hp_qne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let A : Finset ℕ := (Finset.Icc 1 n).filter (fun j ↦ p ∣ j)
  let B : Finset ℕ := (Finset.Icc 1 n).filter (fun j ↦ ¬ p ∣ j)
  have hsplit : harmonic n = (∑ j ∈ A, (j : ℚ)⁻¹) + (∑ j ∈ B, (j : ℚ)⁻¹) := by
    rw [harmonic_eq_sum_Icc,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun j ↦ p ∣ j)]
  have hA : ∃ a : ℕ, (a = 6 ∨ a = 9 ∨ a = 11) ∧
      (6 * (p : ℚ)) * (∑ j ∈ A, (j : ℚ)⁻¹) = (a : ℚ) := by
    by_cases h2 : n < 2 * p
    · refine ⟨6, Or.inl rfl, ?_⟩
      have hAeq : A = {p} := filter_dvd_Icc_eq_one hp_pos hhi h2
      rw [hAeq, Finset.sum_singleton]
      field_simp
      norm_num
    · by_cases h3 : n < 3 * p
      · refine ⟨9, Or.inr (Or.inl rfl), ?_⟩
        have hAeq : A = {p, 2 * p} := filter_dvd_Icc_eq_two hp_pos (by omega) h3
        rw [hAeq, Finset.sum_pair (by omega : p ≠ 2 * p)]
        push_cast
        field_simp
        ring
      · refine ⟨11, Or.inr (Or.inr rfl), ?_⟩
        have hAeq : A = {p, 2 * p, 3 * p} := filter_dvd_Icc_eq_three hp_pos (by omega) hlo
        rw [hAeq, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 * p ≠ 3 * p)]
        push_cast
        field_simp
        ring
  rcases hA with ⟨a, ha_val, hA_eq⟩
  have hpa : ¬ p ∣ a := by
    have ha_pos : 0 < a := by rcases ha_val with rfl | rfl | rfl <;> omega
    have ha_lt : a < p := by rcases ha_val with rfl | rfl | rfl <;> omega
    exact Nat.not_dvd_of_pos_of_lt ha_pos ha_lt
  let M : ℕ := ∏ j ∈ B, j
  have hpM : ¬ p ∣ M := prime_not_dvd_prod hp B (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  let K : ℕ := ∑ j ∈ B, M / j
  have hB_eq : (M : ℚ) * (∑ j ∈ B, (j : ℚ)⁻¹) = (K : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    have hj_dvd : j ∣ M := Finset.dvd_prod_of_mem (fun x ↦ x) hj
    have hmul : ((M / j : ℕ) : ℚ) * (j : ℚ) = (M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hj_dvd
    rw [← hmul, mul_assoc, mul_inv_cancel₀ hj_ne, mul_one]
  set d : ℕ := (harmonic n).den
  set cn : ℕ := (harmonic n).num.toNat
  have hcn_cast : (cn : ℤ) = (harmonic n).num := Int.toNat_of_nonneg (harmonic_num_nonneg n)
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (harmonic n).den_ne_zero
  have hq_eq : (6 * (p : ℚ) * (M : ℚ)) * (cn : ℚ) =
      (d : ℚ) * ((M : ℚ) * (a : ℚ) + 6 * (p : ℚ) * (K : ℚ)) := by
    have hrat : (harmonic n : ℚ) * (d : ℚ) = (cn : ℚ) := by
      have hnum : ((harmonic n).num : ℚ) = (cn : ℚ) := by exact_mod_cast hcn_cast.symm
      rw [← Rat.num_div_den (harmonic n), hnum]
      exact div_mul_cancel₀ (cn : ℚ) hd_ne
    calc (6 * (p : ℚ) * (M : ℚ)) * (cn : ℚ)
        = (6 * (p : ℚ) * (M : ℚ)) * ((harmonic n : ℚ) * (d : ℚ)) := by rw [hrat]
      _ = (d : ℚ) * ((M : ℚ) * ((6 * (p : ℚ)) * (∑ j ∈ A, (j : ℚ)⁻¹)) +
            6 * (p : ℚ) * ((M : ℚ) * (∑ j ∈ B, (j : ℚ)⁻¹))) := by rw [hsplit]; ring
      _ = (d : ℚ) * ((M : ℚ) * (a : ℚ) + 6 * (p : ℚ) * (K : ℚ)) := by rw [hA_eq, hB_eq]
  have hnat_eq : 6 * p * M * cn = d * (M * a + 6 * p * K) := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    exact hq_eq
  have hp_dvd_rhs : p ∣ d * (M * a + 6 * p * K) := by
    rw [← hnat_eq]
    exact ⟨6 * M * cn, by ring⟩
  rcases hp.dvd_mul.mp hp_dvd_rhs with hp_d | hp_sum
  · exact hp_d
  · have hp_term : p ∣ 6 * p * K := ⟨6 * K, by ring⟩
    have hp_Ma : p ∣ M * a := (Nat.dvd_add_left hp_term).mp hp_sum
    rcases hp.dvd_mul.mp hp_Ma with hM | ha
    · exact (hpM hM).elim
    · exact (hpa ha).elim

private lemma theta_sub_le_log_harmonic_den {n : ℕ} (hn : 48 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n / 4 : ℕ) : ℝ) ≤
      Real.log ((harmonic n).den : ℝ) := by
  let P : Finset ℕ := (Finset.Ioc (n / 4) n).filter Nat.Prime
  have hP_dvd : ∏ p ∈ P, p ∣ (harmonic n).den := by
    refine prod_primes_dvd_of_forall_dvd P (harmonic n).den ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_ioc := Finset.mem_Ioc.mp hp_mem.1
      exact prime_dvd_harmonic_den_of_quarter_lt hp_mem.2 (by omega) (by omega) hp_ioc.2
  have hprod_pos : 0 < ∏ p ∈ P, p :=
    Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hprod_le : ∏ p ∈ P, p ≤ (harmonic n).den :=
    Nat.le_of_dvd (harmonic n).den_pos hP_dvd
  have hlog_prod : ∑ p ∈ P, Real.log (p : ℝ) = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have htheta_diff : Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n / 4 : ℕ) : ℝ) =
      ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Nat.floor_natCast]
    have hdisj : Disjoint ((Finset.Icc 0 (n / 4)).filter Nat.Prime) P := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hunion : (Finset.Icc 0 n).filter Nat.Prime =
        (Finset.Icc 0 (n / 4)).filter Nat.Prime ∪ P := by
      ext p
      simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hpn⟩, hp⟩
        by_cases hle : p ≤ n / 4
        · exact Or.inl ⟨⟨Nat.zero_le p, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpn⟩, hp⟩
      · rintro (⟨⟨_, hle⟩, hp⟩ | ⟨⟨_, hpn⟩, hp⟩)
        · exact ⟨⟨Nat.zero_le p, by omega⟩, hp⟩
        · exact ⟨⟨Nat.zero_le p, hpn⟩, hp⟩
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [htheta_diff, hlog_prod]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)

private lemma log_nat_lt_two_hundredths_mul {n : ℕ} (hn : 10001 ≤ n) :
    Real.log (n : ℝ) < (2 / 100 : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_eq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt hn_pos)]
    rw [Real.log_pow]
    norm_num
  have hlog_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  have hsq_lt : 100 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have : (10000 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 10000 < n)
    linarith
  have hmul : 2 * Real.sqrt (n : ℝ) < (2 / 100 : ℝ) * (n : ℝ) := by
    have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    nlinarith
  linarith

private lemma log_mul_choose_half_lt {n : ℕ} (hn : 10001 ≤ n) :
    Real.log ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) < (72 / 100 : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hch_pos : 0 < (n - 1).choose (n / 2) := Nat.choose_pos (by omega)
  have hprod_pos : (0 : ℝ) < ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) := by positivity
  have hch_le : (n - 1).choose (n / 2) ≤ 2 ^ n := by
    calc (n - 1).choose (n / 2)
        ≤ 2 ^ (n - 1) := Nat.choose_le_two_pow (n - 1) (n / 2)
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod_le : ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
    have hnat : n * (n - 1).choose (n / 2) ≤ n * 2 ^ n := Nat.mul_le_mul_left n hch_le
    exact_mod_cast hnat
  have hlog_le : Real.log ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) ≤
      Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
    calc Real.log ((n * (n - 1).choose (n / 2) : ℕ) : ℝ)
        ≤ Real.log ((n : ℝ) * (2 : ℝ) ^ n) := Real.log_le_log hprod_pos hprod_le
      _ = Real.log (n : ℝ) + Real.log ((2 : ℝ) ^ n) :=
          Real.log_mul hn_pos.ne' (by positivity)
      _ = Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hlog2 : Real.log 2 < (70 / 100 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hlogn : Real.log (n : ℝ) < (2 / 100 : ℝ) * (n : ℝ) :=
    log_nat_lt_two_hundredths_mul hn
  have hmul2 : (n : ℝ) * Real.log 2 < (70 / 100 : ℝ) * (n : ℝ) := by nlinarith
  linarith

/-- For all sufficiently large `n`, the reduced denominator of `H_n` strictly exceeds
`n * C(n - 1, ⌊n / 2⌋)`. Proved unconditionally under standard Lean axioms via the classical
prime number theorem bound on `Chebyshev.theta`. -/
theorem eventually_mul_choose_lt_harmonic_den :
    ∃ N : ℕ, ∀ n ≥ N, n * (n - 1).choose (n / 2) < (harmonic n).den := by
  rcases Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log with ⟨c, C, hc, hC, htheta⟩
  let B : ℝ := (|Real.log (125 * C / 3)| + 1) / c
  have hB_pos : 0 < B := by positivity
  let N₀ : ℕ := max 10001 (4 * (⌈Real.exp (B ^ 2)⌉₊ + 12))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_big : 10001 ≤ n := le_trans (le_max_left _ _) hn
  have hn48 : 48 ≤ n := by omega
  have hq_ge : ⌈Real.exp (B ^ 2)⌉₊ + 12 ≤ n / 4 := by
    have h4 : 4 * (⌈Real.exp (B ^ 2)⌉₊ + 12) ≤ n := le_trans (le_max_right _ _) hn
    omega
  set x₂ : ℝ := ((n / 4 : ℕ) : ℝ)
  have hx₂_ge_two : (2 : ℝ) ≤ x₂ := by
    have : (2 : ℕ) ≤ n / 4 := by omega
    dsimp only [x₂]
    exact_mod_cast this
  have hx₂_le_quarter : x₂ ≤ (n : ℝ) / 4 := by
    have h4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    have h4r : 4 * x₂ ≤ (n : ℝ) := by
      dsimp only [x₂]
      exact_mod_cast h4
    linarith
  have hx₂_le_n : x₂ ≤ (n : ℝ) := by linarith
  have hx₂_ge_exp : Real.exp (B ^ 2) ≤ x₂ := by
    calc Real.exp (B ^ 2)
        ≤ (⌈Real.exp (B ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((⌈Real.exp (B ^ 2)⌉₊ + 12 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ x₂ := by
          dsimp only [x₂]
          exact_mod_cast hq_ge
  have hlog_x₂_ge : B ^ 2 ≤ Real.log x₂ := by
    have h := Real.log_le_log (Real.exp_pos (B ^ 2)) hx₂_ge_exp
    rwa [Real.log_exp] at h
  have hsqrt_x₂_ge : B ≤ Real.sqrt (Real.log x₂) := by
    rw [← Real.sqrt_sq (le_of_lt hB_pos)]
    exact Real.sqrt_le_sqrt hlog_x₂_ge
  have hexp_x₂_le : Real.exp (-c * Real.sqrt (Real.log x₂)) ≤ 3 / (125 * C) := by
    have hneg : -c * Real.sqrt (Real.log x₂) ≤ -Real.log (125 * C / 3) := by
      have hcB : c * B = |Real.log (125 * C / 3)| + 1 := mul_div_cancel₀ _ hc.ne'
      have hle_abs : Real.log (125 * C / 3) ≤ |Real.log (125 * C / 3)| := le_abs_self _
      nlinarith
    have harg : -Real.log (125 * C / 3) = Real.log (3 / (125 * C)) := by
      rw [← Real.log_inv, inv_div]
    calc Real.exp (-c * Real.sqrt (Real.log x₂))
        ≤ Real.exp (Real.log (3 / (125 * C))) := by
          rw [← harg]
          exact Real.exp_le_exp.mpr hneg
      _ = 3 / (125 * C) := Real.exp_log (by positivity)
  have hexp_n_le : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤ 3 / (125 * C) := by
    have hlog_mono : Real.log x₂ ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) hx₂_le_n
    have hsqrt_mono : Real.sqrt (Real.log x₂) ≤ Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_le_sqrt hlog_mono
    have hexp_mono : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤
        Real.exp (-c * Real.sqrt (Real.log x₂)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans hexp_mono hexp_x₂_le
  have h1 := (abs_le.mp (htheta (n : ℝ) (by linarith))).1
  have h2 := (abs_le.mp (htheta x₂ hx₂_ge_two)).2
  have herr_n : C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤
      (3 / 125 : ℝ) * (n : ℝ) := by
    have hCn_nonneg : 0 ≤ C * (n : ℝ) := by positivity
    calc C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))
        ≤ C * (n : ℝ) * (3 / (125 * C)) := mul_le_mul_of_nonneg_left hexp_n_le hCn_nonneg
      _ = (3 / 125 : ℝ) * (n : ℝ) := by field_simp
  have herr_x₂ : C * x₂ * Real.exp (-c * Real.sqrt (Real.log x₂)) ≤
      (3 / 500 : ℝ) * (n : ℝ) := by
    have hCx_nonneg : 0 ≤ C * x₂ := by positivity
    calc C * x₂ * Real.exp (-c * Real.sqrt (Real.log x₂))
        ≤ C * x₂ * (3 / (125 * C)) := mul_le_mul_of_nonneg_left hexp_x₂_le hCx_nonneg
      _ = (3 / 125 : ℝ) * x₂ := by field_simp
      _ ≤ (3 / 125 : ℝ) * ((n : ℝ) / 4) := by linarith
      _ = (3 / 500 : ℝ) * (n : ℝ) := by ring
  have htheta_lower : (72 / 100 : ℝ) * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) - Chebyshev.theta x₂ := by
    linarith
  have hlog_lt : Real.log ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) <
      Real.log ((harmonic n).den : ℝ) := by
    calc Real.log ((n * (n - 1).choose (n / 2) : ℕ) : ℝ)
        < (72 / 100 : ℝ) * (n : ℝ) := log_mul_choose_half_lt hn_big
      _ ≤ Chebyshev.theta (n : ℝ) - Chebyshev.theta x₂ := htheta_lower
      _ ≤ Real.log ((harmonic n).den : ℝ) := theta_sub_le_log_harmonic_den hn48
  have hprod_pos : (0 : ℝ) < ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) := by
    have hch : 0 < (n - 1).choose (n / 2) := Nat.choose_pos (by omega)
    positivity
  have hden_pos : (0 : ℝ) < ((harmonic n).den : ℝ) := by
    exact_mod_cast (harmonic n).den_pos
  have hreal_lt : ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) < ((harmonic n).den : ℝ) :=
    (Real.log_lt_log_iff hprod_pos hden_pos).mp hlog_lt
  exact_mod_cast hreal_lt

/-! ### Residue-Class Criterion and Theorem 4.1, Part 2 -/

/-- **Remark (Section 4.2)**: If `1 ≤ r < d_n / (n * C(n - 1, ⌊n / 2⌋))` and
`k * c_n ≡ -r (mod d_n)` (where `H_n = c_n / d_n` in lowest terms), then
`f(n, k) ≥ ⌈k * H_n⌉ + 1`. -/
theorem strict_lower_bound_of_modEq_neg_r {n r k : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r)
    (hrlt : r * (n * (n - 1).choose (n / 2)) < (harmonic n).den)
    (hmod : ((k : ℤ) * (harmonic n).num + (r : ℤ)) % ((harmonic n).den : ℤ) = 0) :
    ⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ + 1 ≤ almostCoverMin n k := by
  set c : ℤ := (harmonic n).num
  set d : ℕ := (harmonic n).den
  have hd_pos : 0 < d := (harmonic n).den_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hch_pos : 1 ≤ n * (n - 1).choose (n / 2) := by
    have h1 : 1 ≤ (n - 1).choose (n / 2) := Nat.choose_pos (by omega)
    nlinarith
  have hr_lt_d : r < d := by nlinarith
  have hdvd : (d : ℤ) ∣ (k : ℤ) * c + (r : ℤ) := Int.dvd_of_emod_eq_zero hmod
  rcases hdvd with ⟨q, hq⟩
  have hc_nonneg : 0 ≤ c := harmonic_num_nonneg n
  have hq_pos : 0 < q := by
    have hpos_lhs : (0 : ℤ) < (k : ℤ) * c + (r : ℤ) := by nlinarith
    have hd_zpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
    nlinarith
  set qn : ℕ := q.toNat
  have hqn_eq : (qn : ℤ) = q := Int.toNat_of_nonneg (le_of_lt hq_pos)
  have hqn_pos : 0 < qn := by omega
  have hrat_real : (harmonic n : ℝ) = (c : ℝ) / (d : ℝ) := by
    simpa [c, d] using (Rat.cast_def (K := ℝ) (harmonic n))
  have hkc_real : (k : ℝ) * (c : ℝ) + (r : ℝ) = (d : ℝ) * (qn : ℝ) := by
    have hq' : (k : ℤ) * c + (r : ℤ) = (d : ℤ) * (qn : ℤ) := by rw [hqn_eq]; exact hq
    exact_mod_cast hq'
  have hkH_eq : (k : ℝ) * (harmonic n : ℝ) = (qn : ℝ) - (r : ℝ) / (d : ℝ) := by
    rw [hrat_real]
    field_simp [hd_rpos.ne']
    linarith
  have hfrac_pos : 0 < (r : ℝ) / (d : ℝ) := by positivity
  have hfrac_lt_one : (r : ℝ) / (d : ℝ) < 1 := by
    rw [div_lt_one hd_rpos]
    exact_mod_cast hr_lt_d
  have hceil_eq : ⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ = qn := by
    rw [Nat.ceil_eq_iff hqn_pos.ne', hkH_eq, Nat.cast_sub hqn_pos, Nat.cast_one]
    constructor <;> linarith
  have hgap : (⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ : ℝ) - (k : ℝ) * (harmonic n : ℝ) =
      (r : ℝ) / (d : ℝ) := by
    rw [hceil_eq, hkH_eq]
    ring
  have hlt : (⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ : ℝ) - (k : ℝ) * (harmonic n : ℝ) <
      ((n * (n - 1).choose (n / 2) : ℕ) : ℝ)⁻¹ := by
    rw [hgap]
    have hmc_pos : (0 : ℝ) < ((n * (n - 1).choose (n / 2) : ℕ) : ℝ) := by exact_mod_cast hch_pos
    rw [div_lt_iff₀ hd_rpos, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hmc_pos]
    exact_mod_cast hrlt
  exact ceil_harmonic_mul_add_one_le_almostCoverMin (by linarith) hlt

/-- **Theorem 4.1, Part 2**: For all sufficiently large `n`, there are infinitely many `k ≥ 2`
for which `f(n, k) ≥ ⌈k * H_n⌉ + 1`. -/
theorem eventually_infinite_strict_lower_bound :
    ∃ N : ℕ, ∀ n ≥ N,
      {k : ℕ | 2 ≤ k ∧ ⌈(k : ℝ) * (harmonic n : ℝ)⌉₊ + 1 ≤ almostCoverMin n k}.Infinite := by
  rcases eventually_mul_choose_lt_harmonic_den with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hden_gt : 1 * (n * (n - 1).choose (n / 2)) < (harmonic n).den := by
    simpa using hN₀ n (le_trans (le_max_left _ _) hn)
  set c : ℤ := (harmonic n).num
  set d : ℕ := (harmonic n).den
  have hd_pos : 0 < d := (harmonic n).den_pos
  have hd_zpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hgcd : (Int.gcd c (d : ℤ) : ℤ) = 1 := by
    have hred : c.natAbs.Coprime d := (harmonic n).reduced
    change ((c.natAbs.gcd (d : ℤ).natAbs : ℕ) : ℤ) = 1
    simpa [Nat.Coprime] using congrArg (fun m : ℕ ↦ (m : ℤ)) hred
  have hbez : (1 : ℤ) = c * Int.gcdA c (d : ℤ) + (d : ℤ) * Int.gcdB c (d : ℤ) := by
    rw [← hgcd]
    exact Int.gcd_eq_gcd_ab c (d : ℤ)
  let r₀ : ℤ := (-Int.gcdA c (d : ℤ)) % (d : ℤ)
  have hr₀_nonneg : 0 ≤ r₀ := Int.emod_nonneg _ hd_zpos.ne'
  let k₀ : ℕ := r₀.toNat
  have hk₀_cast : (k₀ : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nonneg
  have hk₀_mod : ((k₀ : ℤ) * c + 1) % (d : ℤ) = 0 := by
    have hmul_mod : (k₀ : ℤ) * c % (d : ℤ) = (-Int.gcdA c (d : ℤ)) * c % (d : ℤ) := by
      rw [hk₀_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hadd_mod : ((k₀ : ℤ) * c + 1) % (d : ℤ) =
        ((-Int.gcdA c (d : ℤ)) * c + 1) % (d : ℤ) := by
      rw [Int.add_emod, hmul_mod, ← Int.add_emod]
    rw [hadd_mod]
    have heq : (-Int.gcdA c (d : ℤ)) * c + 1 = (d : ℤ) * Int.gcdB c (d : ℤ) := by linarith
    rw [heq, Int.mul_emod_right]
  let seq : ℕ → ℕ := fun m ↦ k₀ + (m + 2) * d
  have hseq_inj : Function.Injective seq := by
    intro m₁ m₂ heq
    dsimp only [seq] at heq
    have h1 : (m₁ + 2) * d = (m₂ + 2) * d := by omega
    have h2 : m₁ + 2 = m₂ + 2 := Nat.eq_of_mul_eq_mul_right hd_pos h1
    omega
  refine Set.infinite_of_injective_forall_mem hseq_inj fun m ↦ ?_
  have hkm_ge : 2 ≤ seq m := by
    dsimp only [seq]
    nlinarith
  have hkm_mod : ((seq m : ℤ) * c + 1) % (d : ℤ) = 0 := by
    have hsplit : ((seq m : ℤ) * c + 1) =
        ((k₀ : ℤ) * c + 1) + ((m + 2 : ℤ) * c) * (d : ℤ) := by
      dsimp only [seq]
      push_cast
      ring
    rw [hsplit, Int.add_mul_emod_self_right, hk₀_mod]
  exact ⟨hkm_ge, strict_lower_bound_of_modEq_neg_r hn1 (le_refl 1) hden_gt hkm_mod⟩

end

end Papers.arxiv_2306_07574
