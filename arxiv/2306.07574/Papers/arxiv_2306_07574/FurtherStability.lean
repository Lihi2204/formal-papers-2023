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
public import Papers.arxiv_2306_07574.PermRotation
public import Papers.arxiv_2306_07574.GoodBadRedundant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Further Stability for High-Weight Hyperplanes (Section 3.2)

This file formalizes Section 3.2 (*Further stability*) of *Stability for hyperplane covers*
(Das, Djaljapayan, Lin, Yu, `arXiv:2306.07574`), using standard Lean axioms only:

* **Part (a) of Theorem 3.1 (`thm:furtherstab`)**: if `w(h) > 1 - r / n`, then at most `r - 1`
  coefficients satisfy `c_i > 1` (`card_gt_one_le_of_weight_gt`), together with the matching
  tightness construction `c_1 = … = c_{r-1} = 2`, `c_r = … = c_n = 1` (`tight_example_gt_one`).
* **Cyclic Dichotomy Claim (Section 3.2)**: for every circular permutation of `Fin n`, `b > 0`,
  and `s` fractional coefficients, there are either at least `b` starting points yielding bad
  permutations or at least `s / b` starting points yielding bad or switchable permutations
  (`cyclic_bad_or_switchable_dichotomy`).
* **Part (b) of Theorem 3.1 (`thm:furtherstab`)**: if `w(h) > 1 - r / n`, then at most
  `2 * r ^ 2 - 1` coefficients are non-integral (`card_nonInt_le_of_weight_gt`).
* **Theorem 3.1 (`thm:furtherstab`)** in both normal-vector (`further_stability`) and geometric
  affine-hyperplane (`further_stability_affine`) form.
-/

namespace Papers.arxiv_2306_07574

public section

open scoped BigOperators Nat

/-! ### Private Arithmetic and Counting Helpers -/

/-- A real number is fractional (non-integral) if it is not the cast of any integer. -/
private def IsFrac (x : ℝ) : Prop :=
  ¬ ∃ z : ℤ, x = z

private lemma isFrac_ne_zero {x : ℝ} (h : IsFrac x) : x ≠ 0 := by
  intro hx
  exact h ⟨0, by simp [hx]⟩

private lemma isFrac_ne_one {x : ℝ} (h : IsFrac x) : x ≠ 1 := by
  intro hx
  exact h ⟨1, by simp [hx]⟩

private lemma isFrac_neg {x : ℝ} (h : IsFrac x) : IsFrac (-x) := by
  rintro ⟨z, hz⟩
  exact h ⟨-z, by push_cast; linarith⟩

private lemma isFrac_add_int {x y : ℝ} (hx : IsFrac x) (hy : ∃ z : ℤ, y = z) :
    IsFrac (x + y) := by
  rcases hy with ⟨z, rfl⟩
  rintro ⟨w, hw⟩
  exact hx ⟨w - z, by push_cast; linarith⟩

private lemma exists_int_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : ∀ a ∈ s, ∃ z : ℤ, f a = z) : ∃ z : ℤ, ∑ a ∈ s, f a = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases h a (Finset.mem_insert_self a s) with ⟨z₁, hz₁⟩
    rcases ih (fun b hb ↦ h b (Finset.mem_insert_of_mem hb)) with ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by rw [hz₁, hz₂]; push_cast; rfl⟩

private lemma mul_factorial_pred_div_factorial {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((k * (n - 1) ! : ℕ) : ℝ) / (n ! : ℝ) = (k : ℝ) / (n : ℝ) := by
  have hfac : n ! = n * (n - 1) ! := by
    cases n with
    | zero => omega
    | succ m => rw [Nat.succ_sub_one, Nat.factorial_succ]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((n - 1) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  rw [hfac]
  push_cast
  field_simp

/-- Number of permutations in `S_n` whose first entry satisfies a predicate `P`. -/
private lemma card_perms_first_satisfies {n : ℕ} (hn : 0 < n) (P : Fin n → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ P (π ⟨0, hn⟩))).card =
      ((Finset.univ : Finset (Fin n)).filter P).card * (n - 1) ! := by
  rw [card_filter_perm_eq_sum_basePerms hn (fun π ↦ P (π ⟨0, hn⟩))]
  have hconst : ∀ π ∈ basePerms n hn,
      ((Finset.univ : Finset (Fin n)).filter
        (fun r : Fin n ↦ P (rotatePrefix π n r.1 ⟨0, hn⟩))).card =
      ((Finset.univ : Finset (Fin n)).filter P).card := by
    intro π _
    refine Finset.card_bij (fun r _ ↦ π r) ?_ ?_ ?_
    · intro r hr
      have hP : P (rotatePrefix π n r.1 ⟨0, hn⟩) := (Finset.mem_filter.mp hr).2
      rw [rotatePrefix_apply_lt π hn le_rfl r.1 hn] at hP
      have hfin : (⟨(0 + r.1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn) le_rfl⟩ : Fin n) = r :=
        Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt r.2])
      rw [hfin] at hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
    · intro r₁ _ r₂ _ h
      exact π.injective h
    · intro i hi
      have hPi : P i := (Finset.mem_filter.mp hi).2
      refine ⟨π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply i⟩
      rw [rotatePrefix_apply_lt π hn le_rfl (π.symm i).1 hn]
      have hfin : (⟨(0 + (π.symm i).1) % n,
          lt_of_lt_of_le (Nat.mod_lt _ hn) le_rfl⟩ : Fin n) = π.symm i :=
        Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt (π.symm i).2])
      rw [hfin, π.apply_symm_apply]
      exact hPi
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_basePerms n hn, smul_eq_mul, mul_comm]

/-- Any permutation whose initial coordinate has `c (π 0) > 1` is bad. -/
private lemma isBad_of_first_gt_one {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ}
    {π : Equiv.Perm (Fin n)} (hgt : 1 < c (π ⟨0, hn⟩)) :
    IsBad c π := by
  rw [isBad_iff]
  intro S hS
  have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hS.nonempty
  rcases eq_or_lt_of_le h1 with heq | hlt
  · have hsum := hS.prefixSum_card
    rw [← heq, prefixSum_one c π hn] at hsum
    linarith
  · have hlt1 := (yields_iff.mp hS).2.2 1 le_rfl hlt
    rw [prefixSum_one c π hn] at hlt1
    linarith

/-- Difference of two prefix sums expressed as a sum over `[u, v)`. -/
private lemma prefixSum_sub_eq_sum {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    {u v : ℕ} (huv : u ≤ v) :
    prefixSum c π v - prefixSum c π u =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ u ≤ j.1 ∧ j.1 < v),
        c (π j) := by
  rw [prefixSum_def, prefixSum_def]
  have hunion : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < v) =
      (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < u) ∪
      (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ u ≤ j.1 ∧ j.1 < v) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < u))
      ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ u ≤ j.1 ∧ j.1 < v)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have h1' : j.1 < u := (Finset.mem_filter.mp h1).2
    have h2' : u ≤ j.1 := (Finset.mem_filter.mp h2).2.1
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

/-! ### Part (a) of Theorem 3.1 and Tightness Example -/

/-- **Theorem 3.1(a) (`thm:furtherstab`)**: If a hyperplane `{x | c ⬝ᵥ x = 1}` in `ℝⁿ` has weight
`w(h) > 1 - r / n`, then at most `r - 1` coefficients satisfy `c_i > 1`. -/
theorem card_gt_one_le_of_weight_gt {n r : ℕ} {c : Fin n → ℝ}
    (h : 1 - (r : ℝ) / (n : ℝ) < hyperplaneWeight c) :
    (Finset.univ.filter (fun i : Fin n ↦ 1 < c i)).card ≤ r - 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let m := (Finset.univ.filter (fun i : Fin n ↦ 1 < c i)).card
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ 1 < c (π ⟨0, hn⟩)) ⊆
      badPerms c := by
    intro π hπ
    exact mem_badPerms_iff.mpr (isBad_of_first_gt_one hn (Finset.mem_filter.mp hπ).2)
  have hbad_ge : m * (n - 1) ! ≤ (badPerms c).card := by
    rw [← card_perms_first_satisfies hn (fun i : Fin n ↦ 1 < c i)]
    exact Finset.card_le_card hsub
  have hw_le : hyperplaneWeight c ≤ 1 - (m : ℝ) / (n : ℝ) := by
    rw [hyperplaneWeight_eq_one_sub]
    have hred_nn : 0 ≤ ((redundantPerms c).card : ℝ) / (n ! : ℝ) := by positivity
    have hbad_div : (m : ℝ) / (n : ℝ) ≤ ((badPerms c).card : ℝ) / (n ! : ℝ) := by
      rw [← mul_factorial_pred_div_factorial hn m]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbad_ge) (by positivity)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt_div : (m : ℝ) / (n : ℝ) < (r : ℝ) / (n : ℝ) := by linarith
  have hlt_nat : m < r := by
    have : (m : ℝ) < (r : ℝ) := (div_lt_div_iff_of_pos_right hn_pos).mp hlt_div
    exact_mod_cast this
  omega

/-- Tightness for Theorem 3.1(a) (Section 3.2): for `1 ≤ r ≤ n`, setting `c_i = 2` for `i < r - 1`
and `c_i = 1` for `i ≥ r - 1` produces a hyperplane of weight `1 - (r - 1) / n` with exactly
`r - 1` coefficients strictly greater than `1`. -/
theorem tight_example_gt_one {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    let c : Fin n → ℝ := fun i ↦ if i.1 < r - 1 then 2 else 1
    hyperplaneWeight c = 1 - ((r - 1 : ℕ) : ℝ) / (n : ℝ) ∧
      (Finset.univ.filter (fun i : Fin n ↦ 1 < c i)).card = r - 1 := by
  classical
  dsimp only
  let c : Fin n → ℝ := fun i ↦ if i.1 < r - 1 then 2 else 1
  have hn : 0 < n := by omega
  have hgt_iff : ∀ i : Fin n, 1 < c i ↔ i.1 < r - 1 := by
    intro i
    dsimp [c]
    split_ifs with h <;> simp [h]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ 1 < c i)).card = r - 1 := by
    rw [show (Finset.univ.filter (fun i : Fin n ↦ 1 < c i)) =
        Finset.univ.filter (fun i : Fin n ↦ i.1 < r - 1) by
      ext i; simp [hgt_iff]]
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r - 1)).card =
        (Finset.range (r - 1)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hgood_of_le : ∀ π : Equiv.Perm (Fin n), ¬ (π ⟨0, hn⟩).1 < r - 1 → IsGood c π := by
    intro π hnot
    have hc0 : c (π ⟨0, hn⟩) = 1 := by simp [c, hnot]
    let S : Finset (Fin n) := {π ⟨0, hn⟩}
    have hpref : prefixFinset π S.card = S := by
      ext x
      rw [Finset.card_singleton, mem_prefixFinset_iff, Finset.mem_singleton]
      constructor
      · intro hlt
        have h0 : π.symm x = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
        rw [← π.apply_symm_apply x, h0]
      · rintro rfl
        simp
    have hy : Yields c π S := by
      rw [yields_iff]
      refine ⟨hpref, by simp [S, hc0], ?_⟩
      intro ℓ hℓ1 hℓlt
      simp only [S, Finset.card_singleton] at hℓlt
      omega
    rw [isGood_def]
    refine ⟨S, hy, ?_⟩
    intro k hk _ _
    simp only [S, Finset.card_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  have hbad_eq : badPerms c =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ 1 < c (π ⟨0, hn⟩)) := by
    ext π
    simp only [mem_badPerms_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hb
      by_contra hnot
      have hnot' : ¬ (π ⟨0, hn⟩).1 < r - 1 := by rwa [hgt_iff] at hnot
      exact (hgood_of_le π hnot').not_isBad hb
    · exact isBad_of_first_gt_one hn
  have hred_empty : redundantPerms c = ∅ := by
    ext π
    simp only [mem_redundantPerms_iff, Finset.notMem_empty, iff_false]
    intro hr
    by_cases h0 : (π ⟨0, hn⟩).1 < r - 1
    · exact hr.not_isBad (isBad_of_first_gt_one hn ((hgt_iff _).mpr h0))
    · exact hr.not_isGood (hgood_of_le π h0)
  have hw : hyperplaneWeight c = 1 - ((r - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [hyperplaneWeight_eq_one_sub, hred_empty, Finset.card_empty, Nat.cast_zero, zero_div,
      sub_zero, hbad_eq, card_perms_first_satisfies hn (fun i : Fin n ↦ 1 < c i), hcard,
      mul_factorial_pred_div_factorial hn (r - 1)]
  exact ⟨hw, hcard⟩

/-! ### Switchability Criterion via a Positive Proper Prefix Sum -/

/-- If `π` yields `S` and some proper nonempty prefix `u < |S|` has strictly positive sum
`prefixSum c π u > 0`, then `π` is switchable: the earliest maximizer `r₀ ∈ Fin |S|` of
`r ↦ prefixSum c π r` satisfies `0 < r₀ < |S|` and `rotatePrefix π |S| r₀` also yields `S`. -/
private lemma isSwitchablePerm_of_yields_of_prefixSum_pos {n : ℕ} {c : Fin n → ℝ}
    {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (hy : Yields c π S)
    {u : ℕ} (huS : u < S.card) (hpos : 0 < prefixSum c π u) :
    IsSwitchablePerm c π := by
  have ht0 : 0 < S.card := Finset.Nonempty.card_pos hy.nonempty
  have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpref : prefixFinset π S.card = S := (yields_iff.mp hy).1
  have hsum : ∑ i ∈ S, c i = 1 := (yields_iff.mp hy).2.1
  have hpt : prefixSum c π S.card = 1 := hy.prefixSum_card
  have hne_fin : (Finset.univ : Finset (Fin S.card)).Nonempty :=
    ⟨⟨0, ht0⟩, Finset.mem_univ _⟩
  obtain ⟨rmax, _, hrmax⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin S.card ↦ prefixSum c π r.1) hne_fin
  let maxVal : ℝ := prefixSum c π rmax.1
  let maxSet : Finset (Fin S.card) :=
    Finset.univ.filter (fun r : Fin S.card ↦ prefixSum c π r.1 = maxVal)
  have hmaxSet_ne : maxSet.Nonempty := ⟨rmax, by simp [maxSet, maxVal]⟩
  let r₀ : Fin S.card := maxSet.min' hmaxSet_ne
  have hr₀_mem : r₀ ∈ maxSet := Finset.min'_mem maxSet hmaxSet_ne
  have hr₀_val : prefixSum c π r₀.1 = maxVal := (Finset.mem_filter.mp hr₀_mem).2
  have hr₀_ge : ∀ r : Fin S.card, prefixSum c π r.1 ≤ prefixSum c π r₀.1 := by
    intro r
    rw [hr₀_val]
    exact hrmax r (Finset.mem_univ r)
  have hr₀_gt : ∀ r : Fin S.card, r.1 < r₀.1 → prefixSum c π r.1 < prefixSum c π r₀.1 := by
    intro r hlt
    refine lt_of_le_of_ne (hr₀_ge r) ?_
    intro heq
    have hrmem : r ∈ maxSet := by simp [maxSet, heq, hr₀_val]
    exact not_le.mpr hlt (Finset.min'_le maxSet r hrmem)
  have hr₀_pos : 0 < r₀.1 := by
    have hmax_pos : 0 < prefixSum c π r₀.1 :=
      lt_of_lt_of_le hpos (hr₀_ge ⟨u, huS⟩)
    by_contra h0
    have hr0 : r₀.1 = 0 := by omega
    rw [hr0, prefixSum_zero] at hmax_pos
    linarith
  have hry : Yields c (rotatePrefix π S.card r₀.1) S := by
    rw [yields_iff]
    refine ⟨by rw [prefixFinset_rotatePrefix π ht0 htn, hpref], hsum, ?_⟩
    intro ℓ hℓ1 hℓlt
    by_cases hle : r₀.1 + ℓ ≤ S.card
    · rw [prefixSum_rotatePrefix_le c π ht0 htn hle]
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith [hr₀_ge ⟨r₀.1 + ℓ, hlt⟩]
      · rw [heq, hpt]
        have h0lt := hr₀_gt ⟨0, ht0⟩ hr₀_pos
        rw [prefixSum_zero] at h0lt
        linarith
    · have hgt : S.card < r₀.1 + ℓ := not_le.mp hle
      rw [prefixSum_rotatePrefix_gt c π ht0 htn r₀.2 (le_of_lt hℓlt) hgt, hpt]
      have hrem_lt : r₀.1 + ℓ - S.card < r₀.1 := by omega
      have hlt := hr₀_gt ⟨r₀.1 + ℓ - S.card, lt_trans hrem_lt r₀.2⟩ hrem_lt
      linarith
  rw [isSwitchablePerm_def]
  exact ⟨S, hy, r₀.1, hr₀_pos, r₀.2, hry⟩

/-! ### Cyclic Dichotomy Claim (Section 3.2) -/

/-- **Claim (Section 3.2)**: If `c` has `s` fractional coefficients, then for every circular
permutation of `Fin n` (represented by `π`) and every `b > 0`, either at least `b` rotations of `π`
are bad, or at least `s / b` rotations of `π` are bad or switchable. -/
theorem cyclic_bad_or_switchable_dichotomy {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    let s : ℕ :=
      (by classical exact (Finset.univ.filter (fun i : Fin n ↦ ¬ ∃ z : ℤ, c i = z)).card)
    b ≤ (by classical exact
      (Finset.univ.filter (fun r : Fin n ↦ IsBad c (rotatePrefix π n r.1))).card) ∨
    (s : ℝ) / (b : ℝ) ≤ (((by classical exact
      (Finset.univ.filter (fun r : Fin n ↦
        IsBad c (rotatePrefix π n r.1) ∨ IsSwitchablePerm c (rotatePrefix π n r.1))).card) : ℕ) :
      ℝ) := by
  classical
  dsimp only
  let s : ℕ := (Finset.univ.filter (fun i : Fin n ↦ IsFrac (c i))).card
  suffices hmain :
      b ≤ (Finset.univ.filter (fun r : Fin n ↦ IsBad c (rotatePrefix π n r.1))).card ∨
      (s : ℝ) / (b : ℝ) ≤ ((Finset.univ.filter (fun r : Fin n ↦
        IsBad c (rotatePrefix π n r.1) ∨ IsSwitchablePerm c (rotatePrefix π n r.1))).card : ℝ) by
    rcases hmain with h | h
    · left
      convert h
    · right
      have hs_eq : (by classical exact
          (Finset.univ.filter (fun i : Fin n ↦ ¬ ∃ z : ℤ, c i = z)).card) = s := by
        congr 1; ext i; simp [IsFrac]
      have hcard_eq : (by classical exact (Finset.univ.filter (fun r : Fin n ↦
          IsBad c (rotatePrefix π n r.1) ∨ IsSwitchablePerm c (rotatePrefix π n r.1))).card) =
          (Finset.univ.filter (fun r : Fin n ↦
            IsBad c (rotatePrefix π n r.1) ∨ IsSwitchablePerm c (rotatePrefix π n r.1))).card := by
        congr 1
      rw [hs_eq, hcard_eq]
      exact h
  rcases Nat.eq_zero_or_pos s with hs0 | hs
  · right
    rw [hs0, Nat.cast_zero, zero_div]
    positivity
  let P : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ IsFrac (c (π j)))
  have hPcard : P.card = s := by
    refine Finset.card_bij (fun j _ ↦ π j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact π.injective h
    · intro i hi
      refine ⟨π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply i⟩
      simpa using (Finset.mem_filter.mp hi).2
  let p : Fin s ↪o Fin n := P.orderEmbOfFin hPcard
  have hp_mem : ∀ k : Fin s, p k ∈ P := fun k ↦ Finset.orderEmbOfFin_mem P hPcard k
  have hp_frac : ∀ k : Fin s, IsFrac (c (π (p k))) := fun k ↦
    (Finset.mem_filter.mp (hp_mem k)).2
  have hp_surj : ∀ j ∈ P, ∃ k : Fin s, p k = j := by
    intro j hj
    have hrange : Set.range p = (P : Set (Fin n)) := Finset.range_orderEmbOfFin P hPcard
    have hj' : j ∈ Set.range p := by rw [hrange]; exact hj
    exact hj'
  let nextIdx : Fin s → Fin s := fun k ↦ ⟨(k.1 + 1) % s, Nat.mod_lt _ hs⟩
  let L : Fin s → ℕ := fun k ↦
    if (p k).1 < (p (nextIdx k)).1 then (p (nextIdx k)).1 - (p k).1
    else n - (p k).1 + (p (nextIdx k)).1
  let πk : Fin s → Equiv.Perm (Fin n) := fun k ↦ rotatePrefix π n (p k).1
  have hL_pos : ∀ k : Fin s, 0 < L k := by
    intro k
    dsimp [L]
    split_ifs with hlt
    · omega
    · have := (p k).2; omega
  have hL_le : ∀ k : Fin s, L k ≤ n := by
    intro k
    dsimp [L]
    split_ifs with hlt
    · have := (p (nextIdx k)).2; omega
    · have hle : (p (nextIdx k)).1 ≤ (p k).1 := not_lt.mp hlt
      have := (p k).2
      omega
  have hL_step_mod : ∀ k : Fin s, ((p k).1 + L k) % n = (p (nextIdx k)).1 := by
    intro k
    dsimp [L]
    split_ifs with hlt
    · have hsum : (p k).1 + ((p (nextIdx k)).1 - (p k).1) = (p (nextIdx k)).1 := by omega
      rw [hsum, Nat.mod_eq_of_lt (p (nextIdx k)).2]
    · have hsum : (p k).1 + (n - (p k).1 + (p (nextIdx k)).1) = (p (nextIdx k)).1 + n := by
        have := (p k).2; omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (p (nextIdx k)).2]
  have hrot_step : ∀ k : Fin s, rotatePrefix (πk k) n (L k) = πk (nextIdx k) := by
    intro k
    dsimp [πk]
    rw [rotatePrefix_rotatePrefix π hn le_rfl, ← rotatePrefix_mod π hn le_rfl, hL_step_mod k]
  have hsum_L : ∑ k : Fin s, L k = n := by
    let L' : ℕ → ℕ := fun i ↦ if hi : i < s then L ⟨i, hi⟩ else 0
    have htele : ∀ (m : ℕ) (hm : m < s),
        ∑ i ∈ Finset.range m, L' i = (p ⟨m, hm⟩).1 - (p ⟨0, hs⟩).1 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < s := by omega
        rw [Finset.sum_range_succ, ih hm']
        have hnxt : nextIdx ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
          ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt hm
        have hlt1 : (p ⟨m, hm'⟩).1 < (p ⟨m + 1, hm⟩).1 :=
          p.strictMono (by exact Nat.lt_succ_self m)
        have hle0 : (p ⟨0, hs⟩).1 ≤ (p ⟨m, hm'⟩).1 :=
          p.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m))
        have hLm : L' m = (p ⟨m + 1, hm⟩).1 - (p ⟨m, hm'⟩).1 := by
          simp [L', hm', L, hnxt]
        rw [hLm]
        omega
    have hsplit : ∑ k : Fin s, L k =
        (∑ i ∈ Finset.range (s - 1), L' i) + L ⟨s - 1, by omega⟩ := by
      have hs_eq : s = (s - 1) + 1 := by omega
      have h1 : ∑ k : Fin s, L k = ∑ i ∈ Finset.range s, L' i := by
        refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_range.mpr k.2
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
        · intro k _; simp [L', k.2]
      rw [h1]
      conv_lhs => rw [hs_eq]
      rw [Finset.sum_range_succ]
      have hlt_s : s - 1 < s := by omega
      simp [L', hlt_s]
    rw [hsplit, htele (s - 1) (by omega)]
    have hnxt_last : nextIdx ⟨s - 1, by omega⟩ = ⟨0, hs⟩ := by
      ext; dsimp [nextIdx]
      have : s - 1 + 1 = s := by omega
      rw [this, Nat.mod_self]
    have hle_last : (p ⟨0, hs⟩).1 ≤ (p ⟨s - 1, by omega⟩).1 :=
      p.monotone (Fin.mk_le_mk.mpr (Nat.zero_le (s - 1)))
    have hL_last : L ⟨s - 1, by omega⟩ = n - (p ⟨s - 1, by omega⟩).1 + (p ⟨0, hs⟩).1 := by
      dsimp [L]
      rw [hnxt_last]
      split_ifs with hlt
      · omega
      · rfl
    rw [hL_last]
    have hlt_n := (p ⟨s - 1, by omega⟩).2
    omega
  have hint_inner : ∀ (k : Fin s) (j : Fin n), 1 ≤ j.1 → j.1 < L k →
      ∃ z : ℤ, c (πk k j) = z := by
    intro k j hj1 hjL
    dsimp [πk]
    rw [rotatePrefix_apply_lt π hn le_rfl (p k).1 j.2]
    let q : Fin n := ⟨(j.1 + (p k).1) % n, Nat.mod_lt _ hn⟩
    change ∃ z : ℤ, c (π q) = z
    by_contra hfrac
    have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrac⟩
    rcases hp_surj q hqP with ⟨m, hm⟩
    have hq_val : (p m).1 = (j.1 + (p k).1) % n := congrArg Fin.val hm
    by_cases hlast : k.1 + 1 < s
    · have hnxt : nextIdx k = ⟨k.1 + 1, hlast⟩ := by
        ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt hlast
      have hlt_pk : (p k).1 < (p (nextIdx k)).1 := by
        rw [hnxt]; exact p.strictMono (by exact Nat.lt_succ_self k.1)
      have hLk : L k = (p (nextIdx k)).1 - (p k).1 := by
        dsimp [L]; split_ifs; rfl
      have hlt_n : j.1 + (p k).1 < n := by
        have := (p (nextIdx k)).2; omega
      rw [Nat.mod_eq_of_lt hlt_n] at hq_val
      have hgt_k : (p k).1 < (p m).1 := by omega
      have hlt_nxt : (p m).1 < (p ⟨k.1 + 1, hlast⟩).1 := by rw [← hnxt]; omega
      have hkm : k < m := p.lt_iff_lt.mp hgt_k
      have hmk1 : m < ⟨k.1 + 1, hlast⟩ := p.lt_iff_lt.mp hlt_nxt
      change k.1 < m.1 at hkm
      change m.1 < k.1 + 1 at hmk1
      omega
    · have hk_eq : k.1 = s - 1 := by omega
      have hnxt : nextIdx k = ⟨0, hs⟩ := by
        ext; dsimp [nextIdx]
        have : k.1 + 1 = s := by omega
        rw [this, Nat.mod_self]
      have hle_pk : (p (nextIdx k)).1 ≤ (p k).1 := by
        rw [hnxt]; exact p.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
      have hLk : L k = n - (p k).1 + (p ⟨0, hs⟩).1 := by
        dsimp [L]; rw [hnxt]; split_ifs with hlt
        · rw [hnxt] at hle_pk; omega
        · rfl
      by_cases hwrap : j.1 + (p k).1 < n
      · rw [Nat.mod_eq_of_lt hwrap] at hq_val
        have hgt_k : (p k).1 < (p m).1 := by omega
        have hkm : k < m := p.lt_iff_lt.mp hgt_k
        change k.1 < m.1 at hkm
        have := m.2
        omega
      · have hmod : (j.1 + (p k).1) % n = j.1 + (p k).1 - n := by
          have h1 : j.1 + (p k).1 - n < n := by have := (p ⟨0, hs⟩).2; omega
          rw [Nat.mod_eq_sub_mod (not_lt.mp hwrap), Nat.mod_eq_of_lt h1]
        rw [hmod] at hq_val
        have hlt_0 : (p m).1 < (p ⟨0, hs⟩).1 := by omega
        have hm0 : m < ⟨0, hs⟩ := p.lt_iff_lt.mp hlt_0
        change m.1 < 0 at hm0
        omega
  have hprefix_frac : ∀ (k : Fin s) {d : ℕ}, 1 ≤ d → d ≤ L k → IsFrac (prefixSum c (πk k) d) := by
    intro k d hd1 hdL
    have hsplit : prefixSum c (πk k) d =
        c (πk k ⟨0, hn⟩) + (prefixSum c (πk k) d - prefixSum c (πk k) 1) := by
      rw [prefixSum_one c (πk k) hn]; ring
    rw [hsplit]
    have hfirst : IsFrac (c (πk k ⟨0, hn⟩)) := by
      dsimp [πk]
      rw [rotatePrefix_apply_lt π hn le_rfl (p k).1 hn]
      have hfin : (⟨(0 + (p k).1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn) le_rfl⟩ : Fin n) = p k :=
        Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt (p k).2])
      rw [hfin]
      exact hp_frac k
    have hrest : ∃ z : ℤ, prefixSum c (πk k) d - prefixSum c (πk k) 1 = z := by
      rw [prefixSum_sub_eq_sum c (πk k) hd1]
      refine exists_int_sum _ _ fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      exact hint_inner k j hj'.1 (lt_of_lt_of_le hj'.2 hdL)
    exact isFrac_add_int hfirst hrest
  have hdiff_int : ∀ (k : Fin s) {u v : ℕ}, 1 ≤ u → u ≤ v → v ≤ L k →
      ∃ z : ℤ, prefixSum c (πk k) v - prefixSum c (πk k) u = z := by
    intro k u v hu1 huv hvL
    rw [prefixSum_sub_eq_sum c (πk k) huv]
    refine exists_int_sum _ _ fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    exact hint_inner k j (le_trans hu1 hj'.1) (lt_of_lt_of_le hj'.2 hvL)
  have hL_lt_card : ∀ (k : Fin s) (S : Finset (Fin n)), Yields c (πk k) S → L k < S.card := by
    intro k S hS
    by_contra hle
    have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hS.nonempty
    have hfrac := hprefix_frac k h1 (not_lt.mp hle)
    exact isFrac_ne_one hfrac hS.prefixSum_card
  let typeGtOne : Finset (Fin s) :=
    Finset.univ.filter (fun k : Fin s ↦ ∃ d : ℕ, 1 ≤ d ∧ d ≤ L k ∧ 1 ≤ prefixSum c (πk k) d)
  have hgtOne_bad : ∀ k ∈ typeGtOne, IsBad c (πk k) := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨d, hd1, hdL, hge1⟩
    rw [isBad_iff]
    intro S hS
    have hltS : d < S.card := lt_of_le_of_lt hdL (hL_lt_card k S hS)
    have hlt1 := (yields_iff.mp hS).2.2 d hd1 hltS
    linarith
  have hpos_bad_or_sw : ∀ k : Fin s,
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ L k ∧ 0 < prefixSum c (πk k) d) →
      IsBad c (πk k) ∨ IsSwitchablePerm c (πk k) := by
    intro k ⟨d, hd1, hdL, hpos⟩
    by_cases hbad : IsBad c (πk k)
    · exact Or.inl hbad
    · right
      rw [isBad_def] at hbad
      push Not at hbad
      rcases hbad with ⟨S, hS⟩
      have hltS : d < S.card := lt_of_le_of_lt hdL (hL_lt_card k S hS)
      exact isSwitchablePerm_of_yields_of_prefixSum_pos hS hltS hpos
  by_cases hmany : b ≤ typeGtOne.card
  · left
    have hle : typeGtOne.card ≤
        (Finset.univ.filter (fun r : Fin n ↦ IsBad c (rotatePrefix π n r.1))).card := by
      have hinj : (typeGtOne.image p).card = typeGtOne.card :=
        Finset.card_image_of_injective typeGtOne p.injective
      rw [← hinj]
      refine Finset.card_le_card ?_
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgtOne_bad k hk⟩
    exact le_trans hmany hle
  · right
    have hfew : typeGtOne.card < b := not_le.mp hmany
    let BS : Finset (Fin s) :=
      Finset.univ.filter (fun k : Fin s ↦ IsBad c (πk k) ∨ IsSwitchablePerm c (πk k))
    have hBS_le : BS.card ≤ (Finset.univ.filter (fun r : Fin n ↦
        IsBad c (rotatePrefix π n r.1) ∨ IsSwitchablePerm c (rotatePrefix π n r.1))).card := by
      have hinj : (BS.image p).card = BS.card :=
        Finset.card_image_of_injective BS p.injective
      rw [← hinj]
      refine Finset.card_le_card ?_
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    -- Offsets and interval decomposition starting from any `k₀ : Fin s`.
    let idx : Fin s → ℕ → Fin s := fun k₀ t ↦ ⟨(k₀.1 + t) % s, Nat.mod_lt _ hs⟩
    let off : Fin s → ℕ → ℕ := fun k₀ t ↦ ∑ i ∈ Finset.range t, L (idx k₀ i)
    have hoff_s : ∀ k₀ : Fin s, off k₀ s = n := by
      intro k₀
      dsimp [off]
      rw [← hsum_L]
      refine Finset.sum_bij (fun i _ ↦ idx k₀ i) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ < s := Finset.mem_range.mp hi₁
        have h2 : i₂ < s := Finset.mem_range.mp hi₂
        have hval : (k₀.1 + i₁) % s = (k₀.1 + i₂) % s := congrArg Fin.val heq
        have hmod1 : ((k₀.1 + i₁) % s + (s - k₀.1)) % s = i₁ := by
          rw [Nat.mod_add_mod]
          have : k₀.1 + i₁ + (s - k₀.1) = i₁ + s := by have := k₀.2; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        have hmod2 : ((k₀.1 + i₂) % s + (s - k₀.1)) % s = i₂ := by
          rw [Nat.mod_add_mod]
          have : k₀.1 + i₂ + (s - k₀.1) = i₂ + s := by have := k₀.2; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [← hmod1, ← hmod2, hval]
      · intro k _
        let i : ℕ := (k.1 + (s - k₀.1)) % s
        refine ⟨i, Finset.mem_range.mpr (Nat.mod_lt _ hs), ?_⟩
        ext
        dsimp [idx, i]
        rw [Nat.add_mod_mod]
        have : k₀.1 + (k.1 + (s - k₀.1)) = k.1 + s := by have := k₀.2; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
      · intro _ _; rfl
    have hoff_mono : ∀ k₀ : Fin s, StrictMono (off k₀) := by
      intro k₀
      refine strictMono_nat_of_lt_succ fun t ↦ ?_
      dsimp [off]
      rw [Finset.sum_range_succ]
      have := hL_pos (idx k₀ t)
      omega
    have hrot_off : ∀ (k₀ : Fin s) (t : ℕ), rotatePrefix (πk k₀) n (off k₀ t) = πk (idx k₀ t) := by
      intro k₀ t
      induction t with
      | zero =>
        simp only [off, Finset.range_zero, Finset.sum_empty, rotatePrefix_zero]
        congr 1
        ext; dsimp [idx]; exact (Nat.mod_eq_of_lt k₀.2).symm
      | succ t ih =>
        have hsucc : off k₀ (t + 1) = off k₀ t + L (idx k₀ t) := Finset.sum_range_succ _ t
        rw [hsucc, ← rotatePrefix_rotatePrefix (πk k₀) hn le_rfl, ih, hrot_step (idx k₀ t)]
        congr 1
        ext
        dsimp [nextIdx, idx]
        rw [Nat.mod_add_mod, add_assoc]
    have hinterval : ∀ (k₀ : Fin s) (x : ℕ), 0 < x → x ≤ n →
        ∃ m : Fin s, off k₀ m.1 < x ∧ x ≤ off k₀ (m.1 + 1) := by
      intro k₀ x hx0 hxn
      let Sx : Finset (Fin s) := Finset.univ.filter (fun m : Fin s ↦ x ≤ off k₀ (m.1 + 1))
      have hSx_ne : Sx.Nonempty := by
        refine ⟨⟨s - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have : s - 1 + 1 = s := by omega
        rw [this, hoff_s k₀]
        exact hxn
      let m : Fin s := Sx.min' hSx_ne
      refine ⟨m, ?_, (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2⟩
      rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
      · simp [off, hm0, hx0]
      · let m' : Fin s := ⟨m.1 - 1, by omega⟩
        have hm'_lt : m' < m := by change m.1 - 1 < m.1; omega
        have hm'_not : m' ∉ Sx := fun hmem ↦
          not_le.mpr hm'_lt (Finset.min'_le Sx m' hmem)
        simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm'_not
        have : m'.1 + 1 = m.1 := by dsimp [m']; omega
        rwa [this] at hm'_not
    by_cases hsb : s < b
    · -- Case `1 ≤ s < b`: it suffices to find at least one bad or switchable starting point.
      have hBS_pos : 1 ≤ BS.card := by
        by_cases hex : ∃ k : Fin s, ∃ d : ℕ, 1 ≤ d ∧ d ≤ L k ∧ 0 < prefixSum c (πk k) d
        · rcases hex with ⟨k, hd⟩
          have hkBS : k ∈ BS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_bad_or_sw k hd⟩
          exact Finset.card_pos.mpr ⟨k, hkBS⟩
        · push Not at hex
          have hall_neg : ∀ (k : Fin s) {d : ℕ}, 1 ≤ d → d ≤ L k → prefixSum c (πk k) d < 0 := by
            intro k d hd1 hdL
            exact lt_of_le_of_ne (hex k d hd1 hdL) (isFrac_ne_zero (hprefix_frac k hd1 hdL))
          let k₀ : Fin s := ⟨0, hs⟩
          have hoff_neg : ∀ t : ℕ, t ≤ s → prefixSum c (πk k₀) (off k₀ t) ≤ 0 := by
            intro t
            induction t with
            | zero => intro _; simp [off]
            | succ t ih =>
              intro ht
              have hsucc : off k₀ (t + 1) = off k₀ t + L (idx k₀ t) := Finset.sum_range_succ _ t
              have hle_n : off k₀ t + L (idx k₀ t) ≤ n := by
                rw [← hsucc, ← hoff_s k₀]
                exact (hoff_mono k₀).monotone ht
              have hstep : prefixSum c (πk (idx k₀ t)) (L (idx k₀ t)) =
                  prefixSum c (πk k₀) (off k₀ t + L (idx k₀ t)) -
                  prefixSum c (πk k₀) (off k₀ t) := by
                rw [← hrot_off k₀ t]
                exact prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle_n
              have hlt0 : prefixSum c (πk (idx k₀ t)) (L (idx k₀ t)) < 0 :=
                hall_neg (idx k₀ t) (hL_pos (idx k₀ t)) le_rfl
              have ih' := ih (by omega)
              rw [hsucc]
              linarith
          have hbad0 : IsBad c (πk k₀) := by
            rw [isBad_iff]
            intro S hS
            have h1 : 0 < S.card := Finset.Nonempty.card_pos hS.nonempty
            have hle_n : S.card ≤ n := by simpa using Finset.card_le_univ S
            rcases hinterval k₀ S.card h1 hle_n with ⟨m, hm_lt, hm_le⟩
            have hsucc : off k₀ (m.1 + 1) = off k₀ m.1 + L (idx k₀ m.1) :=
              Finset.sum_range_succ _ m.1
            let d : ℕ := S.card - off k₀ m.1
            have hd1 : 1 ≤ d := by omega
            have hdL : d ≤ L (idx k₀ m.1) := by omega
            have hadd : off k₀ m.1 + d = S.card := by omega
            have htail : prefixSum c (πk (idx k₀ m.1)) d =
                prefixSum c (πk k₀) S.card - prefixSum c (πk k₀) (off k₀ m.1) := by
              rw [← hrot_off k₀ m.1, ← hadd]
              exact prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl (by omega)
            have hlt0 : prefixSum c (πk (idx k₀ m.1)) d < 0 := hall_neg (idx k₀ m.1) hd1 hdL
            have hle0 : prefixSum c (πk k₀) (off k₀ m.1) ≤ 0 := hoff_neg m.1 (le_of_lt m.2)
            linarith [hS.prefixSum_card]
          exact Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hbad0⟩⟩
      have hsb_div : (s : ℝ) / (b : ℝ) ≤ 1 := by
        rw [div_le_one hb_pos]
        exact_mod_cast le_of_lt hsb
      have h1_le : (1 : ℝ) ≤ (BS.card : ℝ) := by exact_mod_cast hBS_pos
      have hBS_leR : (BS.card : ℝ) ≤ ((Finset.univ.filter (fun r : Fin n ↦
          IsBad c (rotatePrefix π n r.1) ∨
            IsSwitchablePerm c (rotatePrefix π n r.1))).card : ℝ) := by
        exact_mod_cast hBS_le
      linarith
    · -- Case `b ≤ s`: every `b` consecutive cyclic intervals contain a bad or switchable start.
      have hbs : b ≤ s := not_lt.mp hsb
      have hwindow : ∀ k₀ : Fin s,
          ∃ t : Fin b, (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ BS := by
        intro k₀
        by_contra hnone
        push Not at hnone
        have hnotBS : ∀ t : Fin b,
            ¬ IsBad c (πk (idx k₀ t.1)) ∧ ¬ IsSwitchablePerm c (πk (idx k₀ t.1)) := by
          intro t
          have ht := hnone t
          simp only [BS, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at ht
          exact ht
        have hall_neg : ∀ (t : Fin b) {d : ℕ}, 1 ≤ d → d ≤ L (idx k₀ t.1) →
            prefixSum c (πk (idx k₀ t.1)) d < 0 := by
          intro t d hd1 hdL
          have hle0 : prefixSum c (πk (idx k₀ t.1)) d ≤ 0 := by
            by_contra hpos
            have hdisj := hpos_bad_or_sw (idx k₀ t.1) ⟨d, hd1, hdL, not_le.mp hpos⟩
            rcases hdisj with hb' | hsw'
            · exact (hnotBS t).1 hb'
            · exact (hnotBS t).2 hsw'
          exact lt_of_le_of_ne hle0 (isFrac_ne_zero (hprefix_frac (idx k₀ t.1) hd1 hdL))
        have hy_ex : ∀ t : Fin b, ∃ S : Finset (Fin n), Yields c (πk (idx k₀ t.1)) S := by
          intro t
          have hnb := (hnotBS t).1
          rw [isBad_def] at hnb
          push Not at hnb
          exact hnb
        choose S hS using hy_ex
        let e : Fin b → ℕ := fun t ↦ off k₀ t.1 + (S t).card
        have he_step : ∀ (t : ℕ) (ht : t + 1 < b), e ⟨t + 1, ht⟩ < e ⟨t, by omega⟩ := by
          intro t ht
          have ht0 : t < b := by omega
          have hLt : L (idx k₀ t) < (S ⟨t, ht0⟩).card :=
            hL_lt_card (idx k₀ t) (S ⟨t, ht0⟩) (hS ⟨t, ht0⟩)
          let rem : ℕ := (S ⟨t, ht0⟩).card - L (idx k₀ t)
          have hrem1 : 1 ≤ rem := by omega
          have hsum_rem : L (idx k₀ t) + rem = (S ⟨t, ht0⟩).card := by omega
          have hSn : (S ⟨t, ht0⟩).card ≤ n := by simpa using Finset.card_le_univ (S ⟨t, ht0⟩)
          have hrot_t : rotatePrefix (πk (idx k₀ t)) n (L (idx k₀ t)) = πk (idx k₀ (t + 1)) := by
            rw [hrot_step (idx k₀ t)]
            congr 1; ext; dsimp [nextIdx, idx]; rw [Nat.mod_add_mod, add_assoc]
          have hrem_sum : prefixSum c (πk (idx k₀ (t + 1))) rem =
              1 - prefixSum c (πk (idx k₀ t)) (L (idx k₀ t)) := by
            rw [← hrot_t,
              prefixSum_rotatePrefix_le c (πk (idx k₀ t)) hn le_rfl
                (by omega : L (idx k₀ t) + rem ≤ n),
              hsum_rem, (hS ⟨t, ht0⟩).prefixSum_card]
          have hneg : prefixSum c (πk (idx k₀ t)) (L (idx k₀ t)) < 0 :=
            hall_neg ⟨t, ht0⟩ (hL_pos (idx k₀ t)) le_rfl
          have hgt1 : 1 < prefixSum c (πk (idx k₀ (t + 1))) rem := by linarith
          have hcard_lt : (S ⟨t + 1, ht⟩).card < rem := by
            by_contra hge
            have hle_S : rem ≤ (S ⟨t + 1, ht⟩).card := not_lt.mp hge
            rcases eq_or_lt_of_le hle_S with heq | hlt
            · rw [heq, (hS ⟨t + 1, ht⟩).prefixSum_card] at hgt1; linarith
            · have := (yields_iff.mp (hS ⟨t + 1, ht⟩)).2.2 rem hrem1 hlt
              linarith
          have hoff_succ : off k₀ (t + 1) = off k₀ t + L (idx k₀ t) := Finset.sum_range_succ _ t
          dsimp [e]
          omega
        have he_anti : StrictAnti e := by
          intro t₁ t₂ hlt
          have hdiff : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d + 1 < b),
              e ⟨a + d + 1, ha⟩ < e ⟨a, by omega⟩ := by
            intro d
            induction d with
            | zero => intro a ha; exact he_step a ha
            | succ d ih =>
              intro a ha
              exact lt_trans (he_step (a + d + 1) ha) (ih a (by omega))
          have h1 : t₁.1 < t₂.1 := hlt
          let d := t₂.1 - t₁.1 - 1
          have h2 : t₂ = ⟨t₁.1 + d + 1, by omega⟩ := Fin.ext (by dsimp [d]; omega)
          rw [h2]
          exact hdiff d t₁.1 (by omega)
        have he_pos : ∀ t : Fin b, 0 < e t := by
          intro t
          have := Finset.Nonempty.card_pos (hS t).nonempty
          dsimp [e]; omega
        have he_le_n : ∀ t : Fin b, e t ≤ n := by
          intro t
          have hle0 : e t ≤ e ⟨0, hb⟩ := he_anti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le t.1))
          have h0 : e ⟨0, hb⟩ = (S ⟨0, hb⟩).card := by simp [e, off]
          have hSn : (S ⟨0, hb⟩).card ≤ n := by simpa using Finset.card_le_univ (S ⟨0, hb⟩)
          omega
        have hm_ex : ∀ t : Fin b, ∃ m : Fin s, off k₀ m.1 < e t ∧ e t ≤ off k₀ (m.1 + 1) :=
          fun t ↦ hinterval k₀ (e t) (he_pos t) (he_le_n t)
        choose m hm_lt hm_le using hm_ex
        -- Ending interval indices are strictly decreasing: `m (t + 1) < m t`.
        have hm_step : ∀ (t : ℕ) (ht : t + 1 < b), (m ⟨t + 1, ht⟩).1 < (m ⟨t, by omega⟩).1 := by
          intro t ht
          have ht0 : t < b := by omega
          have he_lt : e ⟨t + 1, ht⟩ < e ⟨t, ht0⟩ := he_step t ht
          have hle_m : (m ⟨t + 1, ht⟩).1 ≤ (m ⟨t, ht0⟩).1 := by
            by_contra hgt
            have hle1 : (m ⟨t, ht0⟩).1 + 1 ≤ (m ⟨t + 1, ht⟩).1 := by omega
            have hmono := (hoff_mono k₀).monotone hle1
            have h1 := hm_le ⟨t, ht0⟩
            have h2 := hm_lt ⟨t + 1, ht⟩
            omega
          refine lt_of_le_of_ne hle_m ?_
          intro hmeq
          let M : Fin s := m ⟨t, ht0⟩
          have hM1 : off k₀ M.1 < e ⟨t + 1, ht⟩ := by
            have := hm_lt ⟨t + 1, ht⟩; rwa [hmeq] at this
          have hM2 : e ⟨t, ht0⟩ ≤ off k₀ (M.1 + 1) := hm_le ⟨t, ht0⟩
          have hsuccM : off k₀ (M.1 + 1) = off k₀ M.1 + L (idx k₀ M.1) :=
            Finset.sum_range_succ _ M.1
          let u : ℕ := e ⟨t + 1, ht⟩ - off k₀ M.1
          let v : ℕ := e ⟨t, ht0⟩ - off k₀ M.1
          have hu1 : 1 ≤ u := by omega
          have huv : u ≤ v := by omega
          have hvL : v ≤ L (idx k₀ M.1) := by omega
          have hint_uv :
              ∃ z : ℤ, prefixSum c (πk (idx k₀ M.1)) v - prefixSum c (πk (idx k₀ M.1)) u = z :=
            hdiff_int (idx k₀ M.1) hu1 huv hvL
          have hv_eq : prefixSum c (πk (idx k₀ M.1)) v =
              prefixSum c (πk k₀) (e ⟨t, ht0⟩) - prefixSum c (πk k₀) (off k₀ M.1) := by
            rw [← hrot_off k₀ M.1]
            have hadd : off k₀ M.1 + v = e ⟨t, ht0⟩ := by omega
            have hle' : off k₀ M.1 + v ≤ n := by rw [hadd]; exact he_le_n ⟨t, ht0⟩
            rw [prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle', hadd]
          have hu_eq : prefixSum c (πk (idx k₀ M.1)) u =
              prefixSum c (πk k₀) (e ⟨t + 1, ht⟩) - prefixSum c (πk k₀) (off k₀ M.1) := by
            rw [← hrot_off k₀ M.1]
            have hadd : off k₀ M.1 + u = e ⟨t + 1, ht⟩ := by omega
            have hle' : off k₀ M.1 + u ≤ n := by rw [hadd]; exact he_le_n ⟨t + 1, ht⟩
            rw [prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle', hadd]
          have het_eq : prefixSum c (πk k₀) (e ⟨t, ht0⟩) - prefixSum c (πk k₀) (off k₀ t) = 1 := by
            have hle' : off k₀ t + (S ⟨t, ht0⟩).card ≤ n := he_le_n ⟨t, ht0⟩
            have h1 := prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle'
            rw [hrot_off k₀ t, (hS ⟨t, ht0⟩).prefixSum_card] at h1
            exact h1.symm
          have het1_eq : prefixSum c (πk k₀) (e ⟨t + 1, ht⟩) -
              prefixSum c (πk k₀) (off k₀ (t + 1)) = 1 := by
            have hle' : off k₀ (t + 1) + (S ⟨t + 1, ht⟩).card ≤ n := he_le_n ⟨t + 1, ht⟩
            have h1 := prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle'
            rw [hrot_off k₀ (t + 1), (hS ⟨t + 1, ht⟩).prefixSum_card] at h1
            exact h1.symm
          have hIt_eq : prefixSum c (πk (idx k₀ t)) (L (idx k₀ t)) =
              prefixSum c (πk k₀) (off k₀ (t + 1)) - prefixSum c (πk k₀) (off k₀ t) := by
            rw [← hrot_off k₀ t]
            have hsucc_t : off k₀ (t + 1) = off k₀ t + L (idx k₀ t) := Finset.sum_range_succ _ t
            have hle' : off k₀ t + L (idx k₀ t) ≤ n := by
              rw [← hsucc_t, ← hoff_s k₀]; exact (hoff_mono k₀).monotone (by omega)
            rw [prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle', ← hsucc_t]
          have heq_neg : prefixSum c (πk (idx k₀ M.1)) v - prefixSum c (πk (idx k₀ M.1)) u =
              - prefixSum c (πk (idx k₀ t)) (L (idx k₀ t)) := by
            linarith
          have hfrac_neg : IsFrac (- prefixSum c (πk (idx k₀ t)) (L (idx k₀ t))) :=
            isFrac_neg (hprefix_frac (idx k₀ t) (hL_pos (idx k₀ t)) le_rfl)
          rw [heq_neg] at hint_uv
          exact hfrac_neg hint_uv
        have hm_anti : StrictAnti m := by
          intro t₁ t₂ hlt
          have hdiff : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d + 1 < b),
              (m ⟨a + d + 1, ha⟩).1 < (m ⟨a, by omega⟩).1 := by
            intro d
            induction d with
            | zero => intro a ha; exact hm_step a ha
            | succ d ih =>
              intro a ha
              exact lt_trans (hm_step (a + d + 1) ha) (ih a (by omega))
          have h1 : t₁.1 < t₂.1 := hlt
          let d := t₂.1 - t₁.1 - 1
          have h2 : t₂ = ⟨t₁.1 + d + 1, by omega⟩ := Fin.ext (by dsimp [d]; omega)
          rw [h2]
          exact hdiff d t₁.1 (by omega)
        -- Every ending interval `idx k₀ (m t)` must have Type `> 1`,
        -- contradicting `typeGtOne.card < b`.
        have hm_in_gtOne : ∀ t : Fin b, idx k₀ (m t).1 ∈ typeGtOne := by
          intro t
          let M : Fin s := m t
          have hM_lt : off k₀ M.1 < e t := hm_lt t
          have hM_le : e t ≤ off k₀ (M.1 + 1) := hm_le t
          let d : ℕ := e t - off k₀ M.1
          have hsuccM : off k₀ (M.1 + 1) = off k₀ M.1 + L (idx k₀ M.1) :=
            Finset.sum_range_succ _ M.1
          have hd1 : 1 ≤ d := by omega
          have hdL : d ≤ L (idx k₀ M.1) := by omega
          have hlt_tM : t.1 < M.1 := by
            have hLt : L (idx k₀ t.1) < (S t).card := hL_lt_card (idx k₀ t.1) (S t) (hS t)
            have hoff_succ : off k₀ (t.1 + 1) = off k₀ t.1 + L (idx k₀ t.1) :=
              Finset.sum_range_succ _ t.1
            have h1 : off k₀ (t.1 + 1) < e t := by dsimp [e]; omega
            by_contra hle
            have hle1 : M.1 + 1 ≤ t.1 + 1 := by omega
            have hmono := (hoff_mono k₀).monotone hle1
            omega
          have hoff_lt : off k₀ t.1 < off k₀ M.1 := hoff_mono k₀ hlt_tM
          let u : ℕ := off k₀ M.1 - off k₀ t.1
          have huS : u < (S t).card := by dsimp [e] at hM_lt; omega
          have hd_sum : prefixSum c (πk (idx k₀ M.1)) d =
              prefixSum c (πk k₀) (e t) - prefixSum c (πk k₀) (off k₀ M.1) := by
            rw [← hrot_off k₀ M.1]
            have hadd : off k₀ M.1 + d = e t := by omega
            have hle' : off k₀ M.1 + d ≤ n := by rw [hadd]; exact he_le_n t
            rw [prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle', hadd]
          have hu_sum : prefixSum c (πk (idx k₀ t.1)) u =
              prefixSum c (πk k₀) (off k₀ M.1) - prefixSum c (πk k₀) (off k₀ t.1) := by
            rw [← hrot_off k₀ t.1]
            have hadd : off k₀ t.1 + u = off k₀ M.1 := by omega
            have hle' : off k₀ t.1 + u ≤ n := by
              rw [hadd, ← hoff_s k₀]; exact (hoff_mono k₀).monotone (le_of_lt M.2)
            rw [prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle', hadd]
          have het_sum : prefixSum c (πk k₀) (e t) - prefixSum c (πk k₀) (off k₀ t.1) = 1 := by
            have hle' : off k₀ t.1 + (S t).card ≤ n := he_le_n t
            have h1 := prefixSum_rotatePrefix_le c (πk k₀) hn le_rfl hle'
            rw [hrot_off k₀ t.1, (hS t).prefixSum_card] at h1
            exact h1.symm
          have hge1 : 1 ≤ prefixSum c (πk (idx k₀ M.1)) d := by
            by_contra hlt1
            have hpos_u : 0 < prefixSum c (πk (idx k₀ t.1)) u := by linarith
            exact (hnotBS t).2 (isSwitchablePerm_of_yields_of_prefixSum_pos (hS t) huS hpos_u)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd1, hdL, hge1⟩⟩
        have hidx_inj : Function.Injective (fun t : Fin b ↦ idx k₀ (m t).1) := by
          intro t₁ t₂ heq
          have hval : (k₀.1 + (m t₁).1) % s = (k₀.1 + (m t₂).1) % s := congrArg Fin.val heq
          have hmod1 : ((k₀.1 + (m t₁).1) % s + (s - k₀.1)) % s = (m t₁).1 := by
            rw [Nat.mod_add_mod]
            have : k₀.1 + (m t₁).1 + (s - k₀.1) = (m t₁).1 + s := by have := k₀.2; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (m t₁).2]
          have hmod2 : ((k₀.1 + (m t₂).1) % s + (s - k₀.1)) % s = (m t₂).1 := by
            rw [Nat.mod_add_mod]
            have : k₀.1 + (m t₂).1 + (s - k₀.1) = (m t₂).1 + s := by have := k₀.2; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (m t₂).2]
          have hmeq : m t₁ = m t₂ := Fin.ext (by rw [← hmod1, ← hmod2, hval])
          exact hm_anti.injective hmeq
        have hcard_ge : b ≤ typeGtOne.card := by
          calc b = (Finset.univ : Finset (Fin b)).card := by simp
            _ = ((Finset.univ : Finset (Fin b)).image (fun t ↦ idx k₀ (m t).1)).card :=
                (Finset.card_image_of_injective _ hidx_inj).symm
            _ ≤ typeGtOne.card := by
                refine Finset.card_le_card ?_
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨t, _, rfl⟩
                exact hm_in_gtOne t
        omega
      -- Double-count pairs `(k₀, t) ∈ Fin s × Fin b` with `(k₀ + t) % s ∈ BS`.
      have havg : s ≤ b * BS.card := by
        have hleft : s ≤ ∑ k₀ : Fin s,
            ∑ t : Fin b, if (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ BS then 1 else 0 := by
          calc s = ∑ _k₀ : Fin s, (1 : ℕ) := by simp
            _ ≤ ∑ k₀ : Fin s,
                ∑ t : Fin b,
                  if (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ BS then 1 else 0 := by
              refine Finset.sum_le_sum fun k₀ _ ↦ ?_
              rcases hwindow k₀ with ⟨t, ht⟩
              calc (1 : ℕ) = (if (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ BS
                    then 1 else 0) := by simp [ht]
                _ ≤ _ := Finset.single_le_sum (f := fun t : Fin b ↦
                    if (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ BS then 1 else 0)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
        have hright : ∑ k₀ : Fin s,
            ∑ t : Fin b, (if (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ BS then 1 else 0) =
            b * BS.card := by
          rw [Finset.sum_comm]
          have hinner : ∀ t : Fin b,
              ∑ k₀ : Fin s,
                (if (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ BS then 1 else 0) =
              BS.card := by
            intro t
            have hts : t.1 < s := lt_of_lt_of_le t.2 hbs
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine Finset.card_bij (fun k₀ _ ↦ ⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩) ?_ ?_ ?_
            · intro k₀ hk₀; exact (Finset.mem_filter.mp hk₀).2
            · intro k₁ _ k₂ _ heq
              have hval : (k₁.1 + t.1) % s = (k₂.1 + t.1) % s := congrArg Fin.val heq
              have h1 : ((k₁.1 + t.1) % s + (s - t.1)) % s = k₁.1 := by
                rw [Nat.mod_add_mod]
                have : k₁.1 + t.1 + (s - t.1) = k₁.1 + s := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k₁.2]
              have h2 : ((k₂.1 + t.1) % s + (s - t.1)) % s = k₂.1 := by
                rw [Nat.mod_add_mod]
                have : k₂.1 + t.1 + (s - t.1) = k₂.1 + s := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k₂.2]
              exact Fin.ext (by rw [← h1, ← h2, hval])
            · intro j hj
              let k₀ : Fin s := ⟨(j.1 + (s - t.1)) % s, Nat.mod_lt _ hs⟩
              have hstep : (⟨(k₀.1 + t.1) % s, Nat.mod_lt _ hs⟩ : Fin s) = j := by
                ext; dsimp [k₀]
                rw [Nat.mod_add_mod]
                have : j.1 + (s - t.1) + t.1 = j.1 + s := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
              exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hstep]⟩, hstep⟩
          simp [hinner]
        omega
      rw [div_le_iff₀ hb_pos]
      have hnat : s ≤ (Finset.univ.filter (fun r : Fin n ↦
          IsBad c (rotatePrefix π n r.1) ∨
            IsSwitchablePerm c (rotatePrefix π n r.1))).card * b := by
        calc s ≤ b * BS.card := havg
          _ = BS.card * b := mul_comm _ _
          _ ≤ _ := Nat.mul_le_mul_right b hBS_le
      exact_mod_cast hnat

/-! ### Part (b) of Theorem 3.1 and Combined Statements -/

/-- **Theorem 3.1(b) (`thm:furtherstab`)**: If a hyperplane `{x | c ⬝ᵥ x = 1}` in `ℝⁿ` has weight
`w(h) > 1 - r / n`, then at most `2 * r ^ 2 - 1` coefficients are non-integral. -/
theorem card_nonInt_le_of_weight_gt {n r : ℕ} {c : Fin n → ℝ}
    (h : 1 - (r : ℝ) / (n : ℝ) < hyperplaneWeight c) :
    (by classical exact
      (Finset.univ.filter (fun i : Fin n ↦ ¬ ∃ z : ℤ, c i = z)).card) ≤ 2 * r ^ 2 - 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hr : 0 < r := by
    have hw1 : hyperplaneWeight c ≤ 1 := cliftonHuang_weight_le_one c
    have hpos : 0 < (r : ℝ) / (n : ℝ) := by linarith
    have hrR : (0 : ℝ) < (r : ℝ) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact (div_pos_iff_of_pos_right hnR).mp hpos
    exact_mod_cast hrR
  let s : ℕ := (Finset.univ.filter (fun i : Fin n ↦ ¬ ∃ z : ℤ, c i = z)).card
  change s ≤ 2 * r ^ 2 - 1
  by_contra hgt
  have hs_ge : 2 * r ^ 2 ≤ s := by
    have : 1 ≤ 2 * r ^ 2 := by nlinarith
    omega
  -- For every cyclic permutation `π ∈ basePerms n hn`, `2 * r ≤ (# bad) + (# bad or switchable)`.
  have hper_cycle : ∀ π ∈ basePerms n hn,
      2 * r ≤
        (Finset.univ.filter (fun j : Fin n ↦ IsBad c (rotatePrefix π n j.1))).card +
        (Finset.univ.filter (fun j : Fin n ↦
          IsBad c (rotatePrefix π n j.1) ∨ IsSwitchablePerm c (rotatePrefix π n j.1))).card := by
    intro π _
    have hdich := cyclic_bad_or_switchable_dichotomy hn hr c π
    rcases hdich with hbad | hbs
    · have hsub : (Finset.univ.filter (fun j : Fin n ↦ IsBad c (rotatePrefix π n j.1))).card ≤
          (Finset.univ.filter (fun j : Fin n ↦
            IsBad c (rotatePrefix π n j.1) ∨ IsSwitchablePerm c (rotatePrefix π n j.1))).card := by
        refine Finset.card_le_card ?_
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hj).2⟩
      omega
    · have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have h2r_le : (2 * r : ℝ) ≤ (s : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ hrR]
        have : ((2 * r ^ 2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
        push_cast at this
        linarith
      have h2r_nat : 2 * r ≤ (Finset.univ.filter (fun j : Fin n ↦
          IsBad c (rotatePrefix π n j.1) ∨ IsSwitchablePerm c (rotatePrefix π n j.1))).card := by
        have : ((2 * r : ℕ) : ℝ) ≤ ((Finset.univ.filter (fun j : Fin n ↦
            IsBad c (rotatePrefix π n j.1) ∨
              IsSwitchablePerm c (rotatePrefix π n j.1))).card : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      omega
  have hsum_ge : 2 * r * (n - 1) ! ≤
      (badPerms c).card +
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ IsBad c σ ∨ IsSwitchablePerm c σ)).card := by
    calc 2 * r * (n - 1) !
        = ∑ _π ∈ basePerms n hn, (2 * r) := by
            rw [Finset.sum_const, card_basePerms n hn, smul_eq_mul, mul_comm]
      _ ≤ ∑ π ∈ basePerms n hn,
            ((Finset.univ.filter (fun j : Fin n ↦ IsBad c (rotatePrefix π n j.1))).card +
             (Finset.univ.filter (fun j : Fin n ↦
               IsBad c (rotatePrefix π n j.1) ∨
                 IsSwitchablePerm c (rotatePrefix π n j.1))).card) :=
          Finset.sum_le_sum hper_cycle
      _ = (∑ π ∈ basePerms n hn,
            (Finset.univ.filter (fun j : Fin n ↦ IsBad c (rotatePrefix π n j.1))).card) +
          (∑ π ∈ basePerms n hn,
            (Finset.univ.filter (fun j : Fin n ↦
              IsBad c (rotatePrefix π n j.1) ∨
                IsSwitchablePerm c (rotatePrefix π n j.1))).card) :=
          Finset.sum_add_distrib
      _ = ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (IsBad c)).card +
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ IsBad c σ ∨ IsSwitchablePerm c σ)).card := by
          rw [← card_filter_perm_eq_sum_basePerms hn (IsBad c),
            ← card_filter_perm_eq_sum_basePerms hn (fun σ ↦ IsBad c σ ∨ IsSwitchablePerm c σ)]
      _ = (badPerms c).card +
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ IsBad c σ ∨ IsSwitchablePerm c σ)).card := by
          congr 1
          congr 1
          ext σ
          simp [mem_badPerms_iff]
  have hdisj_bs : Disjoint (badPerms c) (switchablePerms c) := by
    rw [Finset.disjoint_left]
    intro σ hb hsw
    rcases (isSwitchablePerm_def c σ ▸ mem_switchablePerms_iff.mp hsw) with ⟨S, hS, _⟩
    exact (isBad_def c σ ▸ mem_badPerms_iff.mp hb) ⟨S, hS⟩
  have hcard_bs : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ IsBad c σ ∨ IsSwitchablePerm c σ)).card =
      (badPerms c).card + (switchablePerms c).card := by
    rw [← Finset.card_union_of_disjoint hdisj_bs]
    congr 1
    ext σ
    simp [mem_badPerms_iff, mem_switchablePerms_iff]
  rw [hcard_bs] at hsum_ge
  have hsw_red : (switchablePerms c).card ≤ 2 * (redundantPerms c).card :=
    card_switchable_le_two_mul_redundant c
  have hbr_ge : r * (n - 1) ! ≤ (badPerms c).card + (redundantPerms c).card := by
    rw [mul_assoc] at hsum_ge
    omega
  have hw_le : hyperplaneWeight c ≤ 1 - (r : ℝ) / (n : ℝ) := by
    rw [hyperplaneWeight_eq_one_sub]
    have hdiv : (r : ℝ) / (n : ℝ) ≤
        ((badPerms c).card : ℝ) / (n ! : ℝ) + ((redundantPerms c).card : ℝ) / (n ! : ℝ) := by
      rw [← mul_factorial_pred_div_factorial hn r, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hbr_ge
    linarith
  linarith

/-- **Theorem 3.1 (`thm:furtherstab`)**: If an origin-avoiding affine hyperplane
`h = {x | c ⬝ᵥ x = 1}` in `ℝⁿ` has weight `w(h) > 1 - r / n`, then at most `r - 1` coefficients
satisfy `c_i > 1` and at most `2 * r ^ 2 - 1` coefficients are non-integral. -/
theorem further_stability {n r : ℕ} {c : Fin n → ℝ}
    (h : 1 - (r : ℝ) / (n : ℝ) < hyperplaneWeight c) :
    (Finset.univ.filter (fun i : Fin n ↦ 1 < c i)).card ≤ r - 1 ∧
      (by classical exact
        (Finset.univ.filter (fun i : Fin n ↦ ¬ ∃ z : ℤ, c i = z)).card) ≤ 2 * r ^ 2 - 1 :=
  ⟨card_gt_one_le_of_weight_gt h, card_nonInt_le_of_weight_gt h⟩

/-- Geometric form of **Theorem 3.1 (`thm:furtherstab`)**: for any origin-avoiding affine hyperplane
`H` in `ℝⁿ` with `w(H) > 1 - r / n`, its unique defining vector `c` (`H = {x | c ⬝ᵥ x = 1}`) has
at most `r - 1` coordinates greater than `1` and at most `2 * r ^ 2 - 1` non-integral
coordinates. -/
theorem further_stability_affine {n r : ℕ} {H : AffineSubspace ℝ (Fin n → ℝ)}
    (hH : IsOriginAvoidingHyperplane H)
    (hw : 1 - (r : ℝ) / (n : ℝ) < setWeight n (H : Set (Fin n → ℝ))) :
    ∃ c : Fin n → ℝ, c ≠ 0 ∧ H = affineHyperplaneOfVec c ∧
      (Finset.univ.filter (fun i : Fin n ↦ 1 < c i)).card ≤ r - 1 ∧
      (by classical exact
        (Finset.univ.filter (fun i : Fin n ↦ ¬ ∃ z : ℤ, c i = z)).card) ≤ 2 * r ^ 2 - 1 := by
  rcases (existsUnique_vec_of_isOriginAvoidingHyperplane hH).exists with ⟨c, hc_ne, rfl⟩
  rw [← hyperplaneWeight_eq_setWeight_affine] at hw
  exact ⟨c, hc_ne, rfl, card_gt_one_le_of_weight_gt hw, card_nonInt_le_of_weight_gt hw⟩

end

end Papers.arxiv_2306_07574
