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
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization and Enumeration of Weight-1 Hyperplanes (Sections 1.2 & 3.1)

This file formalizes Theorem 1.2 (`thm:main`), the tightness remark for `h_α`, and Corollary 1.3
(`cor:countweight1`) from *Stability for hyperplane covers* (Das, Djaljapayan, Lin, Yu,
`arXiv:2306.07574`):

* Coefficient characterization `IsWeightOneCoeff`: `c_i ≤ 1`, `∑ i, c i ≥ 1`, and `c_i ∈ ℤ`.
* Forward direction (`hyperplaneWeight_eq_one_of_isWeightOneCoeff`): every permutation in `S_n` is
  good, so `w(h) = 1`.
* Coordinate permutation invariance (`hyperplaneWeight_comp_perm`).
* Minimal tail-sum rotation lemma (`rotated_yields_of_min_tail_sum`, Section 3.1 Claim).
* Reverse direction Cases (1), (2), and (3) yielding `w(h) ≤ 1 - 1 / n`.
* Theorem 1.2 (`weight_stability_main`, `hyperplaneWeight_eq_one_iff`,
  `weight_stability_main_affine`, `setWeight_eq_one_iff_affine`).
* Tightness example `h_α` (`hyperplaneWeight_tight_example`).
* Corollary 1.3 (`weightOneSignSeqEquiv`, `card_weightOne_vecs`, `card_weightOne_hyperplanes`):
  the number of weight-`1` origin-avoiding affine hyperplanes in `ℝⁿ` is `C(2n - 1, n)`.
-/

namespace Papers.arxiv_2306_07574

public section

open scoped BigOperators Nat

/-! ### Coefficient Characterization and Elementary Integer-Sum Helpers -/

/-- Coefficient characterization of weight-`1` hyperplanes (Theorem 1.2): `c_i ≤ 1` for all `i`,
`∑ i, c i ≥ 1`, and `c_i ∈ ℤ` for all `i`. -/
def IsWeightOneCoeff {n : ℕ} (c : Fin n → ℝ) : Prop :=
  (∀ i, c i ≤ 1) ∧ (1 ≤ ∑ i, c i) ∧ (∀ i, ∃ z : ℤ, c i = z)

lemma isWeightOneCoeff_def {n : ℕ} (c : Fin n → ℝ) :
    IsWeightOneCoeff c = ((∀ i, c i ≤ 1) ∧ (1 ≤ ∑ i, c i) ∧ (∀ i, ∃ z : ℤ, c i = z)) := by rfl

@[simp]
lemma isWeightOneCoeff_iff {n : ℕ} {c : Fin n → ℝ} :
    IsWeightOneCoeff c ↔ (∀ i, c i ≤ 1) ∧ (1 ≤ ∑ i, c i) ∧ (∀ i, ∃ z : ℤ, c i = z) := by rfl

lemma IsWeightOneCoeff.ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : IsWeightOneCoeff c) : c ≠ 0 := by
  intro h0
  have hsum : (1 : ℝ) ≤ ∑ i : Fin n, c i := hc.2.1
  rw [h0] at hsum
  norm_num at hsum

private lemma exists_int_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, ∃ z : ℤ, f a = z) : ∃ z : ℤ, ∑ a ∈ s, f a = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rcases hf a (Finset.mem_insert_self a s) with ⟨za, hza⟩
    rcases ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) with ⟨zs, hzs⟩
    refine ⟨za + zs, ?_⟩
    rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]

private lemma exists_int_prefixSum {n : ℕ} {c : Fin n → ℝ} (hint : ∀ i, ∃ z : ℤ, c i = z)
    (π : Equiv.Perm (Fin n)) (k : ℕ) : ∃ z : ℤ, prefixSum c π k = z := by
  rw [prefixSum_def]
  exact exists_int_sum _ _ (fun j _ ↦ hint (π j))

private lemma le_zero_of_lt_one_of_exists_int {x : ℝ} (hlt : x < 1) (hz : ∃ z : ℤ, x = z) :
    x ≤ 0 := by
  rcases hz with ⟨z, rfl⟩
  have hzlt : z < 1 := by exact_mod_cast hlt
  have hzle : z ≤ 0 := by omega
  exact_mod_cast hzle

/-! ### Forward Direction of Theorem 1.2 -/

/-- Forward direction of Theorem 1.2 (`thm:main`, Section 3.1): if `c` satisfies the three
conditions of `IsWeightOneCoeff`, then every permutation in `S_n` is good and `w(h) = 1`. -/
theorem hyperplaneWeight_eq_one_of_isWeightOneCoeff {n : ℕ} {c : Fin n → ℝ}
    (hc : IsWeightOneCoeff c) : hyperplaneWeight c = 1 := by
  classical
  rcases isWeightOneCoeff_iff.mp hc with ⟨hle1, hsum1, hint⟩
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    norm_num at hsum1
  have hgood : ∀ π : Equiv.Perm (Fin n), IsGood c π := by
    intro π
    let T : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ 1 ≤ prefixSum c π k)
    have hTne : T.Nonempty := by
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩⟩
      rwa [prefixSum_full]
    let t : ℕ := T.min' hTne
    have ht_mem : t ∈ T := Finset.min'_mem T hTne
    have ht_icc : 1 ≤ t ∧ t ≤ n := Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1
    have ht_ge1 : 1 ≤ prefixSum c π t := (Finset.mem_filter.mp ht_mem).2
    have hlt1 : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < t → prefixSum c π ℓ < 1 := by
      intro ℓ hℓ1 hℓt
      by_contra hge
      push Not at hge
      have hmem : ℓ ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ1, le_trans (le_of_lt hℓt) ht_icc.2⟩, hge⟩
      exact not_le.mpr hℓt (Finset.min'_le T ℓ hmem)
    have hprev_lt1 : prefixSum c π (t - 1) < 1 := by
      by_cases ht1 : t = 1
      · rw [ht1, Nat.sub_self, prefixSum_zero]; norm_num
      · exact hlt1 (t - 1) (by omega) (by omega)
    have hprev_le0 : prefixSum c π (t - 1) ≤ 0 :=
      le_zero_of_lt_one_of_exists_int hprev_lt1 (exists_int_prefixSum hint π (t - 1))
    have ht_eq : prefixSum c π t = 1 := by
      have hsucc := prefixSum_succ c π (t := t - 1) (by omega)
      have hadd : t - 1 + 1 = t := by omega
      rw [hadd] at hsucc
      linarith [hle1 (π ⟨t - 1, by omega⟩)]
    let S : Finset (Fin n) := prefixFinset π t
    have hScard : S.card = t := card_prefixFinset π ht_icc.2
    have hY : Yields c π S := by
      rw [yields_iff]
      refine ⟨by rw [hScard], ?_, ?_⟩
      · rw [← prefixSum_eq_sum_prefixFinset, ht_eq]
      · intro ℓ hℓ1 hℓS
        exact hlt1 ℓ hℓ1 (hScard ▸ hℓS)
    rw [isGood_def]
    refine ⟨S, hY, ?_⟩
    intro r hr hry h0
    have hr0 : r = 0 := by
      by_contra hrne
      have hrpos : 1 ≤ r := by omega
      have hrt : r < t := hScard ▸ hr
      have hℓ1 : 1 ≤ t - r := by omega
      have hℓlt : t - r < S.card := by omega
      have hrot_lt : prefixSum c (rotatePrefix π S.card r) (t - r) < 1 :=
        (yields_iff.mp hry).2.2 (t - r) hℓ1 hℓlt
      have hrot_eq : prefixSum c (rotatePrefix π S.card r) (t - r) = 1 - prefixSum c π r := by
        rw [hScard, prefixSum_rotatePrefix_le c π (by omega) ht_icc.2 (by omega)]
        have hsum : r + (t - r) = t := by omega
        rw [hsum, ht_eq]
      have hrot_le0 : prefixSum c (rotatePrefix π S.card r) (t - r) ≤ 0 :=
        le_zero_of_lt_one_of_exists_int hrot_lt
          (exists_int_prefixSum hint (rotatePrefix π S.card r) (t - r))
      linarith [hlt1 r hrpos hrt]
    subst hr0
    simp
  have hall : goodPerms c = Finset.univ := by
    ext π
    simp [mem_goodPerms_iff, hgood π]
  rw [hyperplaneWeight_eq_card_good_div_factorial, hall, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  have hn0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact div_self hn0

/-! ### Coordinate Permutation Invariance -/

/-- Permuting the coordinates of `c` leaves the hyperplane weight `hyperplaneWeight c` unchanged. -/
theorem hyperplaneWeight_comp_perm {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hyperplaneWeight (c ∘ σ) = hyperplaneWeight c := by
  classical
  rw [hyperplaneWeight_eq_sum, hyperplaneWeight_eq_sum]
  refine Finset.sum_bij (fun S _ ↦ S.image σ) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
    exact hS.2
  · intro S₁ _ S₂ _ h
    exact Finset.image_injective σ.injective h
  · intro T hT
    rw [Finset.mem_filter] at hT
    refine ⟨T.image σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.symm.injective h)]
      simpa [Function.comp] using hT.2
    · ext x
      simp
  · intro S _
    rw [pointWeight_def, pointWeight_def]
    have hcard : (S.image σ).card = S.card := Finset.card_image_of_injective S σ.injective
    by_cases hne : S.Nonempty
    · have hne' : (S.image σ).Nonempty := hne.image σ
      simp [hne, hne', hcard]
    · have hne' : ¬ (S.image σ).Nonempty := by simpa using hne
      simp [hne, hne']

/-! ### Minimal Tail-Sum Rotation Claim (Section 3.1) -/

/-- **Claim (Section 3.1)**: If `π` yields `S` and `1 ≤ t₀ < |S|` is the smallest index minimizing
the tail sum `a_t = ∑_{i=t}^{|S|-1} c_{π(i)} = prefixSum c π |S| - prefixSum c π t` over
`0 ≤ t < |S|`, then rotating the `|S|`-prefix of `π` by `t₀` still yields `S`. -/
theorem rotated_yields_of_min_tail_sum {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (hY : Yields c π S) {t₀ : ℕ} (ht₀_pos : 1 ≤ t₀) (ht₀_lt : t₀ < S.card)
    (hmin : ∀ t < S.card,
      prefixSum c π S.card - prefixSum c π t₀ ≤ prefixSum c π S.card - prefixSum c π t)
    (hstrict : ∀ t < t₀,
      prefixSum c π S.card - prefixSum c π t₀ < prefixSum c π S.card - prefixSum c π t) :
    Yields c (rotatePrefix π S.card t₀) S := by
  have ht0 : 0 < S.card := by omega
  have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpt : prefixSum c π S.card = 1 := hY.prefixSum_card
  rw [yields_iff] at hY ⊢
  refine ⟨by rw [prefixFinset_rotatePrefix π ht0 htn, hY.1], hY.2.1, ?_⟩
  intro ℓ hℓ1 hℓlt
  by_cases hle : t₀ + ℓ ≤ S.card
  · rw [prefixSum_rotatePrefix_le c π ht0 htn hle]
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [hmin (t₀ + ℓ) hlt]
    · rw [heq, hpt]
      have h0 := hstrict 0 (by omega)
      rw [prefixSum_zero] at h0
      linarith
  · have hgt : S.card < t₀ + ℓ := not_le.mp hle
    rw [prefixSum_rotatePrefix_gt c π ht0 htn ht₀_lt (le_of_lt hℓlt) hgt, hpt]
    have hrem : t₀ + ℓ - S.card < t₀ := by omega
    linarith [hstrict (t₀ + ℓ - S.card) hrem]

/-- Existence corollary of `rotated_yields_of_min_tail_sum`: if `π` yields `S` and some
`1 ≤ t < |S|` has tail sum strictly less than `1`, then there is a nontrivial rotation
`1 ≤ t₀ < |S|` yielding `S`. -/
theorem exists_rotatePrefix_yields_of_tail_lt_one {n : ℕ} {c : Fin n → ℝ}
    {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (hY : Yields c π S) {t : ℕ}
    (ht1 : 1 ≤ t) (htlt : t < S.card)
    (htail : prefixSum c π S.card - prefixSum c π t < 1) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ < S.card ∧ Yields c (rotatePrefix π S.card t₀) S := by
  have ht0 : 0 < S.card := by omega
  have hne : (Finset.univ : Finset (Fin S.card)).Nonempty := ⟨⟨0, ht0⟩, Finset.mem_univ _⟩
  obtain ⟨rmin, _, hrmin⟩ := Finset.exists_min_image Finset.univ
    (fun r : Fin S.card ↦ prefixSum c π S.card - prefixSum c π r.1) hne
  let minVal : ℝ := prefixSum c π S.card - prefixSum c π rmin.1
  let minSet : Finset (Fin S.card) :=
    Finset.univ.filter (fun r : Fin S.card ↦ prefixSum c π S.card - prefixSum c π r.1 = minVal)
  have hminSet_ne : minSet.Nonempty := ⟨rmin, by simp [minSet, minVal]⟩
  let r₀ : Fin S.card := minSet.min' hminSet_ne
  have hr₀_mem : r₀ ∈ minSet := Finset.min'_mem minSet hminSet_ne
  have hr₀_val : prefixSum c π S.card - prefixSum c π r₀.1 = minVal :=
    (Finset.mem_filter.mp hr₀_mem).2
  have hmin : ∀ k < S.card,
      prefixSum c π S.card - prefixSum c π r₀.1 ≤ prefixSum c π S.card - prefixSum c π k := by
    intro k hk
    rw [hr₀_val]
    exact hrmin ⟨k, hk⟩ (Finset.mem_univ _)
  have hstrict : ∀ k < r₀.1,
      prefixSum c π S.card - prefixSum c π r₀.1 < prefixSum c π S.card - prefixSum c π k := by
    intro k hk
    have hle := hmin k (lt_trans hk r₀.2)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hkmem : (⟨k, lt_trans hk r₀.2⟩ : Fin S.card) ∈ minSet := by
      simp [minSet, ← heq, hr₀_val]
    exact not_le.mpr hk (Finset.min'_le minSet ⟨k, lt_trans hk r₀.2⟩ hkmem)
  have hr₀_pos : 1 ≤ r₀.1 := by
    by_contra h0
    have hr0 : r₀.1 = 0 := by omega
    have hle := hmin t htlt
    rw [hr0, prefixSum_zero, sub_zero, hY.prefixSum_card] at hle
    rw [hY.prefixSum_card] at htail
    linarith
  exact ⟨r₀.1, hr₀_pos, r₀.2, rotated_yields_of_min_tail_sum hY hr₀_pos r₀.2 hmin hstrict⟩

/-! ### Reverse Direction of Theorem 1.2: Cases (1), (2), and (3) -/

private lemma hyperplaneWeight_le_one_sub_inv_of_bad_add_redundant {n : ℕ} (hn : 1 ≤ n)
    {c : Fin n → ℝ} (h : (n - 1)! ≤ (badPerms c).card + (redundantPerms c).card) :
    hyperplaneWeight c ≤ 1 - 1 / (n : ℝ) := by
  rw [hyperplaneWeight_eq_one_sub]
  have hfac : Nat.factorial n = n * (n - 1)! := by
    cases n with
    | zero => omega
    | succ m => rw [Nat.succ_sub_one, Nat.factorial_succ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcast : ((n - 1)! : ℝ) ≤ ((badPerms c).card : ℝ) + ((redundantPerms c).card : ℝ) := by
    exact_mod_cast h
  have hdiv : ((n - 1)! : ℝ) / (Nat.factorial n : ℝ) = 1 / (n : ℝ) := by
    have hfacR : (Nat.factorial n : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by exact_mod_cast hfac
    have hne : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    rw [hfacR]
    field_simp
  have hle : ((n - 1)! : ℝ) / (Nat.factorial n : ℝ) ≤
      (((badPerms c).card : ℝ) + ((redundantPerms c).card : ℝ)) / (Nat.factorial n : ℝ) :=
    div_le_div_of_nonneg_right hcast (le_of_lt hfac_pos)
  rw [hdiv, add_div] at hle
  linarith

/-- Case (1) of Theorem 1.2: if some coefficient satisfies `1 < c i₀`, then `w(h) ≤ 1 - 1 / n`. -/
theorem hyperplaneWeight_le_of_exists_gt_one {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ}
    {i₀ : Fin n} (hi₀ : 1 < c i₀) : hyperplaneWeight c ≤ 1 - 1 / (n : ℝ) := by
  have hn0 : 0 < n := by omega
  have hbad : ∀ π : Equiv.Perm (Fin n), π ⟨0, hn0⟩ = i₀ → IsBad c π := by
    intro π hπ0
    rw [isBad_iff]
    intro S hY
    have hScard : 1 ≤ S.card := Finset.Nonempty.card_pos hY.nonempty
    rcases eq_or_lt_of_le hScard with h1 | hgt1
    · have hp1 := hY.prefixSum_card
      rw [← h1, prefixSum_one c π hn0, hπ0] at hp1
      linarith
    · have hlt := (yields_iff.mp hY).2.2 1 le_rfl hgt1
      rw [prefixSum_one c π hn0, hπ0] at hlt
      linarith
  let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π ↦ π.trans (Equiv.swap ⟨0, hn0⟩ i₀)
  have hcard : (basePerms n hn0).card ≤ (badPerms c).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro π hπ
      rw [Finset.mem_coe, mem_badPerms_iff]
      apply hbad
      dsimp [f]
      rw [mem_basePerms_iff.mp hπ, Equiv.swap_apply_left]
    · intro π₁ _ π₂ _ heq
      have htrans := congrArg (fun τ ↦ τ.trans (Equiv.swap ⟨0, hn0⟩ i₀)) heq
      exact Equiv.ext fun j ↦ by simpa [f] using congrFun (congrArg DFunLike.coe htrans) j
  rw [card_basePerms n hn0] at hcard
  exact hyperplaneWeight_le_one_sub_inv_of_bad_add_redundant hn
    (le_trans hcard (Nat.le_add_right _ _))

/-- Case (2) of Theorem 1.2: if `∑ i, c i < 1`, then `w(h) ≤ 1 - 1 / n`. -/
theorem hyperplaneWeight_le_of_sum_lt_one {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ}
    (hsum : ∑ i : Fin n, c i < 1) : hyperplaneWeight c ≤ 1 - 1 / (n : ℝ) := by
  classical
  have hn0 : 0 < n := by omega
  have hex : ∀ π ∈ basePerms n hn0, ∃ r : Fin n, IsBad c (rotatePrefix π n r.1) := by
    intro π _
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
    obtain ⟨t₀, _, ht₀⟩ :=
      Finset.exists_max_image Finset.univ (fun t : Fin n ↦ prefixSum c π (t.1 + 1)) hne
    have hmax : ∀ k : ℕ, 1 ≤ k → k ≤ n → prefixSum c π k ≤ prefixSum c π (t₀.1 + 1) := by
      intro k hk1 hkn
      have h := ht₀ ⟨k - 1, by omega⟩ (Finset.mem_univ _)
      have hadd : k - 1 + 1 = k := by omega
      rwa [hadd] at h
    by_cases hlast : t₀.1 + 1 = n
    · refine ⟨⟨0, hn0⟩, ?_⟩
      rw [rotatePrefix_zero, isBad_iff]
      intro S hY
      have hScard1 : 1 ≤ S.card := Finset.Nonempty.card_pos hY.nonempty
      have hScardn : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hle := hmax S.card hScard1 hScardn
      rw [hlast, prefixSum_full, hY.prefixSum_card] at hle
      linarith
    · let r : Fin n := ⟨t₀.1 + 1, by omega⟩
      refine ⟨r, ?_⟩
      rw [isBad_iff]
      intro S hY
      have hScard1 : 1 ≤ S.card := Finset.Nonempty.card_pos hY.nonempty
      have hScardn : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hpS := hY.prefixSum_card
      by_cases hle : r.1 + S.card ≤ n
      · rw [prefixSum_rotatePrefix_le c π hn0 le_rfl hle] at hpS
        have hle' := hmax (r.1 + S.card) (by omega) hle
        dsimp [r] at hpS hle'
        linarith
      · have hgt : n < r.1 + S.card := not_le.mp hle
        rw [prefixSum_rotatePrefix_gt c π hn0 le_rfl r.2 hScardn hgt, prefixSum_full] at hpS
        have hle' := hmax (r.1 + S.card - n) (by omega) (by omega)
        dsimp [r] at hpS hle'
        linarith
  have hbad_card : (n - 1)! ≤ (badPerms c).card := by
    have hbad_eq : (badPerms c).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (IsBad c)).card := by
      congr 1; ext π; simp [mem_badPerms_iff]
    rw [hbad_eq, card_filter_perm_eq_sum_basePerms hn0 (IsBad c)]
    calc (n - 1)!
        = (basePerms n hn0).card := (card_basePerms n hn0).symm
      _ = ∑ _π ∈ basePerms n hn0, 1 := by simp
      _ ≤ ∑ π ∈ basePerms n hn0,
          ((Finset.univ : Finset (Fin n)).filter
            (fun r ↦ IsBad c (rotatePrefix π n r.1))).card := by
          refine Finset.sum_le_sum fun π hπ ↦ ?_
          rcases hex π hπ with ⟨r, hr⟩
          exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  exact hyperplaneWeight_le_one_sub_inv_of_bad_add_redundant hn
    (le_trans hbad_card (Nat.le_add_right _ _))

/-- Helper for Case (3): if `c (π 0) ∉ ℤ` and all subsequent entries in the `m`-prefix are
integral, then `prefixSum c π m` is not an integer. -/
private lemma prefixSum_not_int_of_first_nonint {n : ℕ} {c : Fin n → ℝ}
    {π : Equiv.Perm (Fin n)} {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (h0 : ¬ ∃ z : ℤ, c (π ⟨0, by omega⟩) = z)
    (hrest : ∀ k : ℕ, 1 ≤ k → (hk : k < m) → ∃ z : ℤ, c (π ⟨k, lt_of_lt_of_le hk hmn⟩) = z) :
    ¬ ∃ z : ℤ, prefixSum c π m = z := by
  have hsplit : prefixSum c π m = c (π ⟨0, by omega⟩) +
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < m),
        c (π j) := by
    rw [prefixSum_def]
    have hset : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < m) =
        insert ⟨0, by omega⟩
          ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert]
    simp
  have hrest_int : ∃ z : ℤ,
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < m),
        c (π j) = z := by
    refine exists_int_sum _ _ fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    exact hrest j.1 hj'.1 hj'.2
  rintro ⟨z, hz⟩
  rcases hrest_int with ⟨z', hz'⟩
  apply h0
  refine ⟨z - z', ?_⟩
  push_cast
  linarith

/-- Case (3) of Theorem 1.2: if some coefficient is not an integer, then `w(h) ≤ 1 - 1 / n`. -/
theorem hyperplaneWeight_le_of_exists_not_int {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ}
    {i₀ : Fin n} (hi₀ : ¬ ∃ z : ℤ, c i₀ = z) : hyperplaneWeight c ≤ 1 - 1 / (n : ℝ) := by
  classical
  have hn0 : 0 < n := by omega
  -- WLOG `i₀ = ⟨0, hn0⟩` by coordinate permutation invariance.
  suffices hzero : ∀ d : Fin n → ℝ, (¬ ∃ z : ℤ, d ⟨0, hn0⟩ = z) →
      hyperplaneWeight d ≤ 1 - 1 / (n : ℝ) by
    rw [← hyperplaneWeight_comp_perm c (Equiv.swap ⟨0, hn0⟩ i₀)]
    apply hzero
    simpa [Function.comp] using hi₀
  clear hi₀ i₀ c
  intro c h0_nonint
  -- Show every `π ∈ basePerms n hn0` has a cyclic rotation that is either bad or redundant.
  have hex : ∀ π ∈ basePerms n hn0,
      ∃ r : Fin n, IsBad c (rotatePrefix π n r.1) ∨ IsRedundant c (rotatePrefix π n r.1) := by
    intro π hπ
    have hπ0 : π ⟨0, hn0⟩ = ⟨0, hn0⟩ := mem_basePerms_iff.mp hπ
    -- Test whether some non-integral entry starts a purely-integral-interior segment of sum ≥ 1.
    by_cases hseg : ∃ (p : Fin n) (ℓ : ℕ) (hℓn : ℓ ≤ n), (¬ ∃ z : ℤ, c (π p) = z) ∧ 1 ≤ ℓ ∧
        (∀ k : ℕ, 1 ≤ k → (hk : k < ℓ) →
          ∃ z : ℤ, c ((rotatePrefix π n p.1) ⟨k, lt_of_lt_of_le hk hℓn⟩) = z) ∧
        1 ≤ prefixSum c (rotatePrefix π n p.1) ℓ
    · rcases hseg with ⟨p, ℓ, hℓn, hp_nonint, hℓ1, hrest, hsum_ge1⟩
      refine ⟨p, Or.inl ?_⟩
      rw [isBad_iff]
      intro S hY
      have hm1 : 1 ≤ S.card := Finset.Nonempty.card_pos hY.nonempty
      have hmn : S.card ≤ n := by simpa using Finset.card_le_univ S
      by_cases hmle : S.card ≤ ℓ
      · have hfirst : ¬ ∃ z : ℤ, c ((rotatePrefix π n p.1) ⟨0, hn0⟩) = z := by
          rw [rotatePrefix_apply_lt π hn0 le_rfl p.1 hn0]
          have hfin : (⟨(0 + p.1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn0) le_rfl⟩ : Fin n) = p :=
            Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt p.2])
          rwa [hfin]
        have hnotint := prefixSum_not_int_of_first_nonint hm1 hmn hfirst
          (fun k hk1 hkm ↦ hrest k hk1 (lt_of_lt_of_le hkm hmle))
        exact hnotint ⟨1, by simpa using hY.prefixSum_card⟩
      · have hℓlt : ℓ < S.card := not_le.mp hmle
        linarith [(yields_iff.mp hY).2.2 ℓ hℓ1 hℓlt]
    · push Not at hseg
      refine ⟨⟨0, hn0⟩, ?_⟩
      rw [rotatePrefix_zero]
      by_cases hbad : IsBad c π
      · exact Or.inl hbad
      · right
        rw [isBad_def] at hbad
        push Not at hbad
        rcases hbad with ⟨S, hY⟩
        have hm1 : 1 ≤ S.card := Finset.Nonempty.card_pos hY.nonempty
        have hmn : S.card ≤ n := by simpa using Finset.card_le_univ S
        -- `S` must contain another non-integral entry after position 0.
        let Q : Finset ℕ := (Finset.Ico 1 S.card).filter
          (fun q ↦ ∃ hq : q < n, ¬ ∃ z : ℤ, c (π ⟨q, hq⟩) = z)
        have hQne : Q.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hrest : ∀ k : ℕ, 1 ≤ k → (hk : k < S.card) →
              ∃ z : ℤ, c (π ⟨k, lt_of_lt_of_le hk hmn⟩) = z := by
            intro k hk1 hkm
            by_contra hni
            have hmem : k ∈ Q := Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨hk1, hkm⟩, ⟨lt_of_lt_of_le hkm hmn, hni⟩⟩
            rw [hemp] at hmem
            simp at hmem
          have hfirst : ¬ ∃ z : ℤ, c (π ⟨0, hn0⟩) = z := by rwa [hπ0]
          exact prefixSum_not_int_of_first_nonint hm1 hmn hfirst hrest
            ⟨1, by simpa using hY.prefixSum_card⟩
        let q : ℕ := Q.max' hQne
        have hq_mem : q ∈ Q := Finset.max'_mem Q hQne
        have hq_ico : 1 ≤ q ∧ q < S.card := Finset.mem_Ico.mp (Finset.mem_filter.mp hq_mem).1
        have hqn : q < n := lt_of_lt_of_le hq_ico.2 hmn
        have hq_nonint : ∀ z : ℤ, c (π ⟨q, hqn⟩) ≠ z :=
          fun z hz ↦ (Finset.mem_filter.mp hq_mem).2.2 ⟨z, hz⟩
        have hℓn : S.card - q ≤ n := by omega
        have hq_tail_int : ∀ k : ℕ, 1 ≤ k → (hk : k < S.card - q) →
            ∃ z : ℤ, c ((rotatePrefix π n q) ⟨k, lt_of_lt_of_le hk hℓn⟩) = z := by
          intro k hk1 hklt
          have hqk_lt : q + k < S.card := by omega
          have hrot_eq : (rotatePrefix π n q) ⟨k, lt_of_lt_of_le hklt hℓn⟩ =
              π ⟨q + k, lt_of_lt_of_le hqk_lt hmn⟩ := by
            rw [rotatePrefix_apply_lt π hn0 le_rfl q (lt_of_lt_of_le hklt hℓn)]
            refine congrArg π (Fin.ext ?_)
            dsimp
            rw [Nat.add_comm, Nat.mod_eq_of_lt (lt_of_lt_of_le hqk_lt hmn)]
          rw [hrot_eq]
          by_contra hni
          have hmem : q + k ∈ Q := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, hqk_lt⟩, ⟨lt_of_lt_of_le hqk_lt hmn, hni⟩⟩
          have hle := Finset.le_max' Q (q + k) hmem
          omega
        have htail_lt : prefixSum c (rotatePrefix π n q) (S.card - q) < 1 :=
          hseg ⟨q, hqn⟩ (S.card - q) hℓn hq_nonint (by omega) hq_tail_int
        have htail_eq : prefixSum c (rotatePrefix π n q) (S.card - q) =
            prefixSum c π S.card - prefixSum c π q := by
          rw [prefixSum_rotatePrefix_le c π hn0 le_rfl (by omega)]
          have hadd : q + (S.card - q) = S.card := by omega
          rw [hadd]
        rw [htail_eq] at htail_lt
        obtain ⟨t₀, ht₀1, ht₀lt, hYt₀⟩ :=
          exists_rotatePrefix_yields_of_tail_lt_one hY hq_ico.1 hq_ico.2 htail_lt
        rw [isRedundant_def]
        refine ⟨⟨S, hY⟩, ?_⟩
        intro hgood
        rcases (isGood_def c π ▸ hgood) with ⟨S', hS', hmax⟩
        have hSeq : S' = S := yields_unique hS' hY
        subst hSeq
        have ht0' : 0 < S'.card := by omega
        have hle0 := hmax t₀ ht₀lt hYt₀ hn0
        rw [hπ0, rotatePrefix_apply_lt π ht0' hmn t₀ (j := ⟨0, hn0⟩) ht0'] at hle0
        have hfin : (⟨(0 + t₀) % S'.card, lt_of_lt_of_le (Nat.mod_lt _ ht0') hmn⟩ : Fin n) =
            ⟨t₀, lt_of_lt_of_le ht₀lt hmn⟩ :=
          Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt ht₀lt])
        rw [hfin] at hle0
        have heq0 : π ⟨t₀, lt_of_lt_of_le ht₀lt hmn⟩ = π ⟨0, hn0⟩ := by
          rw [hπ0]
          exact Fin.ext (Nat.eq_zero_of_le_zero hle0)
        have hval := congrArg Fin.val (π.injective heq0)
        dsimp at hval
        omega
  have hbr_card : (n - 1)! ≤ (badPerms c).card + (redundantPerms c).card := by
    have hdisj : Disjoint (badPerms c) (redundantPerms c) := by
      rw [Finset.disjoint_left]
      intro π hb hr
      exact (mem_redundantPerms_iff.mp hr).not_isBad (mem_badPerms_iff.mp hb)
    have hunion : badPerms c ∪ redundantPerms c =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π ↦ IsBad c π ∨ IsRedundant c π) := by
      ext π
      simp [mem_badPerms_iff, mem_redundantPerms_iff]
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      card_filter_perm_eq_sum_basePerms hn0 (fun π ↦ IsBad c π ∨ IsRedundant c π)]
    calc (n - 1)!
        = (basePerms n hn0).card := (card_basePerms n hn0).symm
      _ = ∑ _π ∈ basePerms n hn0, 1 := by simp
      _ ≤ ∑ π ∈ basePerms n hn0,
          ((Finset.univ : Finset (Fin n)).filter
            (fun r ↦ IsBad c (rotatePrefix π n r.1) ∨
              IsRedundant c (rotatePrefix π n r.1))).card := by
          refine Finset.sum_le_sum fun π hπ ↦ ?_
          rcases hex π hπ with ⟨r, hr⟩
          exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  exact hyperplaneWeight_le_one_sub_inv_of_bad_add_redundant hn hbr_card

/-! ### Theorem 1.2 (`thm:main`) and Tightness Remark -/

/-- **Theorem 1.2 (`thm:main`)**: Let `h = {x | c ⬝ᵥ x = 1}` be an origin-avoiding affine
hyperplane in `ℝⁿ` (`n ≥ 1`). If `IsWeightOneCoeff c` holds, then `hyperplaneWeight c = 1`;
otherwise `hyperplaneWeight c ≤ 1 - 1 / n`. -/
theorem weight_stability_main {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) :
    (IsWeightOneCoeff c → hyperplaneWeight c = 1) ∧
    (¬ IsWeightOneCoeff c → hyperplaneWeight c ≤ 1 - 1 / (n : ℝ)) := by
  refine ⟨hyperplaneWeight_eq_one_of_isWeightOneCoeff, ?_⟩
  intro hnot
  rw [isWeightOneCoeff_iff] at hnot
  by_cases h1 : ∀ i, c i ≤ 1
  · by_cases h2 : 1 ≤ ∑ i : Fin n, c i
    · have h3 : ¬ ∀ i, ∃ z : ℤ, c i = z := fun h3 ↦ hnot ⟨h1, h2, h3⟩
      push Not at h3
      rcases h3 with ⟨i₀, hi₀⟩
      exact hyperplaneWeight_le_of_exists_not_int hn (fun ⟨z, hz⟩ ↦ hi₀ z hz)
    · push Not at h2
      exact hyperplaneWeight_le_of_sum_lt_one hn h2
  · push Not at h1
    rcases h1 with ⟨i₀, hi₀⟩
    exact hyperplaneWeight_le_of_exists_gt_one hn hi₀

/-- Exact characterization of weight-`1` normal vectors for `n ≥ 1` (Theorem 1.2). -/
theorem hyperplaneWeight_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) :
    hyperplaneWeight c = 1 ↔ IsWeightOneCoeff c := by
  constructor
  · intro heq
    by_contra hnot
    have hle := (weight_stability_main hn c).2 hnot
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  · exact (weight_stability_main hn c).1

/-- Geometric form of Theorem 1.2 (`thm:main`) for origin-avoiding affine hyperplanes
`H : AffineSubspace ℝ (Fin n → ℝ)`. -/
theorem weight_stability_main_affine {n : ℕ} (hn : 1 ≤ n)
    {H : AffineSubspace ℝ (Fin n → ℝ)} (hH : IsOriginAvoidingHyperplane H) :
    ((∃ c : Fin n → ℝ, H = affineHyperplaneOfVec c ∧ IsWeightOneCoeff c) →
      setWeight n (H : Set (Fin n → ℝ)) = 1) ∧
    ((¬ ∃ c : Fin n → ℝ, H = affineHyperplaneOfVec c ∧ IsWeightOneCoeff c) →
      setWeight n (H : Set (Fin n → ℝ)) ≤ 1 - 1 / (n : ℝ)) := by
  rcases (existsUnique_vec_of_isOriginAvoidingHyperplane hH).exists with ⟨c, _, rfl⟩
  rw [← hyperplaneWeight_eq_setWeight_affine]
  refine ⟨?_, ?_⟩
  · rintro ⟨c', hEq, hc'⟩
    have hEq' : hyperplaneWeight c = hyperplaneWeight c' := by
      rw [hyperplaneWeight_eq_setWeight_affine, hyperplaneWeight_eq_setWeight_affine, hEq]
    rw [hEq']
    exact hyperplaneWeight_eq_one_of_isWeightOneCoeff hc'
  · intro hnot
    have hnotc : ¬ IsWeightOneCoeff c := fun hc ↦ hnot ⟨c, rfl, hc⟩
    exact (weight_stability_main hn c).2 hnotc

/-- Geometric weight-`1` characterization for origin-avoiding affine hyperplanes. -/
theorem setWeight_eq_one_iff_affine {n : ℕ} (hn : 1 ≤ n)
    {H : AffineSubspace ℝ (Fin n → ℝ)} (hH : IsOriginAvoidingHyperplane H) :
    setWeight n (H : Set (Fin n → ℝ)) = 1 ↔
      ∃ c : Fin n → ℝ, H = affineHyperplaneOfVec c ∧ IsWeightOneCoeff c := by
  constructor
  · intro heq
    by_contra hnot
    have hle := (weight_stability_main_affine hn hH).2 hnot
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  · exact (weight_stability_main_affine hn hH).1

/-- Tightness remark following Theorem 1.2 (Section 1.2): for any `n ≥ 1` and any
`α ∉ {-(n - 2), ..., 0, 1}`, the hyperplane `α x₁ + ∑_{i ≥ 2} xᵢ = 1` has weight `1 - 1 / n`. -/
theorem hyperplaneWeight_tight_example {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (hα : ∀ m : ℤ, 2 - (n : ℤ) ≤ m → m ≤ 1 → α ≠ (m : ℝ)) :
    hyperplaneWeight (fun i : Fin n ↦ if i.1 = 0 then α else 1) = 1 - 1 / (n : ℝ) := by
  classical
  have hn0 : 0 < n := by omega
  let c : Fin n → ℝ := fun i ↦ if i.1 = 0 then α else 1
  change hyperplaneWeight c = 1 - 1 / (n : ℝ)
  rw [hyperplaneWeight_eq_sum]
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ ∑ i ∈ S, c i = 1) =
      (Finset.univ.erase ⟨0, hn0⟩).image (fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
    constructor
    · intro hsum
      by_cases h0 : (⟨0, hn0⟩ : Fin n) ∈ S
      · exfalso
        have hsplit : ∑ i ∈ S, c i = c ⟨0, hn0⟩ + ∑ i ∈ S.erase ⟨0, hn0⟩, c i := by
          rw [← Finset.add_sum_erase S c h0]
        have hrest : ∑ i ∈ S.erase ⟨0, hn0⟩, c i = ((S.erase ⟨0, hn0⟩).card : ℝ) := by
          have hall1 : ∀ i ∈ S.erase ⟨0, hn0⟩, c i = 1 := by
            intro i hi
            have hne : i ≠ ⟨0, hn0⟩ := (Finset.mem_erase.mp hi).1
            have hne' : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            simp [c, hne']
          rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc0 : c ⟨0, hn0⟩ = α := by simp [c]
        rw [hsplit, hc0, hrest] at hsum
        have hkle : (S.erase ⟨0, hn0⟩).card ≤ n - 1 := by
          have hsub : S.erase ⟨0, hn0⟩ ⊆ Finset.univ.erase ⟨0, hn0⟩ :=
            Finset.erase_subset_erase _ (Finset.subset_univ _)
          have hle := Finset.card_le_card hsub
          simpa using hle
        let m : ℤ := 1 - ((S.erase ⟨0, hn0⟩).card : ℤ)
        have hm_lo : 2 - (n : ℤ) ≤ m := by dsimp [m]; omega
        have hm_hi : m ≤ 1 := by dsimp [m]; omega
        have hα_eq : α = (m : ℝ) := by dsimp [m]; push_cast; linarith
        exact hα m hm_lo hm_hi hα_eq
      · have hall1 : ∀ i ∈ S, c i = 1 := by
          intro i hi
          have hne : i.1 ≠ 0 := fun h ↦ h0 (by
            have hi0 : i = ⟨0, hn0⟩ := Fin.ext h
            rwa [← hi0])
          simp [c, hne]
        rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
        have hcard1 : S.card = 1 := by exact_mod_cast hsum
        rcases Finset.card_eq_one.mp hcard1 with ⟨i, rfl⟩
        refine ⟨i, ⟨?_, trivial⟩, rfl⟩
        intro hi0
        exact h0 (by simp [hi0])
    · rintro ⟨i, ⟨hi0, _⟩, rfl⟩
      have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [c, hne]
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn0⟩,
      pointWeight n ({i} : Finset (Fin n)) = (n : ℝ)⁻¹ := by
    intro i _
    rw [pointWeight_of_nonempty (Finset.singleton_nonempty i)]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  field_simp

/-! ### Corollary 1.3 (`cor:countweight1`): Enumeration of Weight-1 Hyperplanes -/

/-- Gap sequence `f(ℓ) - (f(ℓ - 1) + 1)` (with `f(-1) = -1`) for a strictly increasing function
`f : Fin n → ℕ`. -/
private def monoGap {n : ℕ} (f : Fin n → ℕ) (ℓ : Fin n) : ℕ :=
  f ℓ - if h : 0 < ℓ.1 then f ⟨ℓ.1 - 1, by omega⟩ + 1 else 0

private lemma sum_monoGap_add_one {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∀ k : ℕ, (hk : k < n) →
      ∑ ℓ ∈ (Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 ≤ k), (monoGap f ℓ + 1) =
        f ⟨k, hk⟩ + 1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun ℓ : Fin n ↦ ℓ.1 ≤ 0) = {⟨0, hk⟩} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
    simp [monoGap]
  | succ k ih =>
    intro hk
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun ℓ : Fin n ↦ ℓ.1 ≤ k + 1) =
        insert ⟨k + 1, hk⟩
          ((Finset.univ : Finset (Fin n)).filter (fun ℓ : Fin n ↦ ℓ.1 ≤ k)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp), ih (by omega)]
    have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ :=
      hf (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    have hgap : monoGap f ⟨k + 1, hk⟩ = f ⟨k + 1, hk⟩ - (f ⟨k, by omega⟩ + 1) := by
      simp [monoGap]
    rw [hgap]
    omega

/-- Forward map `φ` of Corollary 1.3 (`cor:countweight1`), mapping a sign sequence
`b ∈ {-1, +1}^{2n - 1}` (encoded as `Fin (2 * n - 1) → Bool`) with exactly `n` `true` entries to
the integer vector `c_ℓ = ∑_{j = i_{ℓ-1} + 1}^{i_ℓ} b_j`. -/
private def signSeqToIntVec {n : ℕ}
    (b : {b : Fin (2 * n - 1) → Bool //
      ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b j = true)).card = n})
    (ℓ : Fin n) : ℤ :=
  let S := (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b.1 j = true)
  let emb : Fin n ↪o Fin (2 * n - 1) := S.orderEmbOfFin b.2
  let lo : ℕ := if h : 0 < ℓ.1 then (emb ⟨ℓ.1 - 1, by omega⟩).1 + 1 else 0
  ∑ j ∈ (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ lo ≤ j.1 ∧ j.1 ≤ (emb ℓ).1),
    if b.1 j then (1 : ℤ) else -1

private lemma signSeqToIntVec_eq {n : ℕ}
    (b : {b : Fin (2 * n - 1) → Bool //
      ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b j = true)).card = n})
    (ℓ : Fin n) :
    signSeqToIntVec b ℓ =
      1 - (monoGap (fun k : Fin n ↦
        (((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b.1 j = true)).orderEmbOfFin
          b.2 k).1) ℓ : ℤ) := by
  dsimp only [signSeqToIntVec, monoGap]
  set S := (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b.1 j = true)
  set emb : Fin n ↪o Fin (2 * n - 1) := S.orderEmbOfFin b.2
  set lo : ℕ := if h : 0 < ℓ.1 then (emb ⟨ℓ.1 - 1, by omega⟩).1 + 1 else 0
  set I : Finset (Fin (2 * n - 1)) :=
    Finset.univ.filter (fun j ↦ lo ≤ j.1 ∧ j.1 ≤ (emb ℓ).1)
  have hlo_le : lo ≤ (emb ℓ).1 := by
    dsimp [lo]
    split_ifs with hpos
    · have hlt : emb ⟨ℓ.1 - 1, by omega⟩ < emb ℓ :=
        emb.strictMono (show (⟨ℓ.1 - 1, by omega⟩ : Fin n) < ℓ from Nat.sub_lt hpos zero_lt_one)
      exact Nat.succ_le_of_lt hlt
    · exact Nat.zero_le _
  have hemb_mem_I : emb ℓ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_le, le_rfl⟩
  have hemb_true : b.1 (emb ℓ) = true :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S b.2 ℓ)).2
  rw [← Finset.add_sum_erase I _ hemb_mem_I]
  simp only [hemb_true, ↓reduceIte]
  have hall_false : ∀ j ∈ I.erase (emb ℓ), (if b.1 j then (1 : ℤ) else -1) = -1 := by
    intro j hj
    have hj_ne : j ≠ emb ℓ := (Finset.mem_erase.mp hj).1
    have hj_I := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    have hj_lt : j < emb ℓ := lt_of_le_of_ne hj_I.2 hj_ne
    have hbf : b.1 j = false := by
      cases hbj : b.1 j with
      | false => rfl
      | true =>
        exfalso
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩
        have hrange : j ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hjS
        rcases hrange with ⟨k, rfl⟩
        have hklt : k < ℓ := emb.strictMono.lt_iff_lt.mp hj_lt
        have hpos : 0 < ℓ.1 := by omega
        have hkle : k ≤ ⟨ℓ.1 - 1, by omega⟩ := by
          change k.1 ≤ ℓ.1 - 1; omega
        have hemble : emb k ≤ emb ⟨ℓ.1 - 1, by omega⟩ := emb.monotone hkle
        have hlo_eq : lo = (emb ⟨ℓ.1 - 1, by omega⟩).1 + 1 := by simp [lo, hpos]
        have : (emb k).1 < lo := by rw [hlo_eq]; exact Nat.lt_succ_of_le hemble
        exact not_le.mpr this hj_I.1
    simp [hbf]
  rw [Finset.sum_congr rfl hall_false, Finset.sum_const, nsmul_eq_mul]
  have hcard : (I.erase (emb ℓ)).card = (emb ℓ).1 - lo := by
    rw [← Finset.card_range ((emb ℓ).1 - lo)]
    refine Finset.card_bij (fun j _ ↦ j.1 - lo) ?_ ?_ ?_
    · intro j hj
      have hj_ne : j ≠ emb ℓ := (Finset.mem_erase.mp hj).1
      have hj_I := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hj_lt : j.1 < (emb ℓ).1 := lt_of_le_of_ne hj_I.2 (fun h ↦ hj_ne (Fin.ext h))
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁).2).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₂).2).2.1
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      have hlt : lo + m < 2 * n - 1 := lt_trans (by omega : lo + m < (emb ℓ).1) (emb ℓ).2
      refine ⟨⟨lo + m, hlt⟩, ?_, by dsimp; omega⟩
      rw [Finset.mem_erase]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
  rw [hcard]
  ring

/-- Cumulative position of the `ℓ`-th `+1` in the inverse map `φ⁻¹` of Corollary 1.3. -/
private def intVecPosNat {n : ℕ} (c : Fin n → ℤ) (ℓ : Fin n) : ℕ :=
  (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k ↦ k.1 ≤ ℓ.1),
    ((1 - c k).toNat + 1)) - 1

private lemma intVecPosSum_pos {n : ℕ} (c : Fin n → ℤ) (ℓ : Fin n) :
    1 ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k ↦ k.1 ≤ ℓ.1),
      ((1 - c k).toNat + 1) := by
  have hmem : ℓ ∈ (Finset.univ : Finset (Fin n)).filter (fun k : Fin n ↦ k.1 ≤ ℓ.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hle := Finset.single_le_sum (f := fun k ↦ (1 - c k).toNat + 1)
    (fun _ _ ↦ Nat.zero_le _) hmem
  omega

private lemma intVecPosNat_lt {n : ℕ} (hn : 1 ≤ n)
    {c : Fin n → ℤ} (hle1 : ∀ i, c i ≤ 1) (hsum : 1 ≤ ∑ i : Fin n, c i) (ℓ : Fin n) :
    intVecPosNat c ℓ < 2 * n - 1 := by
  have hd_cast : ∀ k : Fin n, (((1 - c k).toNat : ℕ) : ℤ) = 1 - c k :=
    fun k ↦ Int.toNat_of_nonneg (by linarith [hle1 k])
  have hd_sum_le : ∑ k : Fin n, (1 - c k).toNat ≤ n - 1 := by
    have hZ : ((∑ k : Fin n, (1 - c k).toNat : ℕ) : ℤ) = (n : ℤ) - ∑ k : Fin n, c k := by
      rw [Nat.cast_sum]
      simp_rw [hd_cast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega
  have h1 := intVecPosSum_pos c ℓ
  have h2 : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k ↦ k.1 ≤ ℓ.1),
      ((1 - c k).toNat + 1) ≤ ∑ k : Fin n, ((1 - c k).toNat + 1) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have h3 : ∑ k : Fin n, ((1 - c k).toNat + 1) = (∑ k : Fin n, (1 - c k).toNat) + n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  dsimp [intVecPosNat]
  omega

private lemma intVecPosNat_strictMono {n : ℕ} (c : Fin n → ℤ) :
    StrictMono (intVecPosNat c) := by
  intro ℓ₁ ℓ₂ hlt
  let A := (Finset.univ : Finset (Fin n)).filter (fun k : Fin n ↦ k.1 ≤ ℓ₁.1)
  let B := (Finset.univ : Finset (Fin n)).filter (fun k : Fin n ↦ k.1 ≤ ℓ₂.1)
  have hsub : insert ℓ₂ A ⊆ B := Finset.insert_subset
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Finset.mem_filter.mp hk).2 (le_of_lt hlt)⟩)
  have hnotmem : ℓ₂ ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_le.mpr hlt
  have hsum_le : ∑ k ∈ insert ℓ₂ A, ((1 - c k).toNat + 1) ≤
      ∑ k ∈ B, ((1 - c k).toNat + 1) :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hnotmem] at hsum_le
  have h1 : 1 ≤ ∑ k ∈ A, ((1 - c k).toNat + 1) := intVecPosSum_pos c ℓ₁
  change (∑ k ∈ A, ((1 - c k).toNat + 1)) - 1 < (∑ k ∈ B, ((1 - c k).toNat + 1)) - 1
  omega

/-- Bijection `φ` from Corollary 1.3 (`cor:countweight1`, Section 1.2) between sign sequences in
`{-1, +1}^{2n - 1}` with `n` `+1`s and integer weight-`1` coefficient vectors. -/
def weightOneSignSeqEquiv {n : ℕ} (hn : 1 ≤ n) :
    {b : Fin (2 * n - 1) → Bool //
      ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b j = true)).card = n} ≃
    {c : Fin n → ℤ // (∀ i, c i ≤ 1) ∧ 1 ≤ ∑ i : Fin n, c i} where
  toFun b :=
    ⟨signSeqToIntVec b, by
      set S := (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b.1 j = true)
      set emb : Fin n ↪o Fin (2 * n - 1) := S.orderEmbOfFin b.2
      let f : Fin n → ℕ := fun k ↦ (emb k).1
      have hf_mono : StrictMono f := fun a b hab ↦ emb.strictMono hab
      refine ⟨?_, ?_⟩
      · intro ℓ
        rw [signSeqToIntVec_eq]
        omega
      · have hsum_gap : ∑ ℓ : Fin n, (monoGap f ℓ + 1) = f ⟨n - 1, by omega⟩ + 1 := by
          have h := sum_monoGap_add_one hf_mono (n - 1) (by omega)
          have hall : (Finset.univ : Finset (Fin n)).filter (fun ℓ : Fin n ↦ ℓ.1 ≤ n - 1) =
              Finset.univ := by ext ℓ; simp; omega
          rwa [hall] at h
        have hlt_top : f ⟨n - 1, by omega⟩ + 1 ≤ 2 * n - 1 := (emb ⟨n - 1, by omega⟩).2
        have hgap_le : ∑ ℓ : Fin n, monoGap f ℓ ≤ n - 1 := by
          have hadd : ∑ ℓ : Fin n, (monoGap f ℓ + 1) = (∑ ℓ : Fin n, monoGap f ℓ) + n := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
          omega
        have hsum_c : ∑ ℓ : Fin n, signSeqToIntVec b ℓ =
            (n : ℤ) - ((∑ ℓ : Fin n, monoGap f ℓ : ℕ) : ℤ) := by
          have hrew : ∀ ℓ : Fin n, signSeqToIntVec b ℓ = 1 - (monoGap f ℓ : ℤ) :=
            fun ℓ ↦ signSeqToIntVec_eq b ℓ
          simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]
        rw [hsum_c]
        omega⟩
  invFun c :=
    let posFin : Fin n → Fin (2 * n - 1) :=
      fun ℓ ↦ ⟨intVecPosNat c.1 ℓ, intVecPosNat_lt hn c.2.1 c.2.2 ℓ⟩
    have hpos_mono : StrictMono posFin := fun _ _ hlt ↦ intVecPosNat_strictMono c.1 hlt
    let b : Fin (2 * n - 1) → Bool := fun j ↦ decide (∃ ℓ : Fin n, posFin ℓ = j)
    ⟨b, by
      have hfilt : (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b j = true) =
          Finset.univ.image posFin := by ext j; simp [b]
      rw [hfilt, Finset.card_image_of_injective _ hpos_mono.injective, Finset.card_univ,
        Fintype.card_fin]⟩
  left_inv b := by
    apply Subtype.ext
    funext j
    set S := (Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b.1 j = true)
    set emb : Fin n ↪o Fin (2 * n - 1) := S.orderEmbOfFin b.2
    let f : Fin n → ℕ := fun k ↦ (emb k).1
    have hf_mono : StrictMono f := fun x y hxy ↦ emb.strictMono hxy
    have hd_eq : ∀ k : Fin n, (1 - signSeqToIntVec b k).toNat = monoGap f k := by
      intro k
      rw [signSeqToIntVec_eq]
      change (1 - (1 - (monoGap f k : ℤ))).toNat = monoGap f k
      simp
    have hpos_eq : ∀ ℓ : Fin n, intVecPosNat (signSeqToIntVec b) ℓ = (emb ℓ).1 := by
      intro ℓ
      dsimp only [intVecPosNat]
      simp_rw [hd_eq]
      rw [sum_monoGap_add_one hf_mono ℓ.1 ℓ.2]
      exact Nat.add_sub_cancel _ 1
    dsimp only
    cases hbj : b.1 j with
    | true =>
      rw [decide_eq_true_iff]
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩
      have hrange : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hjS
      rcases hrange with ⟨ℓ, rfl⟩
      exact ⟨ℓ, Fin.ext (hpos_eq ℓ)⟩
    | false =>
      rw [decide_eq_false_iff_not]
      rintro ⟨ℓ, hℓ⟩
      have heq : emb ℓ = j := Fin.ext ((hpos_eq ℓ).symm.trans (congrArg Fin.val hℓ))
      have htrue : b.1 j = true := by
        rw [← heq]
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S b.2 ℓ)).2
      rw [hbj] at htrue
      exact Bool.false_ne_true htrue
  right_inv c := by
    apply Subtype.ext
    funext ℓ
    let posFin : Fin n → Fin (2 * n - 1) :=
      fun k ↦ ⟨intVecPosNat c.1 k, intVecPosNat_lt hn c.2.1 c.2.2 k⟩
    have hpos_mono : StrictMono posFin := fun _ _ hlt ↦ intVecPosNat_strictMono c.1 hlt
    dsimp only
    rw [signSeqToIntVec_eq]
    have hcard_eq : ((Finset.univ : Finset (Fin (2 * n - 1))).filter
        (fun j ↦ decide (∃ m : Fin n, posFin m = j) = true)).card = n := by
      have hfilt : (Finset.univ : Finset (Fin (2 * n - 1))).filter
          (fun j ↦ decide (∃ m : Fin n, posFin m = j) = true) = Finset.univ.image posFin := by
        ext j; simp
      rw [hfilt, Finset.card_image_of_injective _ hpos_mono.injective, Finset.card_univ,
        Fintype.card_fin]
    have hfun := Finset.orderEmbOfFin_unique (h := hcard_eq) (f := posFin) (fun k ↦ by simp)
      hpos_mono
    have hemb : ∀ k : Fin n,
        (((Finset.univ : Finset (Fin (2 * n - 1))).filter
          (fun j ↦ decide (∃ m : Fin n, posFin m = j) = true)).orderEmbOfFin
          hcard_eq k).1 = intVecPosNat c.1 k :=
      fun k ↦ congrArg Fin.val (congrFun hfun k).symm
    have hgap_eq : monoGap (fun k : Fin n ↦
        (((Finset.univ : Finset (Fin (2 * n - 1))).filter
          (fun j ↦ decide (∃ m : Fin n, posFin m = j) = true)).orderEmbOfFin
          hcard_eq k).1) ℓ = (1 - c.1 ℓ).toNat := by
      dsimp only [monoGap]
      simp_rw [hemb]
      split_ifs with hpos
      · have hfilt : (Finset.univ : Finset (Fin n)).filter (fun m : Fin n ↦ m.1 ≤ ℓ.1) =
            insert ℓ ((Finset.univ : Finset (Fin n)).filter (fun m : Fin n ↦ m.1 ≤ ℓ.1 - 1)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : ℓ ∉ (Finset.univ : Finset (Fin n)).filter
            (fun m : Fin n ↦ m.1 ≤ ℓ.1 - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hstep : intVecPosNat c.1 ℓ + 1 =
            (intVecPosNat c.1 ⟨ℓ.1 - 1, by omega⟩ + 1) + ((1 - c.1 ℓ).toNat + 1) := by
          have h1 := intVecPosSum_pos c.1 ℓ
          have h2 := intVecPosSum_pos c.1 ⟨ℓ.1 - 1, by omega⟩
          dsimp only [intVecPosNat]
          rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, hfilt, Finset.sum_insert hnotmem]
          ring
        omega
      · have h0 : ℓ.1 = 0 := by omega
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun m : Fin n ↦ m.1 ≤ ℓ.1) = {ℓ} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        dsimp only [intVecPosNat]
        rw [hfilt, Finset.sum_singleton]
        omega
    rw [hgap_eq]
    have hd_cast : (((1 - c.1 ℓ).toNat : ℕ) : ℤ) = 1 - c.1 ℓ :=
      Int.toNat_of_nonneg (by linarith [c.2.1 ℓ])
    rw [hd_cast]
    ring

/-- **Corollary 1.3 (`cor:countweight1`, vector form)**: for `n ≥ 1`, the number of coefficient
vectors `c : Fin n → ℝ` defining a weight-`1` hyperplane is `C(2n - 1, n)`. -/
theorem card_weightOne_vecs {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : Fin n → ℝ // hyperplaneWeight c = 1} = (2 * n - 1).choose n := by
  classical
  let e₁ : {c : Fin n → ℝ // hyperplaneWeight c = 1} ≃
      {c : Fin n → ℤ // (∀ i, c i ≤ 1) ∧ 1 ≤ ∑ i : Fin n, c i} :=
    { toFun := fun c ↦
        have hc : IsWeightOneCoeff c.1 := (hyperplaneWeight_eq_one_iff hn c.1).mp c.2
        let z : Fin n → ℤ := fun i ↦ (hc.2.2 i).choose
        have hz : ∀ i, c.1 i = (z i : ℝ) := fun i ↦ (hc.2.2 i).choose_spec
        ⟨z, ⟨fun i ↦ by
            have hle : (z i : ℝ) ≤ 1 := hz i ▸ hc.1 i
            exact_mod_cast hle,
          by
            have hsum : (1 : ℝ) ≤ ∑ i : Fin n, (z i : ℝ) := by
              simpa [hz] using hc.2.1
            exact_mod_cast hsum⟩⟩
      invFun := fun z ↦
        ⟨fun i ↦ (z.1 i : ℝ),
          hyperplaneWeight_eq_one_of_isWeightOneCoeff
            ⟨fun i ↦ by dsimp only; exact_mod_cast z.2.1 i,
             by dsimp only; rw [← Int.cast_sum]; exact_mod_cast z.2.2,
             fun i ↦ ⟨z.1 i, rfl⟩⟩⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        funext i
        exact ((hyperplaneWeight_eq_one_iff hn c.1).mp c.2 |>.2.2 i).choose_spec.symm
      right_inv := fun z ↦ by
        apply Subtype.ext
        funext i
        have h := ((hyperplaneWeight_eq_one_iff hn (fun j ↦ (z.1 j : ℝ))).mp
          (hyperplaneWeight_eq_one_of_isWeightOneCoeff
            ⟨fun j ↦ by dsimp only; exact_mod_cast z.2.1 j,
             by dsimp only; rw [← Int.cast_sum]; exact_mod_cast z.2.2,
             fun j ↦ ⟨z.1 j, rfl⟩⟩) |>.2.2 i).choose_spec
        exact Int.cast_injective h.symm }
  let e₂ : {b : Fin (2 * n - 1) → Bool //
      ((Finset.univ : Finset (Fin (2 * n - 1))).filter (fun j ↦ b j = true)).card = n} ≃
      {S : Finset (Fin (2 * n - 1)) //
        S ∈ (Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n} :=
    { toFun := fun b ↦
        ⟨Finset.univ.filter (fun j ↦ b.1 j = true),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, b.2⟩⟩
      invFun := fun S ↦
        ⟨fun j ↦ decide (j ∈ S.1), by
          have hfilt : (Finset.univ : Finset (Fin (2 * n - 1))).filter
              (fun j ↦ decide (j ∈ S.1) = true) = S.1 := by ext j; simp
          rw [hfilt]
          exact (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun b ↦ by
        apply Subtype.ext; funext j; cases h : b.1 j <;> simp [h]
      right_inv := fun S ↦ by
        apply Subtype.ext; ext j; simp }
  calc Nat.card {c : Fin n → ℝ // hyperplaneWeight c = 1}
      = Nat.card {S : Finset (Fin (2 * n - 1)) //
          S ∈ (Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n} :=
        Nat.card_congr (e₁.trans ((weightOneSignSeqEquiv hn).symm.trans e₂))
    _ = ((Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = (2 * n - 1).choose n := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Corollary 1.3 (`cor:countweight1`, geometric form)**: for `n ≥ 1`, the number of weight-`1`
origin-avoiding affine hyperplanes in `ℝⁿ` is `C(2n - 1, n)`. -/
theorem card_weightOne_hyperplanes {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {H : AffineSubspace ℝ (Fin n → ℝ) //
      IsOriginAvoidingHyperplane H ∧ setWeight n (H : Set (Fin n → ℝ)) = 1} =
      (2 * n - 1).choose n := by
  classical
  let e : {H : AffineSubspace ℝ (Fin n → ℝ) //
      IsOriginAvoidingHyperplane H ∧ setWeight n (H : Set (Fin n → ℝ)) = 1} ≃
      {c : Fin n → ℝ // hyperplaneWeight c = 1} :=
    { toFun := fun H ↦
        let hex := (existsUnique_vec_of_isOriginAvoidingHyperplane H.2.1).exists
        ⟨hex.choose, by
          rw [hyperplaneWeight_eq_setWeight_affine, ← hex.choose_spec.2]
          exact H.2.2⟩
      invFun := fun c ↦
        have hc : IsWeightOneCoeff c.1 := (hyperplaneWeight_eq_one_iff hn c.1).mp c.2
        ⟨affineHyperplaneOfVec c.1,
          isOriginAvoidingHyperplane_affineHyperplaneOfVec hc.ne_zero,
          by rw [← hyperplaneWeight_eq_setWeight_affine]; exact c.2⟩
      left_inv := fun H ↦ by
        apply Subtype.ext
        exact (existsUnique_vec_of_isOriginAvoidingHyperplane H.2.1).exists.choose_spec.2.symm
      right_inv := fun c ↦ by
        apply Subtype.ext
        have hc : IsWeightOneCoeff c.1 := (hyperplaneWeight_eq_one_iff hn c.1).mp c.2
        have hH := isOriginAvoidingHyperplane_affineHyperplaneOfVec hc.ne_zero
        have hspec := (existsUnique_vec_of_isOriginAvoidingHyperplane hH).exists.choose_spec
        exact (affineHyperplaneOfVec_injective hc.ne_zero hspec.2).symm }
  rw [Nat.card_congr e, card_weightOne_vecs hn]

end

end Papers.arxiv_2306_07574
