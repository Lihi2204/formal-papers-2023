module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Valjakas Djaljapayan, Yen-Chi
   Roger Lin, Wei-Hsuan Yu, "Stability for hyperplane covers", arXiv:2306.07574,
   https://arxiv.org/abs/2306.07574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07574.Defs
public import Papers.arxiv_2306_07574.PermRotation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good, Bad, and Redundant Permutations (Section 2)

This file formalizes Section 2 (`sec:GBR`) of *Stability for hyperplane covers*
(Das, Djaljapayan, Lin, Yu, `arXiv:2306.07574`), establishing the Clifton–Huang permutation
counting framework:

* The `Yields` relation (Section 2 Definition), uniqueness of the yielded set (`yields_unique`),
  and Clifton–Huang's cyclic starting-point existence lemma (`exists_rotatePrefix_yields`).
* Good (`IsGood`), bad (`IsBad`), redundant (`IsRedundant`), and switchable (`IsSwitchablePerm`)
  permutations, the partition `n! = |𝒢| + |ℬ| + |ℛ|` (`card_perm_eq_good_add_bad_add_redundant`),
  and the exact weight identity `w(h) = |𝒢| / n! = 1 - |ℬ| / n! - |ℛ| / n!`
  (`hyperplaneWeight_eq_card_good_div_factorial`, `hyperplaneWeight_eq_one_sub`).
* Theorem 1.2 (`thm:CH`, Clifton–Huang Theorem 1.3): `w(h) ≤ 1` (`cliftonHuang_weight_le_one`,
  `cliftonHuang_setWeight_le_one`).
* Equation (2) (`eqn:LPlowerbound`): `⌈H_n * k⌉ ≤ f(n, k)` (`ceil_harmonic_mul_le_almostCoverMin`).
* The switchable-vs-redundant inequality `|𝒮| ≤ 2 * |ℛ|` (`card_switchable_le_two_mul_redundant`).
-/

namespace Papers.arxiv_2306_07574

public section

open scoped BigOperators Nat

/-! ### The `Yields` Relation and Clifton–Huang Starting-Point Lemma -/

/-- A permutation `π ∈ S_n` *yields* `S ⊆ Fin n` with respect to `c` (Section 2 Definition) if
`S` is the initial segment of `π` of length `|S|`, `∑_{i ∈ S} c_i = 1`, and every proper nonempty
initial segment of `π` inside `S` has sum strictly less than `1`. -/
def Yields {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  prefixFinset π S.card = S ∧ ∑ i ∈ S, c i = 1 ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < S.card → prefixSum c π ℓ < 1

lemma yields_def {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Yields c π S =
      (prefixFinset π S.card = S ∧ ∑ i ∈ S, c i = 1 ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < S.card → prefixSum c π ℓ < 1) := by rfl

lemma yields_iff {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} :
    Yields c π S ↔
      prefixFinset π S.card = S ∧ ∑ i ∈ S, c i = 1 ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < S.card → prefixSum c π ℓ < 1 := by rfl

lemma Yields.nonempty {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : Yields c π S) : S.Nonempty := by
  rw [yields_iff] at h
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  have h1 := h.2.1
  norm_num at h1

lemma Yields.prefixSum_card {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : Yields c π S) : prefixSum c π S.card = 1 := by
  rw [yields_iff] at h
  rw [prefixSum_eq_sum_prefixFinset, h.1, h.2.1]

/-- Each permutation `π ∈ S_n` yields at most one subset `S ⊆ Fin n`. -/
theorem yields_unique {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    {S₁ S₂ : Finset (Fin n)} (h₁ : Yields c π S₁) (h₂ : Yields c π S₂) : S₁ = S₂ := by
  have hcard : S₁.card = S₂.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 1 ≤ S₁.card := Finset.Nonempty.card_pos h₁.nonempty
      have hlt1 : prefixSum c π S₁.card < 1 := (yields_iff.mp h₂).2.2 S₁.card hpos hlt
      linarith [h₁.prefixSum_card]
    · have hpos : 1 ≤ S₂.card := Finset.Nonempty.card_pos h₂.nonempty
      have hlt1 : prefixSum c π S₂.card < 1 := (yields_iff.mp h₁).2.2 S₂.card hpos hgt
      linarith [h₂.prefixSum_card]
  rw [← (yields_iff.mp h₁).1, ← (yields_iff.mp h₂).1, hcard]

/-- Clifton–Huang's cyclic starting-point lemma (Section 2, p. 4): for any subset `S ⊆ Fin n` with
`∑_{i ∈ S} c_i = 1` and any permutation `π` whose initial `|S|`-segment is `S`, there exists a
cyclic rotation `rotatePrefix π |S| r` (`r < |S|`) that yields `S`. -/
theorem exists_rotatePrefix_yields {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (hpref : prefixFinset π S.card = S) (hsum : ∑ i ∈ S, c i = 1) :
    ∃ r < S.card, Yields c (rotatePrefix π S.card r) S := by
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    norm_num at hsum
  have ht0 : 0 < S.card := Finset.Nonempty.card_pos hS
  have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpt : prefixSum c π S.card = 1 := by
    rw [prefixSum_eq_sum_prefixFinset, hpref, hsum]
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
  refine ⟨r₀.1, r₀.2, ?_⟩
  rw [yields_iff]
  refine ⟨by rw [prefixFinset_rotatePrefix π ht0 htn, hpref], hsum, ?_⟩
  intro ℓ hℓ1 hℓlt
  by_cases hle : r₀.1 + ℓ ≤ S.card
  · rw [prefixSum_rotatePrefix_le c π ht0 htn hle]
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [hr₀_ge ⟨r₀.1 + ℓ, hlt⟩]
    · rw [heq, hpt]
      have hr0_pos : (⟨0, ht0⟩ : Fin S.card).1 < r₀.1 := by dsimp; omega
      have h0lt := hr₀_gt ⟨0, ht0⟩ hr0_pos
      rw [prefixSum_zero] at h0lt
      linarith
  · have hgt : S.card < r₀.1 + ℓ := not_le.mp hle
    rw [prefixSum_rotatePrefix_gt c π ht0 htn r₀.2 (le_of_lt hℓlt) hgt, hpt]
    have hrem_lt : r₀.1 + ℓ - S.card < r₀.1 := by omega
    have hlt := hr₀_gt ⟨r₀.1 + ℓ - S.card, lt_trans hrem_lt r₀.2⟩ hrem_lt
    linarith

/-! ### Good, Bad, Redundant, and Switchable Permutations -/

/-- A permutation `π ∈ S_n` is *bad* if it does not yield any subset `S ⊆ Fin n`. -/
def IsBad {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ S : Finset (Fin n), Yields c π S

lemma isBad_def {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    IsBad c π = ¬ ∃ S : Finset (Fin n), Yields c π S := by rfl

lemma isBad_iff {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} :
    IsBad c π ↔ ∀ S : Finset (Fin n), ¬ Yields c π S := by
  rw [isBad_def]; push Not; rfl

/-- A permutation `π ∈ S_n` is *good* if it yields some `S ⊆ Fin n` and has the largest initial
entry `π(0)` among all cyclic rotations of its `|S|`-prefix that also yield `S`. -/
def IsGood {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), Yields c π S ∧
    ∀ r < S.card, Yields c (rotatePrefix π S.card r) S →
      ∀ h0 : 0 < n, (rotatePrefix π S.card r) ⟨0, h0⟩ ≤ π ⟨0, h0⟩

lemma isGood_def {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    IsGood c π =
      (∃ S : Finset (Fin n), Yields c π S ∧
        ∀ r < S.card, Yields c (rotatePrefix π S.card r) S →
          ∀ h0 : 0 < n, (rotatePrefix π S.card r) ⟨0, h0⟩ ≤ π ⟨0, h0⟩) := by rfl

/-- A permutation `π ∈ S_n` is *redundant* if it yields some `S ⊆ Fin n` but is not good. -/
def IsRedundant {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  (∃ S : Finset (Fin n), Yields c π S) ∧ ¬ IsGood c π

lemma isRedundant_def {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    IsRedundant c π = ((∃ S : Finset (Fin n), Yields c π S) ∧ ¬ IsGood c π) := by rfl

/-- A permutation `π ∈ S_n` is *switchable* if it yields some `S ⊆ Fin n` and there is a
nontrivial cyclic rotation `0 < r < |S|` of its `|S|`-prefix that also yields `S`. -/
def IsSwitchablePerm {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), Yields c π S ∧
    ∃ r : ℕ, 0 < r ∧ r < S.card ∧ Yields c (rotatePrefix π S.card r) S

lemma isSwitchablePerm_def {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    IsSwitchablePerm c π =
      (∃ S : Finset (Fin n), Yields c π S ∧
        ∃ r : ℕ, 0 < r ∧ r < S.card ∧ Yields c (rotatePrefix π S.card r) S) := by rfl

lemma IsGood.not_isBad {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (h : IsGood c π) :
    ¬ IsBad c π := by
  rw [isGood_def] at h
  rcases h with ⟨S, hS, _⟩
  exact fun hb ↦ hb ⟨S, hS⟩

lemma IsRedundant.not_isBad {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (h : IsRedundant c π) : ¬ IsBad c π := by
  rw [isRedundant_def] at h
  exact fun hb ↦ hb h.1

lemma IsRedundant.not_isGood {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (h : IsRedundant c π) : ¬ IsGood c π := (isRedundant_def c π ▸ h).2

lemma isGood_or_isBad_or_isRedundant {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    IsGood c π ∨ IsBad c π ∨ IsRedundant c π := by
  by_cases hy : ∃ S : Finset (Fin n), Yields c π S
  · by_cases hg : IsGood c π
    · exact Or.inl hg
    · exact Or.inr (Or.inr ⟨hy, hg⟩)
  · exact Or.inr (Or.inl hy)

/-- Every redundant permutation is switchable. -/
lemma IsRedundant.isSwitchablePerm {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (h : IsRedundant c π) : IsSwitchablePerm c π := by
  rw [isRedundant_def] at h
  rcases h with ⟨⟨S, hS⟩, hng⟩
  rw [isGood_def] at hng
  push Not at hng
  obtain ⟨r, hrlt, hry, h0, hlt⟩ := hng S hS
  have hrpos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    subst hr0'
    simp at hlt
  exact ⟨S, hS, r, hrpos, hrlt, hry⟩

/-- The finite set `𝒢` of good permutations in `S_n`. -/
noncomputable def goodPerms {n : ℕ} (c : Fin n → ℝ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (IsGood c)

/-- The finite set `ℬ` of bad permutations in `S_n`. -/
noncomputable def badPerms {n : ℕ} (c : Fin n → ℝ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (IsBad c)

/-- The finite set `ℛ` of redundant permutations in `S_n`. -/
noncomputable def redundantPerms {n : ℕ} (c : Fin n → ℝ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (IsRedundant c)

/-- The finite set `𝒮` of switchable permutations in `S_n`. -/
noncomputable def switchablePerms {n : ℕ} (c : Fin n → ℝ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (IsSwitchablePerm c)

lemma mem_goodPerms_iff {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} :
    π ∈ goodPerms c ↔ IsGood c π := by
  classical simp [goodPerms]

lemma mem_badPerms_iff {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} :
    π ∈ badPerms c ↔ IsBad c π := by
  classical simp [badPerms]

lemma mem_redundantPerms_iff {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} :
    π ∈ redundantPerms c ↔ IsRedundant c π := by
  classical simp [redundantPerms]

lemma mem_switchablePerms_iff {n : ℕ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin n)} :
    π ∈ switchablePerms c ↔ IsSwitchablePerm c π := by
  classical simp [switchablePerms]

/-- Equation `eq:GBR`: `n! = |𝒢| + |ℬ| + |ℛ|`. -/
theorem card_perm_eq_good_add_bad_add_redundant {n : ℕ} (c : Fin n → ℝ) :
    n ! = (goodPerms c).card + (badPerms c).card + (redundantPerms c).card := by
  classical
  have hd_gb : Disjoint (goodPerms c) (badPerms c) := by
    rw [Finset.disjoint_left]
    intro π hg hb
    exact (mem_goodPerms_iff.mp hg).not_isBad (mem_badPerms_iff.mp hb)
  have hd_gbr : Disjoint (goodPerms c ∪ badPerms c) (redundantPerms c) := by
    rw [Finset.disjoint_left]
    intro π hgb hr
    have hr' := mem_redundantPerms_iff.mp hr
    rcases Finset.mem_union.mp hgb with hg | hb
    · exact hr'.not_isGood (mem_goodPerms_iff.mp hg)
    · exact hr'.not_isBad (mem_badPerms_iff.mp hb)
  have hunion : (goodPerms c ∪ badPerms c) ∪ redundantPerms c = Finset.univ := by
    ext π
    simp only [Finset.mem_union, mem_goodPerms_iff, mem_badPerms_iff, mem_redundantPerms_iff,
      Finset.mem_univ, iff_true]
    rcases isGood_or_isBad_or_isRedundant c π with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  calc n ! = Fintype.card (Equiv.Perm (Fin n)) := by
        rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := rfl
    _ = ((goodPerms c ∪ badPerms c) ∪ redundantPerms c).card := by rw [hunion]
    _ = (goodPerms c ∪ badPerms c).card + (redundantPerms c).card :=
        Finset.card_union_of_disjoint hd_gbr
    _ = (goodPerms c).card + (badPerms c).card + (redundantPerms c).card := by
        rw [Finset.card_union_of_disjoint hd_gb]

/-! ### Counting Good Permutations and Proving Clifton–Huang's Theorem -/

/-- The number of permutations in `S_n` whose initial `|S|`-segment is a fixed subset `S` equals
`|S|! * (n - |S|)!`. -/
private lemma card_perms_with_prefix {n : ℕ} (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ prefixFinset π S.card = S)).card =
      S.card ! * (n - S.card) ! := by
  classical
  let t := S.card
  have htn : t ≤ n := by simpa [t] using Finset.card_le_univ S
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < t)
  let Ac : Finset (Fin n) := Aᶜ
  let Sc : Finset (Fin n) := Sᶜ
  have hAcard : A.card = t := by
    have := card_prefixFinset (Equiv.refl (Fin n)) htn
    simpa [prefixFinset_def, A] using this
  have hAc_card : Ac.card = n - t := by
    rw [Finset.card_compl, Fintype.card_fin, hAcard]
  have hSc_card : Sc.card = n - t := by
    rw [Finset.card_compl, Fintype.card_fin]
  let P := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ prefixFinset π t = S)
  have hcardP : P.card = Fintype.card ((A ≃ S) × (Ac ≃ Sc)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun π hπ ↦
        have hpref : prefixFinset π t = S := (Finset.mem_filter.mp hπ).2
        have hmapA : ∀ j : A, π j.1 ∈ S := by
          intro j
          rw [← hpref, prefixFinset_def]
          exact Finset.mem_image_of_mem π j.2
        have hmapAc : ∀ j : Ac, π j.1 ∈ Sc := by
          intro j
          rw [Finset.mem_compl, ← hpref, mem_prefixFinset_iff, Equiv.symm_apply_apply]
          have hj : j.1 ∉ A := Finset.mem_compl.mp j.2
          simpa [A] using hj
        ( { toFun := fun j ↦ ⟨π j.1, hmapA j⟩
            invFun := fun x ↦ ⟨π.symm x.1, by
              have hx : x.1 ∈ prefixFinset π t := hpref.symm ▸ x.2
              rw [mem_prefixFinset_iff] at hx
              simpa [A] using hx⟩
            left_inv := fun j ↦ by ext; simp
            right_inv := fun x ↦ by ext; simp },
          { toFun := fun j ↦ ⟨π j.1, hmapAc j⟩
            invFun := fun x ↦ ⟨π.symm x.1, by
              have hx : x.1 ∉ prefixFinset π t := by
                rw [hpref]; exact Finset.mem_compl.mp x.2
              rw [mem_prefixFinset_iff] at hx
              have hnotA : π.symm x.1 ∉ A := by simpa [A] using hx
              exact Finset.mem_compl.mpr hnotA⟩
            left_inv := fun j ↦ by ext; simp
            right_inv := fun x ↦ by ext; simp } ))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro π₁ _ π₂ _ heq
      have h1 : ∀ j : A, π₁ j.1 = π₂ j.1 := fun j ↦
        congrArg (fun p : (A ≃ S) × (Ac ≃ Sc) ↦ (p.1 j).1) heq
      have h2 : ∀ j : Ac, π₁ j.1 = π₂ j.1 := fun j ↦
        congrArg (fun p : (A ≃ S) × (Ac ≃ Sc) ↦ (p.2 j).1) heq
      ext j
      by_cases hj : j ∈ A
      · exact congrArg Fin.val (h1 ⟨j, hj⟩)
      · exact congrArg Fin.val (h2 ⟨j, Finset.mem_compl.mpr hj⟩)
    · intro ⟨e₁, e₂⟩ _
      let π : Equiv.Perm (Fin n) :=
        { toFun := fun j ↦
            if hj : j ∈ A then (e₁ ⟨j, hj⟩).1 else (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1
          invFun := fun x ↦
            if hx : x ∈ S then (e₁.symm ⟨x, hx⟩).1 else (e₂.symm ⟨x, Finset.mem_compl.mpr hx⟩).1
          left_inv := by
            intro j
            by_cases hj : j ∈ A
            · have hm : (e₁ ⟨j, hj⟩).1 ∈ S := (e₁ ⟨j, hj⟩).2
              simp [hj, hm]
            · have hm : (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S :=
                Finset.mem_compl.mp (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).2
              simp [hj, hm]
          right_inv := by
            intro x
            by_cases hx : x ∈ S
            · have hm : (e₁.symm ⟨x, hx⟩).1 ∈ A := (e₁.symm ⟨x, hx⟩).2
              simp [hx, hm]
            · have hm : (e₂.symm ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ A :=
                Finset.mem_compl.mp (e₂.symm ⟨x, Finset.mem_compl.mpr hx⟩).2
              simp [hx, hm] }
      have hpref : prefixFinset π t = S := by
        ext x
        rw [mem_prefixFinset_iff]
        constructor
        · intro hx
          have hmemA : π.symm x ∈ A := by simpa [A] using hx
          by_contra hxS
          have hsymm : π.symm x = (e₂.symm ⟨x, Finset.mem_compl.mpr hxS⟩).1 := by
            simp [π, hxS]
          rw [hsymm] at hmemA
          exact Finset.mem_compl.mp (e₂.symm ⟨x, Finset.mem_compl.mpr hxS⟩).2 hmemA
        · intro hx
          have hsymm : π.symm x = (e₁.symm ⟨x, hx⟩).1 := by simp [π, hx]
          rw [hsymm]
          have hmemA : (e₁.symm ⟨x, hx⟩).1 ∈ A := (e₁.symm ⟨x, hx⟩).2
          exact (Finset.mem_filter.mp hmemA).2
      refine ⟨π, by simp [P, hpref], ?_⟩
      ext j
      · simp [π]
      · have hj : j.1 ∉ A := Finset.mem_compl.mp j.2
        simp [π, hj]
  rw [hcardP, Fintype.card_prod]
  have heA : Fintype.card (A ≃ S) = t ! := by
    let e0 : A ≃ S := Fintype.equivOfCardEq (by simp [hAcard, t])
    have : Fintype.card (A ≃ S) = Fintype.card (Equiv.Perm A) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) e0.symm)
    rw [this, Fintype.card_perm]
    simp [hAcard]
  have heAc : Fintype.card (Ac ≃ Sc) = (n - t) ! := by
    let e0 : Ac ≃ Sc := Fintype.equivOfCardEq (by simp [hAc_card, hSc_card])
    have : Fintype.card (Ac ≃ Sc) = Fintype.card (Equiv.Perm Ac) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl Ac) e0.symm)
    rw [this, Fintype.card_perm]
    simp [hAc_card]
  rw [heA, heAc]

/-- Two good permutations that are cyclic rotations of each other on their yielded set must be
equal. -/
private lemma eq_of_isGood_of_rotatePrefix {n : ℕ} {c : Fin n → ℝ}
    {π₁ π₂ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {r₁ r₂ : ℕ}
    (hg₁ : IsGood c π₁) (hy₁ : Yields c π₁ S)
    (hg₂ : IsGood c π₂) (hy₂ : Yields c π₂ S)
    (hr₁ : r₁ < S.card) (hr₂ : r₂ < S.card)
    (heq : rotatePrefix π₁ S.card r₁ = rotatePrefix π₂ S.card r₂) :
    π₁ = π₂ := by
  have ht0 : 0 < S.card := Finset.Nonempty.card_pos hy₁.nonempty
  have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hn0 : 0 < n := lt_of_lt_of_le ht0 htn
  have hrot₁₂ : rotatePrefix π₁ S.card ((r₁ + (S.card - r₂)) % S.card) = π₂ := by
    rw [rotatePrefix_mod π₁ ht0 htn, ← rotatePrefix_rotatePrefix π₁ ht0 htn, heq,
      rotatePrefix_rotatePrefix π₂ ht0 htn]
    have hsum_t : r₂ + (S.card - r₂) = S.card := by omega
    rw [hsum_t, rotatePrefix_self π₂ ht0 htn]
  have hrot₂₁ : rotatePrefix π₂ S.card ((r₂ + (S.card - r₁)) % S.card) = π₁ := by
    rw [rotatePrefix_mod π₂ ht0 htn, ← rotatePrefix_rotatePrefix π₂ ht0 htn, ← heq,
      rotatePrefix_rotatePrefix π₁ ht0 htn]
    have hsum_t : r₁ + (S.card - r₁) = S.card := by omega
    rw [hsum_t, rotatePrefix_self π₁ ht0 htn]
  rcases (isGood_def c π₁ ▸ hg₁) with ⟨S₁, hS₁, hmax₁⟩
  have hS₁eq : S₁ = S := yields_unique hS₁ hy₁
  subst hS₁eq
  rcases (isGood_def c π₂ ▸ hg₂) with ⟨S₂, hS₂, hmax₂⟩
  have hS₂eq : S₂ = S₁ := yields_unique hS₂ hy₂
  rw [hS₂eq] at hmax₂
  have hle₁ : π₂ ⟨0, hn0⟩ ≤ π₁ ⟨0, hn0⟩ := by
    rw [← hrot₁₂]
    exact hmax₁ ((r₁ + (S₁.card - r₂)) % S₁.card) (Nat.mod_lt _ ht0) (hrot₁₂.symm ▸ hy₂) hn0
  have hle₂ : π₁ ⟨0, hn0⟩ ≤ π₂ ⟨0, hn0⟩ := by
    rw [← hrot₂₁]
    exact hmax₂ ((r₂ + (S₁.card - r₁)) % S₁.card) (Nat.mod_lt _ ht0) (hrot₂₁.symm ▸ hy₁) hn0
  have h0eq : π₁ ⟨0, hn0⟩ = π₂ ⟨0, hn0⟩ := le_antisymm hle₂ hle₁
  let k := (r₁ + (S₁.card - r₂)) % S₁.card
  have hklt : k < S₁.card := Nat.mod_lt _ ht0
  have hk0 : k = 0 := by
    have h2 : π₂ ⟨0, hn0⟩ = π₁ ⟨k, lt_of_lt_of_le hklt htn⟩ := by
      rw [← hrot₁₂, rotatePrefix_apply_lt π₁ ht0 htn k (j := ⟨0, hn0⟩) ht0]
      exact congrArg π₁ (Fin.ext (by dsimp [k]; rw [zero_add, Nat.mod_eq_of_lt hklt]))
    exact (congrArg Fin.val (π₁.injective (h0eq.trans h2))).symm
  rw [← hrot₁₂, show (r₁ + (S₁.card - r₂)) % S₁.card = 0 from hk0, rotatePrefix_zero]

/-- For each subset `S ⊆ Fin n` with `∑_{i ∈ S} c_i = 1`, the number of good permutations yielding
`S` equals `(|S| - 1)! * (n - |S|)!`. -/
lemma card_goodPerms_yielding {n : ℕ} (c : Fin n → ℝ) {S : Finset (Fin n)}
    (hsum : ∑ i ∈ S, c i = 1) :
    (by classical exact ((goodPerms c).filter (fun π ↦ Yields c π S)).card) =
      (S.card - 1) ! * (n - S.card) ! := by
  classical
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    norm_num at hsum
  have ht0 : 0 < S.card := Finset.Nonempty.card_pos hS
  have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hn0 : 0 < n := lt_of_lt_of_le ht0 htn
  let G_S := (goodPerms c).filter (fun π ↦ Yields c π S)
  let P_S :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ prefixFinset π S.card = S)
  have hbij : (G_S ×ˢ (Finset.univ : Finset (Fin S.card))).card = P_S.card := by
    refine Finset.card_bij (fun p _ ↦ rotatePrefix p.1 S.card p.2.1) ?_ ?_ ?_
    · intro ⟨π, r⟩ hp
      have hπ : π ∈ G_S := (Finset.mem_product.mp hp).1
      have hy : Yields c π S := (Finset.mem_filter.mp hπ).2
      simp only [P_S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [prefixFinset_rotatePrefix π ht0 htn]
      exact (yields_iff.mp hy).1
    · intro ⟨π₁, r₁⟩ hp₁ ⟨π₂, r₂⟩ hp₂ heq
      have hπ₁ : π₁ ∈ G_S := (Finset.mem_product.mp hp₁).1
      have hπ₂ : π₂ ∈ G_S := (Finset.mem_product.mp hp₂).1
      have hg₁ : IsGood c π₁ := mem_goodPerms_iff.mp (Finset.mem_filter.mp hπ₁).1
      have hy₁ : Yields c π₁ S := (Finset.mem_filter.mp hπ₁).2
      have hg₂ : IsGood c π₂ := mem_goodPerms_iff.mp (Finset.mem_filter.mp hπ₂).1
      have hy₂ : Yields c π₂ S := (Finset.mem_filter.mp hπ₂).2
      have hπeq : π₁ = π₂ := eq_of_isGood_of_rotatePrefix hg₁ hy₁ hg₂ hy₂ r₁.2 r₂.2 heq
      subst hπeq
      have hreq : r₁ = r₂ := by
        have h0' := congrFun (congrArg DFunLike.coe heq) ⟨0, hn0⟩
        rw [rotatePrefix_apply_lt π₁ ht0 htn r₁.1 ht0,
          rotatePrefix_apply_lt π₁ ht0 htn r₂.1 ht0] at h0'
        have hinj := congrArg Fin.val (π₁.injective h0')
        dsimp at hinj
        rw [zero_add, zero_add, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hinj
        exact Fin.ext hinj
      exact Prod.ext rfl hreq
    · intro π hπ
      have hpref : prefixFinset π S.card = S := (Finset.mem_filter.mp hπ).2
      let valid : Finset (Fin S.card) :=
        Finset.univ.filter (fun r : Fin S.card ↦ Yields c (rotatePrefix π S.card r.1) S)
      have hvalid_ne : valid.Nonempty := by
        rcases exists_rotatePrefix_yields hpref hsum with ⟨r, hr, hy⟩
        exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
        Finset.exists_max_image valid
          (fun r : Fin S.card ↦ (rotatePrefix π S.card r.1) ⟨0, hn0⟩) hvalid_ne
      let π₀ : Equiv.Perm (Fin n) := rotatePrefix π S.card r₀.1
      have hy₀ : Yields c π₀ S := (Finset.mem_filter.mp hr₀_mem).2
      have hg₀ : IsGood c π₀ := by
        rw [isGood_def]
        refine ⟨S, hy₀, ?_⟩
        intro r hr hry _
        have hrot : rotatePrefix π₀ S.card r = rotatePrefix π S.card ((r₀.1 + r) % S.card) := by
          rw [rotatePrefix_rotatePrefix π ht0 htn, rotatePrefix_mod π ht0 htn]
        let r' : Fin S.card := ⟨(r₀.1 + r) % S.card, Nat.mod_lt _ ht0⟩
        have hr'_mem : r' ∈ valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrot ▸ hry⟩
        have hle := hr₀_max r' hr'_mem
        rw [hrot]
        exact hle
      let s : Fin S.card := ⟨(S.card - r₀.1) % S.card, Nat.mod_lt _ ht0⟩
      refine ⟨(π₀, s), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_goodPerms_iff.mpr hg₀, hy₀⟩,
          Finset.mem_univ _⟩
      · dsimp [π₀, s]
        rw [rotatePrefix_rotatePrefix π ht0 htn, ← rotatePrefix_mod π ht0 htn, Nat.add_mod_mod]
        have hsum_t : r₀.1 + (S.card - r₀.1) = S.card := by omega
        rw [hsum_t, Nat.mod_self, rotatePrefix_zero]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hbij
  have hPcard : P_S.card = S.card ! * (n - S.card) ! := card_perms_with_prefix S
  rw [hPcard] at hbij
  have hfac : S.card ! = S.card * (S.card - 1) ! := by
    cases h : S.card with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_one, Nat.factorial_succ]
  rw [hfac, mul_assoc] at hbij
  have hmul : G_S.card * S.card = ((S.card - 1) ! * (n - S.card) !) * S.card := by linarith
  exact Nat.eq_of_mul_eq_mul_right ht0 hmul

/-- Total count of good permutations: `|𝒢| = ∑_{S ∈ h} (|S| - 1)! * (n - |S|)!`. -/
theorem card_goodPerms_eq_sum {n : ℕ} (c : Fin n → ℝ) :
    (goodPerms c).card = by
      classical
      exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ∑ i ∈ S, c i = 1),
        (S.card - 1) ! * (n - S.card) ! := by
  classical
  let H := Finset.univ.filter (fun S : Finset (Fin n) ↦ ∑ i ∈ S, c i = 1)
  have hbi : goodPerms c = H.biUnion (fun S ↦ (goodPerms c).filter (fun π ↦ Yields c π S)) := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, H]
    constructor
    · intro hπ
      have hg : IsGood c π := mem_goodPerms_iff.mp hπ
      rcases (isGood_def c π ▸ hg) with ⟨S, hS, _⟩
      exact ⟨S, (yields_iff.mp hS).2.1, hπ, hS⟩
    · rintro ⟨_, _, hπ, _⟩
      exact hπ
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    exact card_goodPerms_yielding c (Finset.mem_filter.mp hS).2
  · intro S₁ _ S₂ _ hne
    change Disjoint ((goodPerms c).filter (fun π ↦ Yields c π S₁))
      ((goodPerms c).filter (fun π ↦ Yields c π S₂))
    rw [Finset.disjoint_left]
    intro π h1 h2
    exact hne (yields_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

/-- Exact weight formula `w(h) = |𝒢| / n!` (Section 2, eq. `eq:wh`). -/
theorem hyperplaneWeight_eq_card_good_div_factorial {n : ℕ} (c : Fin n → ℝ) :
    hyperplaneWeight c = ((goodPerms c).card : ℝ) / (n ! : ℝ) := by
  classical
  rw [hyperplaneWeight_eq_sum, card_goodPerms_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hsum : ∑ i ∈ S, c i = 1 := (Finset.mem_filter.mp hS).2
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    norm_num at hsum
  have ht0 : 0 < S.card := Finset.Nonempty.card_pos hS_ne
  have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [pointWeight_of_nonempty hS_ne]
  have hch_eq : n.choose S.card * S.card ! * (n - S.card) ! = n ! :=
    Nat.choose_mul_factorial_mul_factorial htn
  have hfac : S.card ! = S.card * (S.card - 1) ! := by
    cases h : S.card with
    | zero => omega
    | succ m => rw [Nat.succ_sub_one, Nat.factorial_succ]
  have hprod : (S.card * n.choose S.card : ℕ) * ((S.card - 1) ! * (n - S.card) !) = n ! := by
    calc (S.card * n.choose S.card) * ((S.card - 1) ! * (n - S.card) !)
        = n.choose S.card * (S.card * (S.card - 1) !) * (n - S.card) ! := by ring
      _ = n.choose S.card * S.card ! * (n - S.card) ! := by rw [hfac]
      _ = n ! := hch_eq
  have hn_pos : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hden_pos : ((S.card * n.choose S.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos ht0 (Nat.choose_pos htn)).ne'
  have hprodR : ((S.card * n.choose S.card : ℕ) : ℝ) *
      (((S.card - 1) ! * (n - S.card) ! : ℕ) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast hprod
  field_simp
  linarith

/-- Equation `eq:wh`: `w(h) = 1 - |ℬ| / n! - |ℛ| / n!`. -/
theorem hyperplaneWeight_eq_one_sub {n : ℕ} (c : Fin n → ℝ) :
    hyperplaneWeight c = 1 - ((badPerms c).card : ℝ) / (n ! : ℝ) -
      ((redundantPerms c).card : ℝ) / (n ! : ℝ) := by
  rw [hyperplaneWeight_eq_card_good_div_factorial]
  have hpart : (n ! : ℝ) = ((goodPerms c).card : ℝ) + ((badPerms c).card : ℝ) +
      ((redundantPerms c).card : ℝ) := by
    exact_mod_cast card_perm_eq_good_add_bad_add_redundant c
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  linarith

/-- **Theorem 1.2 (`thm:CH`, Clifton–Huang, Theorem 1.3)**: Every affine hyperplane avoiding the
origin has weight `w(h) ≤ 1`. -/
theorem cliftonHuang_weight_le_one {n : ℕ} (c : Fin n → ℝ) :
    hyperplaneWeight c ≤ 1 := by
  rw [hyperplaneWeight_eq_one_sub]
  have h1 : 0 ≤ ((badPerms c).card : ℝ) / (n ! : ℝ) := by positivity
  have h2 : 0 ≤ ((redundantPerms c).card : ℝ) / (n ! : ℝ) := by positivity
  linarith

/-- Geometric form of Theorem 1.2 (`thm:CH`): for any origin-avoiding affine hyperplane `H` in
`ℝⁿ`, `setWeight n H ≤ 1`. -/
theorem cliftonHuang_setWeight_le_one {n : ℕ} {H : AffineSubspace ℝ (Fin n → ℝ)}
    (hH : IsOriginAvoidingHyperplane H) :
    setWeight n (H : Set (Fin n → ℝ)) ≤ 1 := by
  rcases (existsUnique_vec_of_isOriginAvoidingHyperplane hH).exists with ⟨c, _, rfl⟩
  rw [← hyperplaneWeight_eq_setWeight_affine]
  exact cliftonHuang_weight_le_one c

/-! ### Equation (2): The Clifton–Huang LP Lower Bound `f(n, k) ≥ ⌈H_n k⌉` -/

/-- Exact double-counting identity relating the total weight of a multiset of hyperplanes to the
coverage multiplicities of nonzero hypercube vertices. -/
theorem sum_hyperplaneWeight_eq_sum_cover_card {n : ℕ} (ℋ : Multiset (Fin n → ℝ)) :
    (ℋ.map hyperplaneWeight).sum = by
      classical
      exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        ((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) * pointWeight n S := by
  classical
  induction ℋ using Multiset.induction_on with
  | empty => simp
  | cons c ℋ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hsplit : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        (((c ::ₘ ℋ).filter (fun d ↦ ∑ i ∈ S, d i = 1)).card : ℝ) * pointWeight n S =
          (if ∑ i ∈ S, c i = 1 then pointWeight n S else 0) +
          ((ℋ.filter (fun d ↦ ∑ i ∈ S, d i = 1)).card : ℝ) * pointWeight n S := by
      intro S _
      split_ifs with h
      · rw [Multiset.filter_cons_of_pos (p := fun d ↦ ∑ i ∈ S, d i = 1) ℋ h, Multiset.card_cons,
          Nat.cast_add, Nat.cast_one]
        ring
      · rw [Multiset.filter_cons_of_neg (p := fun d ↦ ∑ i ∈ S, d i = 1) ℋ h, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [hyperplaneWeight_eq_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsum
      refine ⟨?_, hsum⟩
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      norm_num at hsum
    · exact fun h ↦ h.2

/-- Equation (2) (`eqn:LPlowerbound`): any almost `k`-cover of `Qⁿ` has size at least
`⌈H_n * k⌉`, hence `⌈H_n * k⌉ ≤ f(n, k)`. -/
theorem ceil_harmonic_mul_le_card_of_isAlmostCover {n k : ℕ} {ℋ : Multiset (Fin n → ℝ)}
    (hℋ : IsAlmostCover n k ℋ) :
    ⌈(harmonic n : ℝ) * (k : ℝ)⌉₊ ≤ ℋ.card := by
  classical
  rw [Nat.ceil_le]
  have h1 : (harmonic n : ℝ) * (k : ℝ) ≤ (ℋ.map hyperplaneWeight).sum := by
    rw [sum_hyperplaneWeight_eq_sum_cover_card, ← sum_pointWeight_eq_harmonic, Finset.sum_mul]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hcov : (k : ℝ) ≤ ((ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card : ℝ) := by
      exact_mod_cast (isAlmostCover_iff.mp hℋ).2 S hS_ne
    rw [mul_comm (pointWeight n S)]
    exact mul_le_mul_of_nonneg_right hcov (pointWeight_nonneg n S)
  have h2 : (ℋ.map hyperplaneWeight).sum ≤ (ℋ.card : ℝ) := by
    have hle : (ℋ.map hyperplaneWeight).sum ≤ (ℋ.map (fun _ ↦ (1 : ℝ))).sum := by
      clear h1 hℋ
      induction ℋ using Multiset.induction_on with
      | empty => simp
      | cons c ℋ ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        linarith [cliftonHuang_weight_le_one c]
    simpa using hle
  linarith

/-- Equation (2) (`eqn:LPlowerbound`): `⌈H_n * k⌉ ≤ f(n, k)`. -/
theorem ceil_harmonic_mul_le_almostCoverMin (n k : ℕ) :
    ⌈(harmonic n : ℝ) * (k : ℝ)⌉₊ ≤ almostCoverMin n k :=
  le_almostCoverMin (fun _ hℋ ↦ ceil_harmonic_mul_le_card_of_isAlmostCover hℋ)

/-! ### Switchable vs. Redundant Bound -/

/-- At least half of all switchable permutations are redundant: `|𝒮| ≤ 2 * |ℛ|` (Section 3.2,
p. 7). -/
theorem card_switchable_le_two_mul_redundant {n : ℕ} (c : Fin n → ℝ) :
    (switchablePerms c).card ≤ 2 * (redundantPerms c).card := by
  classical
  let SG := (switchablePerms c).filter (IsGood c)
  have hsplit : (switchablePerms c).card = SG.card + (redundantPerms c).card := by
    have hunion : switchablePerms c = SG ∪ redundantPerms c := by
      ext π
      simp only [SG, Finset.mem_union, Finset.mem_filter, mem_switchablePerms_iff,
        mem_redundantPerms_iff]
      constructor
      · intro hsw
        by_cases hg : IsGood c π
        · exact Or.inl ⟨hsw, hg⟩
        · rcases (isSwitchablePerm_def c π ▸ hsw) with ⟨S, hS, _⟩
          exact Or.inr ⟨⟨S, hS⟩, hg⟩
      · rintro (⟨hsw, _⟩ | hr)
        · exact hsw
        · exact hr.isSwitchablePerm
    have hdisj : Disjoint SG (redundantPerms c) := by
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact (mem_redundantPerms_iff.mp h2).not_isGood (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hinj : SG.card ≤ (redundantPerms c).card := by
    have hex : ∀ π ∈ SG, ∃ π' ∈ redundantPerms c,
        ∃ S : Finset (Fin n), Yields c π S ∧ Yields c π' S ∧
          ∃ r < S.card, π' = rotatePrefix π S.card r := by
      intro π hπ
      have hsw : IsSwitchablePerm c π := mem_switchablePerms_iff.mp (Finset.mem_filter.mp hπ).1
      have hg : IsGood c π := (Finset.mem_filter.mp hπ).2
      rcases (isSwitchablePerm_def c π ▸ hsw) with ⟨S, hS, r, hrpos, hrlt, hry⟩
      have ht0 : 0 < S.card := Finset.Nonempty.card_pos hS.nonempty
      have htn : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hn0 : 0 < n := lt_of_lt_of_le ht0 htn
      let π' := rotatePrefix π S.card r
      have hnotg : ¬ IsGood c π' := by
        intro hg'
        have heq := eq_of_isGood_of_rotatePrefix hg hS hg' hry hrlt ht0 (by simp [π'])
        have h0' := congrFun (congrArg DFunLike.coe heq) ⟨0, hn0⟩
        have hπ'0 : π' ⟨0, hn0⟩ = π ⟨r, lt_of_lt_of_le hrlt htn⟩ := by
          dsimp [π']
          rw [rotatePrefix_apply_lt π ht0 htn r ht0]
          exact congrArg π (Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt hrlt]))
        rw [hπ'0] at h0'
        have hval := congrArg Fin.val (π.injective h0')
        dsimp at hval
        omega
      refine ⟨π', mem_redundantPerms_iff.mpr ⟨⟨S, hry⟩, hnotg⟩, S, hS, hry, r, hrlt, rfl⟩
    choose f hf_mem hf_spec using hex
    refine Finset.card_le_card_of_injOn (fun π ↦ if h : π ∈ SG then f π h else 1) ?_ ?_
    · intro π hπ
      have hπ' : π ∈ SG := hπ
      dsimp only
      split_ifs
      exact hf_mem π hπ'
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have hπ₁' : π₁ ∈ SG := hπ₁
      have hπ₂' : π₂ ∈ SG := hπ₂
      dsimp only at heq
      split_ifs at heq
      rcases hf_spec π₁ hπ₁' with ⟨S₁, hy₁, hy₁', r₁, hr₁, hrot₁⟩
      rcases hf_spec π₂ hπ₂' with ⟨S₂, hy₂, hy₂', r₂, hr₂, hrot₂⟩
      have hSeq : S₁ = S₂ := yields_unique hy₁' (heq.symm ▸ hy₂')
      subst hSeq
      have hsame : rotatePrefix π₁ S₁.card r₁ = rotatePrefix π₂ S₁.card r₂ := by
        rw [← hrot₁, ← hrot₂, heq]
      exact eq_of_isGood_of_rotatePrefix
        (Finset.mem_filter.mp hπ₁').2 hy₁ (Finset.mem_filter.mp hπ₂').2 hy₂ hr₁ hr₂ hsame
  omega

end

end Papers.arxiv_2306_07574
