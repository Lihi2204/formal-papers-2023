module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chizewer, "On Restricted
   Intersections and the Sunflower Problem", arXiv:2307.01374, https://arxiv.org/abs/2307.01374,
   DOI: https://doi.org/10.1007/s00373-024-02760-1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.DezaSunflower
public import Papers.arxiv_2307_01374.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Sunflowers in $L$-Intersecting Set Families

Formalization of Section 2 and Theorem `\label{l-int}` of Jeremy
Chizewer, *On Restricted Intersections and the Sunflower Problem* (`arXiv:2307.01374`, DOI
`10.1007/s00373-024-02760-1`).

## Main declarations

- `Papers.arxiv_2307_01374.intersectingGaps`,
  `Papers.arxiv_2307_01374.intersectingFactorialProd`:
  gap list `(ℓ₁ + 1, ℓ₂ - ℓ₁, …, ℓ_s - ℓ_{s-1}, n - ℓ_s - 1)` and the corresponding product of
  factorials appearing in Claim `\label{l-int-claim}`.
- `Papers.arxiv_2307_01374.hasRSunflower_of_lIntersecting_claim`:
  inductive multinomial-factorial bound.
- `Papers.arxiv_2307_01374.hasRSunflower_of_lIntersecting`:
  Theorem `\label{l-int}` (`#ℱ > 2 ^ (n * logb 2 (s + 1) + s * logb 2 m)` implies an
  `r`-sunflower).

## Source correspondence

From `main.tex` (`arXiv:2307.01374`):
- Lemma `\label{deza-lemma}` (`main.tex:164-166`):
  `Finset.isSunflower_of_sized_isIntersectingOf_singleton`
  (`PaperLib.Combinatorics.SetFamily.DezaSunflower`).
- Claim `\label{l-int-claim}`, Inequality `\label{f-size}` (`main.tex:179-213`):
  `hasRSunflower_of_lIntersecting_claim`.
- Theorem `\label{l-int}` (`main.tex:119-123`, proof `main.tex:214-215`):
  `hasRSunflower_of_lIntersecting`.

## Formalization Notes

None (in Lemma `\label{deza-lemma}`, `main.tex:166`, the displayed inequality `\FF ≥ n^2 - n + 2`
denotes `#ℱ ≥ n^2 - n + 2`; and in Theorem `\label{l-int}`, `main.tex:120-122`, values `ℓ ∈ L`
with `ℓ ≥ n` cannot occur as pairwise intersections of distinct `n`-uniform sets).
-/

public section

namespace Papers.arxiv_2307_01374

open Finset

/-! ### 1. Gap Lists and Factorial Products for Sorted Intersection Sets -/

section GapList

private def tailGaps (n prev : ℕ) : List ℕ → List ℕ
  | [] => [n - prev - 1]
  | b :: rest => (b - prev) :: tailGaps n b rest

/-- The gap list `[ℓ₁ + 1, ℓ₂ - ℓ₁, …, ℓ_s - ℓ_{s-1}, n - ℓ_s - 1]` for a nonempty sorted list
`ℓ₁ < ℓ₂ < … < ℓ_s < n`. For `[]`, defaults to `[n]`. -/
def intersectingGaps (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | a :: rest => (a + 1) :: tailGaps n a rest

/-- Product of factorials of the entries of `intersectingGaps n l`, i.e.,
`(ℓ₁ + 1)! (ℓ₂ - ℓ₁)! ⋯ (ℓ_s - ℓ_{s-1})! (n - ℓ_s - 1)!`. -/
def intersectingFactorialProd (n : ℕ) (l : List ℕ) : ℕ :=
  ((intersectingGaps n l).map Nat.factorial).prod

/-- Definitional unfolding of `intersectingFactorialProd`. -/
theorem intersectingFactorialProd_def (n : ℕ) (l : List ℕ) :
    intersectingFactorialProd n l = ((intersectingGaps n l).map Nat.factorial).prod := by
  rfl

private lemma length_tailGaps (n prev : ℕ) (rest : List ℕ) :
    (tailGaps n prev rest).length = rest.length + 1 := by
  induction rest generalizing prev with
  | nil => simp [tailGaps]
  | cons b bs ih => simp [tailGaps, ih]

/-- Length of `intersectingGaps n l` equals `l.length + 1`. -/
theorem length_intersectingGaps (n : ℕ) (l : List ℕ) :
    (intersectingGaps n l).length = l.length + 1 := by
  cases l with
  | nil => simp [intersectingGaps]
  | cons a rest => simp [intersectingGaps, length_tailGaps]

private lemma sum_tailGaps (n prev : ℕ) (rest : List ℕ)
    (hchain : List.IsChain (· < ·) (prev :: rest)) (hlt : ∀ x ∈ prev :: rest, x < n) :
    (tailGaps n prev rest).sum = n - prev - 1 := by
  induction rest generalizing prev with
  | nil => simp [tailGaps]
  | cons b bs ih =>
    have hpb : prev < b := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· < ·) (b :: bs) := (List.isChain_cons_cons.mp hchain).2
    have hlt' : ∀ x ∈ b :: bs, x < n := fun x hx ↦ hlt x (List.mem_cons_of_mem prev hx)
    have hbn : b < n := hlt' b List.mem_cons_self
    have ih' := ih b hchain' hlt'
    simp only [tailGaps, List.sum_cons, ih']
    omega

/-- Sum of `intersectingGaps n l` equals `n` whenever `l` is strictly increasing with all
entries `< n`. -/
theorem sum_intersectingGaps {n : ℕ} {l : List ℕ}
    (hchain : List.IsChain (· < ·) l) (hlt : ∀ x ∈ l, x < n) :
    (intersectingGaps n l).sum = n := by
  cases l with
  | nil => simp [intersectingGaps]
  | cons a rest =>
    have han : a < n := hlt a List.mem_cons_self
    have hsum := sum_tailGaps n a rest hchain hlt
    simp only [intersectingGaps, List.sum_cons, hsum]
    omega

private lemma tailGaps_map_sub (n a : ℕ) :
    ∀ (rest : List ℕ) (prev : ℕ), a < prev → List.IsChain (· < ·) (prev :: rest) →
      tailGaps (n - a - 1) (prev - a - 1) (rest.map (· - a - 1)) = tailGaps n prev rest
  | [], prev, _, _ => by
    simp only [List.map_nil, tailGaps]
    congr 1
    omega
  | c :: cs, prev, hap, hchain => by
    have hpc : prev < c := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· < ·) (c :: cs) := (List.isChain_cons_cons.mp hchain).2
    have hdiff : (c - a - 1) - (prev - a - 1) = c - prev := by omega
    simp only [List.map_cons, tailGaps, hdiff]
    congr 1
    exact tailGaps_map_sub n a cs c (hap.trans hpc) hchain'

private lemma tailGaps_shift {n a : ℕ} (rest : List ℕ)
    (hchain : List.IsChain (· < ·) (a :: rest)) :
    intersectingGaps (n - a - 1) (rest.map (· - a - 1)) = tailGaps n a rest := by
  cases rest with
  | nil =>
    simp [intersectingGaps, tailGaps]
  | cons b bs =>
    have hab : a < b := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· < ·) (b :: bs) := (List.isChain_cons_cons.mp hchain).2
    have hhead : (b - a - 1) + 1 = b - a := by omega
    simp only [List.map_cons, intersectingGaps, tailGaps, hhead]
    congr 1
    exact tailGaps_map_sub n a bs b hab hchain'

private lemma intersectingFactorialProd_cons {n a : ℕ} {rest : List ℕ}
    (hchain : List.IsChain (· < ·) (a :: rest)) :
    intersectingFactorialProd n (a :: rest) =
      (a + 1).factorial * intersectingFactorialProd (n - a - 1) (rest.map (· - a - 1)) := by
  rw [intersectingFactorialProd, intersectingGaps, List.map_cons, List.prod_cons,
    intersectingFactorialProd, tailGaps_shift rest hchain]

private lemma intersectingFactorialProd_singleton (n a : ℕ) :
    intersectingFactorialProd n [a] = (a + 1).factorial * (n - a - 1).factorial := by
  simp [intersectingFactorialProd, intersectingGaps, tailGaps]

private lemma intersectingFactorialProd_pos (n : ℕ) (l : List ℕ) :
    0 < intersectingFactorialProd n l := by
  rw [intersectingFactorialProd_def]
  exact List.prod_pos fun k hk ↦ by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hk
    exact Nat.factorial_pos m

private lemma factorial_le_length_pow_mul_prod (g : List ℕ) :
    g.sum.factorial ≤ g.length ^ g.sum * (g.map Nat.factorial).prod := by
  induction g with
  | nil => simp
  | cons a gs ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, List.prod_cons]
    have hchoose : (a + gs.sum).choose a * gs.length ^ gs.sum ≤ (1 + gs.length) ^ (a + gs.sum) := by
      have hbin : (1 + gs.length) ^ (a + gs.sum) =
          ∑ m ∈ Finset.range (a + gs.sum + 1),
            1 ^ m * gs.length ^ (a + gs.sum - m) * (a + gs.sum).choose m := by
        simpa using add_pow 1 gs.length (a + gs.sum)
      have ha_mem : a ∈ Finset.range (a + gs.sum + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum (f := fun i ↦ 1 ^ i * gs.length ^ (a + gs.sum - i) *
        (a + gs.sum).choose i) (fun _ _ ↦ Nat.zero_le _) ha_mem
      have hterm_eq : 1 ^ a * gs.length ^ (a + gs.sum - a) * (a + gs.sum).choose a =
          (a + gs.sum).choose a * gs.length ^ gs.sum := by
        simp [Nat.mul_comm]
      rw [hbin, ← hterm_eq]
      exact hterm
    have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a gs.sum)
    rw [Nat.add_sub_cancel_left] at hfac
    calc (a + gs.sum).factorial
        = (a + gs.sum).choose a * a.factorial * gs.sum.factorial := by
            linarith [hfac]
      _ ≤ (a + gs.sum).choose a * a.factorial *
            (gs.length ^ gs.sum * (gs.map Nat.factorial).prod) :=
          Nat.mul_le_mul_left _ ih
      _ = ((a + gs.sum).choose a * gs.length ^ gs.sum) *
            (a.factorial * (gs.map Nat.factorial).prod) := by ring
      _ ≤ (1 + gs.length) ^ (a + gs.sum) * (a.factorial * (gs.map Nat.factorial).prod) :=
          Nat.mul_le_mul_right _ hchoose
      _ = (gs.length + 1) ^ (a + gs.sum) * (a.factorial * (gs.map Nat.factorial).prod) := by
          rw [Nat.add_comm 1 gs.length]

/-- Multinomial inequality: for a strictly increasing list `l` with all entries `< n`,
`n! ≤ (l.length + 1) ^ n * intersectingFactorialProd n l`. -/
theorem factorial_le_pow_mul_intersectingFactorialProd {n : ℕ} {l : List ℕ}
    (hchain : List.IsChain (· < ·) l) (hlt : ∀ x ∈ l, x < n) :
    n.factorial ≤ (l.length + 1) ^ n * intersectingFactorialProd n l := by
  have hsum := sum_intersectingGaps hchain hlt
  have hlen := length_intersectingGaps n l
  have hbound := factorial_le_length_pow_mul_prod (intersectingGaps n l)
  rwa [hsum, hlen, ← intersectingFactorialProd_def] at hbound

end GapList

/-! ### 2. Claim `\label{l-int-claim}` and Theorem `\label{l-int}` -/

section MainLIntersecting

private lemma r_sunflower_of_sunflower {α : Type*} [DecidableEq α]
    {ℱ 𝒮 : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ)
    (h𝒮 : (𝒮 : Set (Finset α)).IsSunflower) {r : ℕ} (hr : r ≤ #𝒮) :
    HasRSunflower r ℱ := by
  obtain ⟨𝒯, h𝒯𝒮, h𝒯card⟩ := Finset.exists_subset_card_eq hr
  exact (hasRSunflower_iff r ℱ).mpr ⟨𝒯, h𝒯𝒮.trans h𝒮ℱ, h𝒯card, h𝒮.mono (Finset.coe_subset.mpr h𝒯𝒮)⟩

private lemma exists_maximal_singleton_intersecting_subfamily {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (t : ℕ) :
    ∃ 𝒮 ⊆ ℱ, Set.IsIntersectingOf {t} (𝒮 : Set (Finset α)) ∧
      ∀ F ∈ ℱ, F ∉ 𝒮 → ∃ S ∈ 𝒮, #(F ∩ S) ≠ t := by
  classical
  let P : Finset (Finset (Finset α)) :=
    ℱ.powerset.filter fun 𝒮 ↦ Set.IsIntersectingOf {t} (𝒮 : Set (Finset α))
  have hPne : P.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset ℱ), by intro A hA; simp at hA⟩⟩
  obtain ⟨𝒮, h𝒮P, h𝒮max⟩ := Finset.exists_max_image P Finset.card hPne
  obtain ⟨h𝒮sub, h𝒮int⟩ := Finset.mem_filter.mp h𝒮P
  refine ⟨𝒮, Finset.mem_powerset.mp h𝒮sub, h𝒮int, fun F hFℱ hF𝒮 ↦ ?_⟩
  by_contra! hall
  have hmemP : insert F 𝒮 ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hFℱ
      (Finset.mem_powerset.mp h𝒮sub)), ?_⟩
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_insert] at hA hB
    rcases hA with rfl | hA𝒮 <;> rcases hB with rfl | hB𝒮
    · exact absurd rfl hAB
    · exact Set.mem_singleton_iff.mpr (hall B hB𝒮)
    · rw [Finset.inter_comm]
      exact Set.mem_singleton_iff.mpr (hall A hA𝒮)
    · exact h𝒮int (Finset.mem_coe.mpr hA𝒮) (Finset.mem_coe.mpr hB𝒮) hAB
  have hle := h𝒮max (insert F 𝒮) hmemP
  rw [Finset.card_insert_of_notMem hF𝒮] at hle
  omega

private lemma quad_le_mono (a b : ℕ) (hab : a ≤ b) : a ^ 2 - a + 1 ≤ b ^ 2 - b + 1 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have h1 : a ≤ a ^ 2 := Nat.le_self_pow (by omega) a
    have h2 : b ≤ b ^ 2 := Nat.le_self_pow (by omega) b
    have hdiff : (a : ℤ) ^ 2 - a ≤ (b : ℤ) ^ 2 - b := by
      have hab' : (a : ℤ) + 1 ≤ b := by exact_mod_cast hlt
      have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
      nlinarith
    zify [h1, h2]
    linarith

private lemma pigeonhole_mul_le_sum {β : Type*} {s : Finset β} (hs : s.Nonempty)
    {f : β → ℕ} {M : ℕ} (hsum : M ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, M ≤ #s * f x := by
  by_contra! hlt
  have hltSum : ∑ x ∈ s, #s * f x < ∑ _x ∈ s, M := by
    refine Finset.sum_lt_sum (fun x hx ↦ (hlt x hx).le) ?_
    obtain ⟨x₀, hx₀⟩ := hs
    exact ⟨x₀, hx₀, hlt x₀ hx₀⟩
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hltSum
  exact (Nat.mul_le_mul_left #s hsum).not_gt hltSum

private lemma head_le_mem_of_isChain {a : ℕ} {l : List ℕ}
    (hchain : List.IsChain (· < ·) (a :: l)) {x : ℕ} (hx : x ∈ a :: l) : a ≤ x := by
  induction l generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hx
    omega
  | cons b bs ih =>
    have hab : a < b := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· < ·) (b :: bs) := (List.isChain_cons_cons.mp hchain).2
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_trans hab.le (ih hchain' hx')

private lemma isChain_map_sub {a : ℕ} (rest : List ℕ)
    (hchain : List.IsChain (· < ·) (a :: rest)) :
    List.IsChain (· < ·) (rest.map (· - a - 1)) := by
  cases rest with
  | nil => simp
  | cons b bs =>
    have hab : a < b := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· < ·) (b :: bs) := (List.isChain_cons_cons.mp hchain).2
    clear hchain
    induction bs generalizing b with
    | nil => simp
    | cons c cs ih =>
      have hbc : b < c := (List.isChain_cons_cons.mp hchain').1
      have hchain_c : List.IsChain (· < ·) (c :: cs) := (List.isChain_cons_cons.mp hchain').2
      have hlt : b - a - 1 < c - a - 1 := by omega
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨hlt, ih (b := c) (hab.trans hbc) hchain_c⟩

private lemma claim_list_ind :
    ∀ (s : ℕ) {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (n r : ℕ) (l : List ℕ),
      l.length = s → 1 ≤ s → List.IsChain (· < ·) l → (∀ x ∈ l, x < n) →
      (ℱ : Set (Finset α)).Sized n →
      Set.IsIntersectingOf {x | x ∈ l} (ℱ : Set (Finset α)) →
      n.factorial * (max (r - 1) (n ^ 2 - n + 1)) ^ s <
        #ℱ * intersectingFactorialProd n l →
      HasRSunflower r ℱ := by
  intro s
  induction s with
  | zero =>
    intro α _ ℱ n r l hlen hs1
    omega
  | succ s ih =>
    intro α _ ℱ n r l hlen hs1 hchain hlt hℱ hInt hcard
    rcases l with _ | ⟨a, rest⟩
    · simp at hlen
    have han : a < n := hlt a List.mem_cons_self
    set m : ℕ := max (r - 1) (n ^ 2 - n + 1)
    have hm_pos : 1 ≤ m := by
      have : 1 ≤ n ^ 2 - n + 1 := by omega
      exact le_trans this (le_max_right _ _)
    cases rest with
    | nil =>
      have hs0 : s = 0 := by simpa using hlen
      subst hs0
      rw [intersectingFactorialProd_singleton, pow_one] at hcard
      have hchoose : n.factorial =
          n.choose (a + 1) * (a + 1).factorial * (n - a - 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show a + 1 ≤ n by omega)
        simpa [Nat.sub_sub] using this.symm
      rw [hchoose] at hcard
      have hcard_mul : (n.choose (a + 1) * m) * ((a + 1).factorial * (n - a - 1).factorial) <
          #ℱ * ((a + 1).factorial * (n - a - 1).factorial) := by
        linarith
      have hcard' : n.choose (a + 1) * m < #ℱ := Nat.lt_of_mul_lt_mul_right hcard_mul
      have hchoose_pos : 1 ≤ n.choose (a + 1) := Nat.choose_pos (by omega)
      have hm_lt : m < #ℱ := lt_of_le_of_lt (Nat.le_mul_of_pos_left m hchoose_pos) hcard'
      have hdeza : n ^ 2 - n + 2 ≤ #ℱ := by
        have : n ^ 2 - n + 1 ≤ m := le_max_right _ _
        omega
      have hInt_sing : Set.IsIntersectingOf {a} (ℱ : Set (Finset α)) := by
        simpa using hInt
      have hsun : (ℱ : Set (Finset α)).IsSunflower :=
        Finset.isSunflower_of_sized_isIntersectingOf_singleton han hℱ hInt_sing hdeza
      have hr_le : r ≤ #ℱ := by
        have : r - 1 ≤ m := le_max_left _ _
        omega
      exact r_sunflower_of_sunflower Finset.Subset.rfl hsun hr_le
    | cons b bs =>
      have hs_eq : s = (b :: bs).length := by
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact hlen.symm
      have hab : a < b := (List.isChain_cons_cons.mp hchain).1
      have hchain' : List.IsChain (· < ·) (b :: bs) := (List.isChain_cons_cons.mp hchain).2
      have hℱ_pos : 0 < #ℱ := by
        by_contra! h0
        have : #ℱ = 0 := Nat.eq_zero_of_le_zero h0
        simp [this] at hcard
      obtain ⟨𝒮, h𝒮ℱ, h𝒮int, h𝒮max⟩ := exists_maximal_singleton_intersecting_subfamily ℱ a
      by_cases h𝒮big : m < #𝒮
      · have hdeza_S : n ^ 2 - n + 2 ≤ #𝒮 := by
          have : n ^ 2 - n + 1 ≤ m := le_max_right _ _
          omega
        have h𝒮sun : (𝒮 : Set (Finset α)).IsSunflower :=
          Finset.isSunflower_of_sized_isIntersectingOf_singleton han
            (hℱ.mono (Finset.coe_subset.mpr h𝒮ℱ)) h𝒮int hdeza_S
        have hr_le : r ≤ #𝒮 := by
          have : r - 1 ≤ m := le_max_left _ _
          omega
        exact r_sunflower_of_sunflower h𝒮ℱ h𝒮sun hr_le
      · have h𝒮le : #𝒮 ≤ m := Nat.le_of_not_lt h𝒮big
        have h𝒮ne : 𝒮.Nonempty := by
          by_contra! hEmpty
          rw [hEmpty] at h𝒮max
          obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp hℱ_pos
          obtain ⟨S, hS, _⟩ := h𝒮max F₀ hF₀ (Finset.notMem_empty F₀)
          exact Finset.notMem_empty S hS
        have hcover : ∀ F ∈ ℱ, ∃ S ∈ 𝒮, a + 1 ≤ #(F ∩ S) := by
          intro F hF
          by_cases hF𝒮 : F ∈ 𝒮
          · refine ⟨F, hF𝒮, ?_⟩
            rw [Finset.inter_self, hℱ hF]
            omega
          · obtain ⟨S, hS𝒮, hne⟩ := h𝒮max F hF hF𝒮
            have hFS_ne : F ≠ S := fun hEq ↦ hF𝒮 (hEq ▸ hS𝒮)
            have hmem : #(F ∩ S) ∈ ({x | x ∈ a :: b :: bs} : Set ℕ) :=
              hInt (Finset.mem_coe.mpr hF) (Finset.mem_coe.mpr (h𝒮ℱ hS𝒮)) hFS_ne
            have hmemL : #(F ∩ S) = a ∨ #(F ∩ S) ∈ b :: bs := by simpa using hmem
            rcases hmemL with hEq | hmem'
            · exact absurd hEq hne
            · have hge_b : b ≤ #(F ∩ S) := head_le_mem_of_isChain hchain' hmem'
              exact ⟨S, hS𝒮, by omega⟩
        let famS : Finset α → Finset (Finset α) := fun S ↦ ℱ.filter fun F ↦ a + 1 ≤ #(F ∩ S)
        have hbiUnion1 : ℱ = 𝒮.biUnion famS := by
          ext F
          simp only [famS, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hF
            obtain ⟨S, hS𝒮, hge⟩ := hcover F hF
            exact ⟨S, hS𝒮, hF, hge⟩
          · rintro ⟨S, _, hF, _⟩
            exact hF
        have hsum1 : #ℱ ≤ ∑ S ∈ 𝒮, #(famS S) := by
          calc #ℱ = #(𝒮.biUnion famS) := congr_arg Finset.card hbiUnion1
            _ ≤ ∑ S ∈ 𝒮, #(famS S) := Finset.card_biUnion_le
        obtain ⟨S, hS𝒮, hS_pig⟩ := pigeonhole_mul_le_sum h𝒮ne hsum1
        let ℱ' : Finset (Finset α) := famS S
        have hℱ'_sub : ℱ' ⊆ ℱ := Finset.filter_subset _ ℱ
        have hmℱ' : #ℱ ≤ m * #ℱ' :=
          hS_pig.trans (Nat.mul_le_mul_right #ℱ' h𝒮le)
        let subs : Finset (Finset α) := S.powersetCard (a + 1)
        have hsubs_ne : subs.Nonempty := by
          have hScard : a + 1 ≤ #S := by
            rw [hℱ (h𝒮ℱ hS𝒮)]
            omega
          obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
          exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTS, hTcard⟩⟩
        have hsubs_card : #subs = n.choose (a + 1) := by
          rw [Finset.card_powersetCard, hℱ (h𝒮ℱ hS𝒮)]
        have hbiUnion2 : ℱ' = subs.biUnion (ℱ'.starAt ·) := by
          ext F
          simp only [subs, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_starAt]
          constructor
          · intro hF
            have hge : a + 1 ≤ #(F ∩ S) := (Finset.mem_filter.mp hF).2
            obtain ⟨S', hS'inter, hS'card⟩ := Finset.exists_subset_card_eq hge
            exact ⟨S', ⟨hS'inter.trans Finset.inter_subset_right, hS'card⟩,
              hF, hS'inter.trans Finset.inter_subset_left⟩
          · rintro ⟨_, _, hF, _⟩
            exact hF
        have hsum2 : #ℱ' ≤ ∑ S' ∈ subs, #(ℱ'.starAt S') := by
          calc #ℱ' = #(subs.biUnion (ℱ'.starAt ·)) := congr_arg Finset.card hbiUnion2
            _ ≤ ∑ S' ∈ subs, #(ℱ'.starAt S') := Finset.card_biUnion_le
        obtain ⟨S', hS'subs, hS'_pig⟩ := pigeonhole_mul_le_sum hsubs_ne hsum2
        have hS'card : #S' = a + 1 := (Finset.mem_powersetCard.mp hS'subs).2
        have hℱ'_link_card : #ℱ' ≤ n.choose (a + 1) * #(ℱ'.linkAt S') := by
          rw [← hsubs_card, Finset.card_linkAt]
          exact hS'_pig
        have hℱ_link_card : #ℱ ≤ m * n.choose (a + 1) * #(ℱ'.linkAt S') := by
          calc #ℱ ≤ m * #ℱ' := hmℱ'
            _ ≤ m * (n.choose (a + 1) * #(ℱ'.linkAt S')) := Nat.mul_le_mul_left m hℱ'_link_card
            _ = m * n.choose (a + 1) * #(ℱ'.linkAt S') := by ring
        have hchoose :
            n.choose (a + 1) * (a + 1).factorial * (n - a - 1).factorial = n.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show a + 1 ≤ n by omega)
          simpa [Nat.sub_sub] using this
        have hprod_eq := intersectingFactorialProd_cons (n := n) hchain
        set n' := n - a - 1
        set l' := (b :: bs).map (· - a - 1)
        set m' := max (r - 1) (n' ^ 2 - n' + 1)
        have hm'le : m' ≤ m := max_le_max_left _ (quad_le_mono n' n (by omega))
        have hlink_ineq : n'.factorial * m ^ s <
            #(ℱ'.linkAt S') * intersectingFactorialProd n' l' := by
          have h1 : n.factorial * m ^ (s + 1) * n'.factorial <
              (#ℱ * intersectingFactorialProd n (a :: b :: bs)) * n'.factorial :=
            Nat.mul_lt_mul_of_pos_right hcard (Nat.factorial_pos n')
          rw [hprod_eq] at h1
          have h2 : #ℱ * ((a + 1).factorial * intersectingFactorialProd n' l') * n'.factorial =
              (#ℱ * ((a + 1).factorial * n'.factorial)) * intersectingFactorialProd n' l' := by
            ring
          rw [h2] at h1
          have h3 : #ℱ * ((a + 1).factorial * n'.factorial) ≤
              m * n.factorial * #(ℱ'.linkAt S') := by
            calc #ℱ * ((a + 1).factorial * n'.factorial)
                ≤ (m * n.choose (a + 1) * #(ℱ'.linkAt S')) * ((a + 1).factorial * n'.factorial) :=
                  Nat.mul_le_mul_right _ hℱ_link_card
              _ = m * (n.choose (a + 1) * (a + 1).factorial * n'.factorial) * #(ℱ'.linkAt S') := by
                  ring
              _ = m * n.factorial * #(ℱ'.linkAt S') := by rw [hchoose]
          have h4 : n.factorial * m ^ (s + 1) * n'.factorial <
              (m * n.factorial * #(ℱ'.linkAt S')) * intersectingFactorialProd n' l' :=
            lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h3)
          have h5 : m * n.factorial * (n'.factorial * m ^ s) <
              m * n.factorial * (#(ℱ'.linkAt S') * intersectingFactorialProd n' l') := by
            calc m * n.factorial * (n'.factorial * m ^ s)
                = n.factorial * m ^ (s + 1) * n'.factorial := by rw [pow_succ]; ring
              _ < (m * n.factorial * #(ℱ'.linkAt S')) * intersectingFactorialProd n' l' := h4
              _ = m * n.factorial * (#(ℱ'.linkAt S') * intersectingFactorialProd n' l') := by ring
          exact Nat.lt_of_mul_lt_mul_left h5
        have hm'_pow : m' ^ s ≤ m ^ s := Nat.pow_le_pow_left hm'le s
        have hlink_ineq' : n'.factorial * m' ^ s <
            #(ℱ'.linkAt S') * intersectingFactorialProd n' l' :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hm'_pow) hlink_ineq
        have hs1' : 1 ≤ s := by
          rw [hs_eq]
          simp
        have hlen' : l'.length = s := by
          simp [l', hs_eq]
        have hchain_l' : List.IsChain (· < ·) l' := isChain_map_sub (b :: bs) hchain
        have hlt_l' : ∀ x ∈ l', x < n' := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have hy_lt : y < n := hlt y (List.mem_cons_of_mem a hy)
          have hay : a < y := lt_of_lt_of_le hab (head_le_mem_of_isChain hchain' hy)
          omega
        have hℱ'_sz : (ℱ' : Set (Finset α)).Sized n := hℱ.mono (Finset.coe_subset.mpr hℱ'_sub)
        have hlink_sz : ((ℱ'.linkAt S' : Finset (Finset α)) : Set (Finset α)).Sized n' := by
          simpa [n', hS'card, Nat.sub_sub] using sized_linkAt (T := S') hℱ'_sz
        have hlink_int : Set.IsIntersectingOf {x | x ∈ l'}
            ((ℱ'.linkAt S' : Finset (Finset α)) : Set (Finset α)) := by
          intro A hA B hB hAB
          obtain ⟨hdA, hAS'⟩ := Finset.mem_linkAt.mp (Finset.mem_coe.mp hA)
          obtain ⟨hdB, hBS'⟩ := Finset.mem_linkAt.mp (Finset.mem_coe.mp hB)
          have hne' : A ∪ S' ≠ B ∪ S' := by
            intro hEq
            apply hAB
            have hdiff := congr_arg (· \ S') hEq
            simpa [Finset.union_sdiff_cancel_right hdA, Finset.union_sdiff_cancel_right hdB] using
              hdiff
          have hmem := hInt (Finset.mem_coe.mpr (hℱ'_sub hAS'))
            (Finset.mem_coe.mpr (hℱ'_sub hBS')) hne'
          have hmemL : #((A ∪ S') ∩ (B ∪ S')) = a ∨ #((A ∪ S') ∩ (B ∪ S')) ∈ b :: bs := by
            simpa using hmem
          have hinter : #((A ∪ S') ∩ (B ∪ S')) = #(A ∩ B) + (a + 1) := by
            rw [← Finset.inter_union_distrib_right,
              Finset.card_union_of_disjoint (hdA.mono_left Finset.inter_subset_left), hS'card]
          rcases hmemL with hEq | hmem'
          · omega
          · have hge_b : b ≤ #(A ∩ B) + (a + 1) := by
              rw [← hinter]
              exact head_le_mem_of_isChain hchain' hmem'
            change #(A ∩ B) ∈ l'
            rw [List.mem_map]
            refine ⟨#((A ∪ S') ∩ (B ∪ S')), hmem', ?_⟩
            omega
        have hsun_link : HasRSunflower r (ℱ'.linkAt S') :=
          ih (ℱ'.linkAt S') n' r l' hlen' hs1' hchain_l' hlt_l' hlink_sz hlink_int hlink_ineq'
        have hsun_ℱ' : HasRSunflower r ℱ' := hsun_link.of_linkAt
        obtain ⟨𝒯, h𝒯sub, h𝒯card, h𝒯sun⟩ := (hasRSunflower_iff r ℱ').mp hsun_ℱ'
        exact (hasRSunflower_iff r ℱ).mpr ⟨𝒯, h𝒯sub.trans hℱ'_sub, h𝒯card, h𝒯sun⟩

/-- **Claim `\label{l-int-claim}`** (`main.tex:179-185`): let `ℱ` be an `L`-intersecting,
`n`-uniform set family where `L` is presented as a strictly increasing list `ℓ₁ < ⋯ < ℓ_s < n`
with `s ≥ 1`, and let `m = max (r - 1) (n ^ 2 - n + 1)`. Then `ℱ` contains an `r`-sunflower
whenever `#ℱ > n! * m ^ s / ((ℓ₁ + 1)! (ℓ₂ - ℓ₁)! ⋯ (n - ℓ_s - 1)!)`. -/
theorem hasRSunflower_of_lIntersecting_claim {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {n r : ℕ} {l : List ℕ}
    (hs : 1 ≤ l.length) (hchain : List.IsChain (· < ·) l) (hlt : ∀ x ∈ l, x < n)
    (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : Set.IsIntersectingOf {x | x ∈ l} (ℱ : Set (Finset α)))
    (hcard : (n.factorial : ℝ) * ((max (r - 1) (n ^ 2 - n + 1) : ℕ) : ℝ) ^ l.length /
        (intersectingFactorialProd n l : ℝ) < (#ℱ : ℝ)) :
    HasRSunflower r ℱ := by
  have hden_pos : (0 : ℝ) < (intersectingFactorialProd n l : ℝ) :=
    Nat.cast_pos.mpr (intersectingFactorialProd_pos n l)
  rw [div_lt_iff₀ hden_pos] at hcard
  have hcard_nat : n.factorial * (max (r - 1) (n ^ 2 - n + 1)) ^ l.length <
      #ℱ * intersectingFactorialProd n l := by
    exact_mod_cast hcard
  exact claim_list_ind l.length ℱ n r l rfl hs hchain hlt hℱ hInt hcard_nat

/-- **Theorem `\label{l-int}`** (`main.tex:119-123`): let `ℱ` be an `L`-intersecting, `n`-uniform
set family with `L : Finset ℕ` and `#L = s ≥ 1`, and let `m = max (r - 1) (n^2 - n + 1)`.
Then `ℱ` contains an `r`-sunflower whenever `#ℱ > 2 ^ (n * log₂(s + 1) + s * log₂(m))`. -/
theorem hasRSunflower_of_lIntersecting {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {n r : ℕ} {L : Finset ℕ}
    (hL : 1 ≤ #L) (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)))
    (hcard : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (#L + 1 : ℝ) +
        (#L : ℝ) * Real.logb 2 ((max (r - 1) (n ^ 2 - n + 1) : ℕ) : ℝ)) < (#ℱ : ℝ)) :
    HasRSunflower r ℱ := by
  set s : ℕ := #L
  set m : ℕ := max (r - 1) (n ^ 2 - n + 1)
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ n ^ 2 - n + 1 := by omega
    exact le_trans this (le_max_right _ _)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hs1_real : (0 : ℝ) < ((s : ℝ) + 1) := by positivity
  have hrhs_eq : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 ((s : ℝ) + 1) +
      (s : ℝ) * Real.logb 2 (m : ℝ)) = ((s + 1 : ℕ) : ℝ) ^ n * (m : ℝ) ^ s := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      mul_comm (n : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (s : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hs1_real,
      Real.rpow_logb (by norm_num) (by norm_num) hm_real]
    push_cast
    simp [Real.rpow_natCast]
  rw [hrhs_eq] at hcard
  have hcard_nat : (s + 1) ^ n * m ^ s < #ℱ := by
    exact_mod_cast hcard
  let L₀ : Finset ℕ := L.filter (· < n)
  have hInt₀ : Set.IsIntersectingOf (L₀ : Set ℕ) (ℱ : Set (Finset α)) := by
    intro A hA B hB hAB
    have hmem : #(A ∩ B) ∈ (L : Set ℕ) := hInt hA hB hAB
    have hlt : #(A ∩ B) < n := by
      have hsub : A ∩ B ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun hEq ↦ hAB ?_⟩
        exact Finset.eq_of_subset_of_card_le (hEq ▸ Finset.inter_subset_right)
          (by rw [hℱ hA, hℱ hB])
      have hlt' := Finset.card_lt_card hsub
      rwa [hℱ hA] at hlt'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
  by_cases hL₀ : L₀.Nonempty
  · let l : List ℕ := L₀.sort (· ≤ ·)
    have hs₀_pos : 1 ≤ l.length := by
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr hL₀
    have hs₀_le : l.length ≤ s := by
      rw [Finset.length_sort]
      exact Finset.card_le_card (Finset.filter_subset _ L)
    have hchain : List.IsChain (· < ·) l := by
      have hpw : l.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
        lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (L₀.pairwise_sort (· ≤ ·))) i j hi hj hij)
          ((List.pairwise_iff_getElem.mp (L₀.sort_nodup (· ≤ ·))) i j hi hj hij)
      exact hpw.isChain
    have hlt_l : ∀ x ∈ l, x < n := by
      intro x hx
      rw [Finset.mem_sort] at hx
      exact (Finset.mem_filter.mp hx).2
    have hInt_l : Set.IsIntersectingOf {x | x ∈ l} (ℱ : Set (Finset α)) := by
      convert hInt₀ using 1
      ext x
      simp [l, Finset.mem_sort]
    have hmult := factorial_le_pow_mul_intersectingFactorialProd hchain hlt_l
    have hpow_s : (l.length + 1) ^ n * m ^ l.length ≤ (s + 1) ^ n * m ^ s := by
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_left (by omega) n
      · exact Nat.pow_le_pow_right hm_pos hs₀_le
    have hclaim_nat : n.factorial * m ^ l.length < #ℱ * intersectingFactorialProd n l := by
      calc n.factorial * m ^ l.length
          ≤ ((l.length + 1) ^ n * intersectingFactorialProd n l) * m ^ l.length :=
            Nat.mul_le_mul_right _ hmult
        _ = (l.length + 1) ^ n * m ^ l.length * intersectingFactorialProd n l := by ring
        _ ≤ (s + 1) ^ n * m ^ s * intersectingFactorialProd n l :=
            Nat.mul_le_mul_right _ hpow_s
        _ < #ℱ * intersectingFactorialProd n l :=
            Nat.mul_lt_mul_of_pos_right hcard_nat (intersectingFactorialProd_pos n l)
    exact claim_list_ind l.length ℱ n r l rfl hs₀_pos hchain hlt_l hℱ hInt_l hclaim_nat
  · have hL₀_empty : L₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL₀
    have hℱ_le : #ℱ ≤ 1 := by
      by_contra! hgt
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hgt
      have hmem := hInt₀ hA hB hAB
      rw [hL₀_empty, Finset.coe_empty] at hmem
      exact Set.notMem_empty _ hmem
    have hpow_ge : 1 ≤ (s + 1) ^ n * m ^ s :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hm_pos)
    omega

end MainLIntersecting

end Papers.arxiv_2307_01374
