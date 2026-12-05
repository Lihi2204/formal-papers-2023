module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.InsertionHelpers

/-!
# Fibonacci Prefix Reductions and Enumeration of `F_n(321, 1423, 3124)`

Shared Fibonacci prefix helpers and the Subsection 3.5 enumeration of `F_n(321, 1423, 3124)` from
Yujie Du and Philip B. Zhang, *On enumeration of pattern-avoiding Fishburn permutations*
(`arXiv:2302.13767v1`, staged in `Fishburn.tex`), proved under
standard Lean axioms:

- The shifted Fibonacci indexing `paperFib n = Nat.fib (n + 1)` (`F_0 = F_1 = 1`,
  `F_{n+2} = F_{n+1} + F_n`).
- Reusable `2 1`-prefix (`prependTwoOne`) and `3 1 4 ... (m+3) 2`-prefix (`threeOnePrefix`)
  structural lemmas shared across Subsections 3.5–3.7.
- Enumeration of `F_n^{(2)}(321, 1423, 3124)` (`prop_1423_3124_2`) and `F_n(321, 1423, 3124)`
  (`thm_1423_3124`) for `4 ≤ n`.

## Main declarations

- `Papers.arxiv_2302_13767.paperFib`, `Papers.arxiv_2302_13767.paperFib_eq`,
  `Papers.arxiv_2302_13767.paperFib_zero`, `Papers.arxiv_2302_13767.paperFib_one`,
  `Papers.arxiv_2302_13767.paperFib_add_two`: shifted Fibonacci sequence `F_n`.
- `Papers.arxiv_2302_13767.threeOnePrefix`,
  `Papers.arxiv_2302_13767.eq_threeOnePrefix_of_avoids_perm321_perm3124`: the permutation
  `3 1 4 ... (m+3) 2` and its uniqueness under `(321, 3124)`-avoidance.
- `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm1423_perm3124`:
  `|F_{m+1}^{(1)}(321, 1423, 3124)| = Nat.fib (m + 1)`.
- `Papers.arxiv_2302_13767.prop_1423_3124_2`:
  `|F_n^{(2)}(321, 1423, 3124)| = Nat.fib (n - 1) + 2` for `4 ≤ n`.
- `Papers.arxiv_2302_13767.thm_1423_3124`:
  `|F_n(321, 1423, 3124)| = Nat.fib (n + 1) + 2` for `4 ≤ n`.
- `Papers.arxiv_2302_13767.fib_first_witnesses`: concrete evaluation and sharpness witnesses on
  `Fin 3`, `Fin 4`, and `Fin 5`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`, Subsection 3.5,
  lines 658–715):
  - Shifted Fibonacci convention `F_0 = F_1 = 1`, `F_n = F_{n-1} + F_{n-2}` (line 659):
    `Papers.arxiv_2302_13767.paperFib`.
  - Unlabelled Proposition (`|F_n^{(2)}(321, 1423, 3124)| = F_{n-2} + 2`, lines 677–698):
    `Papers.arxiv_2302_13767.prop_1423_3124_2`.
  -  (`|F_n(321, 1423, 3124)| = F_n + 2`, lines 665–667 & 701–715):
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm1423_perm3124`,
    `Papers.arxiv_2302_13767.thm_1423_3124`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section PaperFibonacci

/-- The shifted Fibonacci sequence `F_n = Nat.fib (n + 1)` with `F_0 = F_1 = 1` and
`F_{n+2} = F_{n+1} + F_n`. -/
def paperFib (n : ℕ) : ℕ := Nat.fib (n + 1)

/-- Unapplied definitional characterization of `paperFib`. -/
theorem paperFib_def : paperFib = fun n ↦ Nat.fib (n + 1) := by rfl

@[simp, grind =] theorem paperFib_eq (n : ℕ) : paperFib n = Nat.fib (n + 1) := by rfl

/-- Initial value `F_0 = 1`. -/
theorem paperFib_zero : paperFib 0 = 1 := by rfl

/-- Initial value `F_1 = 1`. -/
theorem paperFib_one : paperFib 1 = 1 := by rfl

/-- Two-step Fibonacci recurrence `F_{n+2} = F_{n+1} + F_n`. -/
theorem paperFib_add_two (n : ℕ) : paperFib (n + 2) = paperFib (n + 1) + paperFib n := by
  simp only [paperFib_eq]
  change Nat.fib ((n + 1) + 2) = Nat.fib (n + 2) + Nat.fib (n + 1)
  rw [Nat.fib_add_two, add_comm]

end PaperFibonacci

section SharedFibHelpers

/-- `castPerm` preserves and reflects the Fishburn property. -/
theorem isFishburn_castPerm_iff {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) :
    (castPerm h σ).IsFishburn ↔ σ.IsFishburn := by
  subst h; rw [castPerm_refl]

/-- Cardinality split of a finset `S` along a two-valued `ℕ`-invariant `f`. -/
theorem card_filter_eq_add_of_dichotomy {α : Type*} (S : Finset α)
    (f : α → ℕ) (a b : ℕ) (hab : a ≠ b) (hmem : ∀ x ∈ S, f x = a ∨ f x = b) :
    S.card = (S.filter fun x ↦ f x = a).card + (S.filter fun x ↦ f x = b).card := by
  classical
  have hunion : S = (S.filter fun x ↦ f x = a) ∪ (S.filter fun x ↦ f x = b) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (hmem x hx).elim (fun ha ↦ Or.inl ⟨hx, ha⟩) (fun hb ↦ Or.inr ⟨hx, hb⟩),
      fun h ↦ h.elim (fun ha ↦ ha.1) (fun hb ↦ hb.1)⟩
  have hdisj : Disjoint (S.filter fun x ↦ f x = a) (S.filter fun x ↦ f x = b) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj]

private lemma card_filter_eq_add_three_of_trichotomy {α : Type*} (S : Finset α)
    (f : α → ℕ) (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmem : ∀ x ∈ S, f x = a ∨ f x = b ∨ f x = c) :
    S.card = (S.filter fun x ↦ f x = a).card + (S.filter fun x ↦ f x = b).card +
      (S.filter fun x ↦ f x = c).card := by
  classical
  have hunion : S = (S.filter fun x ↦ f x = a) ∪
      ((S.filter fun x ↦ f x = b) ∪ (S.filter fun x ↦ f x = c)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (hmem x hx).elim (fun h ↦ Or.inl ⟨hx, h⟩)
        (fun h ↦ Or.inr (h.elim (fun hb ↦ Or.inl ⟨hx, hb⟩) (fun hc ↦ Or.inr ⟨hx, hc⟩))),
      fun h ↦ h.elim (fun ha ↦ ha.1) (fun h' ↦ h'.elim (fun hb ↦ hb.1) (fun hc ↦ hc.1))⟩
  have hdisj1 : Disjoint (S.filter fun x ↦ f x = a)
      ((S.filter fun x ↦ f x = b) ∪ (S.filter fun x ↦ f x = c)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have ha := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2b | h2c
    · exact hab (ha.symm.trans (Finset.mem_filter.mp h2b).2)
    · exact hac (ha.symm.trans (Finset.mem_filter.mp h2c).2)
  have hdisj2 : Disjoint (S.filter fun x ↦ f x = b) (S.filter fun x ↦ f x = c) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hbc ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, add_assoc]

/-- If `ω₀ ∈ S` is the unique element of `S` satisfying `P`, then `(S.filter P).card = 1`. -/
theorem card_filter_eq_one_of_eq {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] (ω₀ : α)
    (hmem : ω₀ ∈ S) (hP : P ω₀) (huniq : ∀ ω ∈ S, P ω → ω = ω₀) :
    (S.filter P).card = 1 := by
  classical
  have heq : S.filter P = {ω₀} := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hS, hPω⟩ ↦ huniq ω hS hPω, fun h ↦ h ▸ ⟨hmem, hP⟩⟩
  rw [heq, Finset.card_singleton]

/-- `prependTwoOne τ` avoids `1423` iff `τ` avoids `312`. -/
theorem avoidsPattern_prependTwoOne_perm1423_iff {m : ℕ} (τ : Perm (Fin m)) :
    (prependTwoOne τ).AvoidsPattern PatternPerm.perm1423 ↔
      τ.AvoidsPattern PatternPerm.perm312 := by
  rw [perm1423_eq_directSum]
  exact avoidsPattern_prependTwoOne_directSum_one_iff τ (by decide)

/-- `prependTwoOne τ` avoids `3124` iff `τ` avoids `3124`. -/
theorem avoidsPattern_prependTwoOne_perm3124_iff {m : ℕ} (τ : Perm (Fin m)) :
    (prependTwoOne τ).AvoidsPattern PatternPerm.perm3124 ↔
      τ.AvoidsPattern PatternPerm.perm3124 :=
  avoidsPattern_prependTwoOne_iff_of_perm_head τ (by decide) (by decide) (by decide)

/-- `prependTwoOne τ` avoids `4123` iff `τ` avoids `4123`. -/
theorem avoidsPattern_prependTwoOne_perm4123_iff {m : ℕ} (τ : Perm (Fin m)) :
    (prependTwoOne τ).AvoidsPattern PatternPerm.perm4123 ↔
      τ.AvoidsPattern PatternPerm.perm4123 :=
  avoidsPattern_prependTwoOne_iff_of_perm_head τ (by decide) (by decide) (by decide)

/-- Bijection-based cardinality reduction for the `ω(0) = 1` (`π_1 = 2`) slice of
`F_{m+2}^{(2)}(321, pats)`. -/
theorem card_filter_pos2_val_zero_eq_one (m : ℕ) (pats pats' : List PatternPerm)
    (hequiv : ∀ τ : Perm (Fin m),
      prependTwoOne τ ∈ fishburnAvoiding (m + 2) (PatternPerm.perm321 :: pats) ↔
        τ ∈ fishburnAvoiding m pats') :
    ((fishburnAvoidingPos2 (m + 2) pats).filter
        fun ω ↦ (ω ⟨0, by omega⟩).val = 1).card =
      (fishburnAvoiding m pats').card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ω ↦ ⟨prependTwoOneEquiv m ⟨ω.1, by
        have hm := Finset.mem_filter.mp ω.2
        have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) pats ω.1).mp hm.1
        exact ⟨Fin.ext hm.2, h2.2⟩⟩, by
        have hm := Finset.mem_filter.mp ω.2
        have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) pats ω.1).mp hm.1
        rw [← hequiv]
        have hpr := prependTwoOne_prependTwoOneEquiv m ⟨ω.1, ⟨Fin.ext hm.2, h2.2⟩⟩
        rw [hpr]; exact h2.1⟩
      invFun := fun τ ↦ ⟨prependTwoOne τ.1, Finset.mem_filter.mpr
        ⟨(mem_fishburnAvoidingPos2_of_lt (by omega) pats _).mpr
          ⟨(hequiv τ.1).mpr τ.2, prependTwoOne_one τ.1⟩,
         congrArg Fin.val (prependTwoOne_zero τ.1)⟩⟩
      left_inv := fun ω ↦ Subtype.ext <| by
        have hm := Finset.mem_filter.mp ω.2
        have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) pats ω.1).mp hm.1
        exact prependTwoOne_prependTwoOneEquiv m ⟨ω.1, ⟨Fin.ext hm.2, h2.2⟩⟩
      right_inv := fun τ ↦ Subtype.ext <| prependTwoOne_injective <| by
        dsimp only
        exact prependTwoOne_prependTwoOneEquiv m
          ⟨prependTwoOne τ.1, prependTwoOne_zero τ.1, prependTwoOne_one τ.1⟩ }

/-- When `ω(1) = 0`, any nonzero value `v ≠ ω(0)` occurs at an index `≥ 2`. -/
theorem symm_ge_two_of_pos2 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) {v : ℕ} (hv : v < n)
    (hv0 : v ≠ 0) (hv_head : v ≠ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val) :
    2 ≤ (ω.symm ⟨v, hv⟩).val := by
  let p : Fin n := ω.symm ⟨v, hv⟩
  have hp_v : (ω p).val = v := congrArg Fin.val (ω.apply_symm_apply _)
  have h1_v : (ω ⟨1, hn⟩).val = 0 := congrArg Fin.val h1
  have hne0 : p ≠ ⟨0, Nat.zero_lt_of_lt hn⟩ :=
    fun h ↦ hv_head (hp_v.symm.trans (congrArg (fun x ↦ (ω x).val) h))
  have hne1 : p ≠ ⟨1, hn⟩ :=
    fun h ↦ hv0 (hp_v.symm.trans ((congrArg (fun x ↦ (ω x).val) h).trans h1_v))
  have h0' : p.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
  have h1' : p.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
  omega

/-- When `ω(0) = 2`, `ω(1) = 0`, and `ω(q) = 1`, every position `x ∉ {0, 1, q}` has value
`(ω x).val ≥ 3`. -/
theorem val_ge_three_of_ne {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    {q : Fin n} (h0 : (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = 2)
    (h1 : (ω ⟨1, hn⟩).val = 0) (hq : (ω q).val = 1)
    {x : Fin n} (hx0 : x ≠ ⟨0, Nat.zero_lt_of_lt hn⟩) (hx1 : x ≠ ⟨1, hn⟩) (hxq : x ≠ q) :
    3 ≤ (ω x).val := by
  have hv0 : (ω x).val ≠ 0 := fun h ↦ hx1 (ω.injective (Fin.ext (h.trans h1.symm)))
  have hv1 : (ω x).val ≠ 1 := fun h ↦ hxq (ω.injective (Fin.ext (h.trans hq.symm)))
  have hv2 : (ω x).val ≠ 2 := fun h ↦ hx0 (ω.injective (Fin.ext (h.trans h0.symm)))
  omega

end SharedFibHelpers

section ThreeOnePrefix

private def threeOnePrefixFun (m : ℕ) (x : Fin (m + 3)) : Fin (m + 3) :=
  if _ : x.val = 0 then ⟨2, by omega⟩
  else if _ : x.val = 1 then ⟨0, by omega⟩
  else if _ : x.val = m + 2 then ⟨1, by omega⟩
  else ⟨x.val + 1, by have := x.isLt; omega⟩

private def threeOnePrefixInvFun (m : ℕ) (y : Fin (m + 3)) : Fin (m + 3) :=
  if _ : y.val = 0 then ⟨1, by omega⟩
  else if _ : y.val = 1 then ⟨m + 2, by omega⟩
  else if _ : y.val = 2 then ⟨0, by omega⟩
  else ⟨y.val - 1, by have := y.isLt; omega⟩

private lemma threeOnePrefixFun_val (m : ℕ) (x : Fin (m + 3)) :
    (threeOnePrefixFun m x).val =
      if x.val = 0 then 2
      else if x.val = 1 then 0
      else if x.val = m + 2 then 1
      else x.val + 1 := by
  dsimp only [threeOnePrefixFun]; split_ifs <;> rfl

private lemma threeOnePrefixInvFun_val (m : ℕ) (y : Fin (m + 3)) :
    (threeOnePrefixInvFun m y).val =
      if y.val = 0 then 1
      else if y.val = 1 then m + 2
      else if y.val = 2 then 0
      else y.val - 1 := by
  dsimp only [threeOnePrefixInvFun]; split_ifs <;> rfl

/-- The model permutation `3 1 4 5 ... (m + 3) 2` on `Fin (m + 3)` (in 0-indexed coordinates,
`(2, 0, 3, ..., m + 2, 1)`). -/
def threeOnePrefix (m : ℕ) : Perm (Fin (m + 3)) where
  toFun := threeOnePrefixFun m
  invFun := threeOnePrefixInvFun m
  left_inv x := Fin.ext <| by
    have := x.isLt
    rw [threeOnePrefixInvFun_val, threeOnePrefixFun_val]
    by_cases hx0 : x.val = 0
    · simp [hx0]
    · by_cases hx1 : x.val = 1
      · simp [hx1]
      · by_cases hxm : x.val = m + 2
        · simp [hxm]
        · simp [hx0, hx1, hxm, show x.val + 1 ≠ 2 by omega]
  right_inv y := Fin.ext <| by
    have := y.isLt
    rw [threeOnePrefixFun_val, threeOnePrefixInvFun_val]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · by_cases hy1 : y.val = 1
      · simp [hy1, show m + 2 ≠ 1 by omega]
      · by_cases hy2 : y.val = 2
        · simp [hy2]
        · simp [hy0, hy1, hy2, show y.val - 1 ≠ 0 by omega,
            show y.val - 1 ≠ 1 by omega, show y.val - 1 ≠ m + 2 by omega]
          omega

/-- Explicit coordinate formula for `threeOnePrefix m`. -/
theorem threeOnePrefix_val (m : ℕ) (x : Fin (m + 3)) :
    (threeOnePrefix m x).val =
      if x.val = 0 then 2
      else if x.val = 1 then 0
      else if x.val = m + 2 then 1
      else x.val + 1 :=
  threeOnePrefixFun_val m x

/-- At position `0`, `threeOnePrefix m` takes value `2`. -/
theorem threeOnePrefix_zero (m : ℕ) : (threeOnePrefix m 0).val = 2 := by
  rw [threeOnePrefix_val]; simp

/-- At position `1`, `threeOnePrefix m` takes value `0`. -/
theorem threeOnePrefix_one (m : ℕ) : (threeOnePrefix m 1).val = 0 := by
  rw [threeOnePrefix_val]; simp

/-- At the last position `m + 2`, `threeOnePrefix m` takes value `1`. -/
theorem threeOnePrefix_last (m : ℕ) : (threeOnePrefix m ⟨m + 2, by omega⟩).val = 1 := by
  rw [threeOnePrefix_val]; simp

/-- Every `threeOnePrefix m` is a Fishburn permutation. -/
theorem threeOnePrefix_isFishburn (m : ℕ) : (threeOnePrefix m).IsFishburn := by
  rw [isFishburn_iff_forall]
  intro i k j hik hkj hji hikv hval
  have hj_lt : j.val < m + 3 := j.isLt
  simp only [Fin.lt_def, threeOnePrefix_val] at hkj hji hikv hval
  split_ifs at hji hikv hval <;> omega

/-- Every `threeOnePrefix m` avoids `321`. -/
theorem threeOnePrefix_avoids_perm321 (m : ℕ) :
    (threeOnePrefix m).AvoidsPattern PatternPerm.perm321 := by
  rw [avoidsPattern_perm321_iff]
  intro i j k hij hjk ⟨hkj, hji⟩
  have hk_lt : k.val < m + 3 := k.isLt
  simp only [Fin.lt_def, threeOnePrefix_val] at hij hjk hkj hji
  split_ifs at hkj hji <;> omega

/-- Every `threeOnePrefix m` avoids `1423`. -/
theorem threeOnePrefix_avoids_perm1423 (m : ℕ) :
    (threeOnePrefix m).AvoidsPattern PatternPerm.perm1423 := by
  rw [avoidsPattern_perm1423_iff]
  intro i j k l hij hjk hkl ⟨hik, hklv, hlj⟩
  have hl_lt : l.val < m + 3 := l.isLt
  simp only [Fin.lt_def, threeOnePrefix_val] at hij hjk hkl hik hklv hlj
  split_ifs at hik hklv hlj <;> omega

/-- Every `threeOnePrefix m` avoids `3124`. -/
theorem threeOnePrefix_avoids_perm3124 (m : ℕ) :
    (threeOnePrefix m).AvoidsPattern PatternPerm.perm3124 := by
  rw [avoidsPattern_perm3124_iff]
  intro i j k l hij hjk hkl ⟨hjk_v, hki, hil⟩
  have hl_lt : l.val < m + 3 := l.isLt
  simp only [Fin.lt_def, threeOnePrefix_val] at hij hjk hkl hjk_v hki hil
  split_ifs at hjk_v hki hil <;> omega

/-- Every `threeOnePrefix m` avoids `4123`. -/
theorem threeOnePrefix_avoids_perm4123 (m : ℕ) :
    (threeOnePrefix m).AvoidsPattern PatternPerm.perm4123 := by
  rw [avoidsPattern_perm4123_iff]
  intro i j k l hij hjk hkl ⟨hjk_v, hkl_v, hli⟩
  have hl_lt : l.val < m + 3 := l.isLt
  simp only [Fin.lt_def, threeOnePrefix_val] at hij hjk hkl hjk_v hkl_v hli
  split_ifs at hjk_v hkl_v hli <;> omega

/-- Any `(321, 3124)`-avoiding permutation of `Fin (m + 4)` starting with `(2, 0)` (`3 1` in
1-indexed notation) equals `threeOnePrefix (m + 1)`. -/
theorem eq_threeOnePrefix_of_avoids_perm321_perm3124 (m : ℕ) {ω : Perm (Fin (m + 4))}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h3124 : ω.AvoidsPattern PatternPerm.perm3124)
    (h0 : (ω ⟨0, by omega⟩).val = 2) (h1 : (ω ⟨1, by omega⟩).val = 0) :
    ω = threeOnePrefix (m + 1) := by
  let p₁ : Fin (m + 4) := ω.symm ⟨1, by omega⟩
  have hp₁_val : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp₁_ge2 : 2 ≤ p₁.val :=
    symm_ge_two_of_pos2 (by omega) (Fin.ext (by change (ω ⟨1, by omega⟩).val = 0; exact h1))
      (by omega) (by omega) (by rw [h0]; omega)
  have hp₁_last : p₁.val = m + 3 := by
    by_contra hne
    have hp₁_lt : p₁.val < m + 3 := by have := p₁.isLt; omega
    let l : Fin (m + 4) := ⟨m + 3, by omega⟩
    have hl_ge3 := val_ge_three_of_ne (by omega) h0 h1 hp₁_val
      (Fin.ne_of_gt (Fin.lt_def.mpr (show 0 < l.val by dsimp [l]; omega)))
      (Fin.ne_of_gt (Fin.lt_def.mpr (show 1 < l.val by dsimp [l]; omega)))
      (Fin.ne_of_gt (Fin.lt_def.mpr (show p₁.val < l.val by dsimp [l]; omega)))
    exact (avoidsPattern_perm3124_iff ω).mp h3124 ⟨0, by omega⟩ ⟨1, by omega⟩ p₁ l
      (Fin.lt_def.mpr (show 0 < 1 by omega)) (Fin.lt_def.mpr (show 1 < p₁.val by omega))
      (Fin.lt_def.mpr (show p₁.val < l.val by dsimp [l]; omega))
      ⟨Fin.lt_def.mpr (show (ω ⟨1, by omega⟩).val < (ω p₁).val by omega),
        Fin.lt_def.mpr (show (ω p₁).val < (ω ⟨0, by omega⟩).val by omega),
        Fin.lt_def.mpr (show (ω ⟨0, by omega⟩).val < (ω l).val by omega)⟩
  have hlast_val : (ω ⟨m + 3, by omega⟩).val = 1 := by
    have hpeq : p₁ = ⟨m + 3, by omega⟩ := Fin.ext hp₁_last
    rw [← hpeq]; exact hp₁_val
  have hmid_sm : ∀ i j : Fin (m + 4), 2 ≤ i.val → i < j → j.val < m + 3 → ω i < ω j := by
    intro i j hi2 hij hjl
    rcases lt_or_gt_of_ne (fun h ↦ hij.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · exfalso
      have hj_ne1 : j ≠ ⟨1, by omega⟩ :=
        Fin.ne_of_gt (Fin.lt_def.mpr (show 1 < j.val by have : i.val < j.val := hij; omega))
      have hj_nel : j ≠ ⟨m + 3, by omega⟩ := Fin.ne_of_lt (Fin.lt_def.mpr hjl)
      have hj_v0 : (ω j).val ≠ 0 := fun h ↦ hj_ne1 (ω.injective (Fin.ext (h.trans h1.symm)))
      have hj_v1 : (ω j).val ≠ 1 :=
        fun h ↦ hj_nel (ω.injective (Fin.ext (h.trans hlast_val.symm)))
      exact (avoidsPattern_perm321_iff ω).mp h321 i j ⟨m + 3, by omega⟩ hij
        (Fin.lt_def.mpr hjl)
        ⟨Fin.lt_def.mpr (show (ω ⟨m + 3, by omega⟩).val < (ω j).val by omega), hgt⟩
  have hmid_ge3 : ∀ x : Fin (m + 4), 2 ≤ x.val → x.val < m + 3 → 3 ≤ (ω x).val :=
    fun x hx2 hxm ↦ val_ge_three_of_ne (by omega) h0 h1 hlast_val
      (Fin.ne_of_gt (Fin.lt_def.mpr (show 0 < x.val by omega)))
      (Fin.ne_of_gt (Fin.lt_def.mpr (show 1 < x.val by omega)))
      (Fin.ne_of_lt (Fin.lt_def.mpr hxm))
  let f : Fin (m + 1) → Fin (m + 1) := fun i ↦
    ⟨(ω ⟨i.val + 2, by omega⟩).val - 3, by
      have := (ω ⟨i.val + 2, by omega⟩).isLt
      have := hmid_ge3 ⟨i.val + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      omega⟩
  have hf_sm : StrictMono f := fun a b hab ↦ Fin.lt_def.mpr <| by
    have ha3 := hmid_ge3 ⟨a.val + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hlt := hmid_sm ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩ (by dsimp; omega)
      (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega)) (by dsimp; omega)
    have hlt' : (ω ⟨a.val + 2, by omega⟩).val < (ω ⟨b.val + 2, by omega⟩).val := hlt
    dsimp [f]; omega
  have hmid_eq : ∀ x : Fin (m + 4), 2 ≤ x.val → x.val < m + 3 → (ω x).val = x.val + 1 := by
    intro x hx2 hxm
    let i : Fin (m + 1) := ⟨x.val - 2, by omega⟩
    have hfeq := congrArg Fin.val (congrFun hf_sm.eq_id i)
    have hx3 := hmid_ge3 x hx2 hxm
    have hidx : (⟨i.val + 2, by omega⟩ : Fin (m + 4)) = x := Fin.ext (by dsimp [i]; omega)
    dsimp [f, i] at hfeq
    rw [hidx] at hfeq
    omega
  ext x
  rw [threeOnePrefix_val]
  by_cases hx0 : x.val = 0
  · have hxeq : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hxeq, h0]; simp
  · by_cases hx1 : x.val = 1
    · have hxeq : x = ⟨1, by omega⟩ := Fin.ext hx1
      rw [hxeq, h1]; simp
    · by_cases hxm : x.val = m + 3
      · have hxeq : x = ⟨m + 3, by omega⟩ := Fin.ext hxm
        rw [hxeq, hlast_val]; simp [show m + 3 ≠ 1 by omega]
      · have hx_lt := x.isLt
        rw [hmid_eq x (by omega) (by omega)]
        simp [hx0, hx1, show x.val ≠ (m + 1) + 2 by omega]

end ThreeOnePrefix

section HeadLastHelpers

private lemma headLastPerm_avoidsPattern_perm1423 (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm1423 :=
  (headLastPerm_avoidsPattern_perm132 k).mono_right
    (by decide : PatternPerm.perm132 ≤ PatternPerm.perm1423)

private lemma headLastPerm_avoidsPattern_perm3124 (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm3124 := by
  rw [avoidsPattern_perm3124_iff]
  intro a b c d hab hbc _ ⟨hba_val, hca_val, had_val⟩
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0
    rw [ha, headLastPerm_zero] at had_val
    exact not_lt_of_ge (Fin.le_last _) had_val
  · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
    have hb_pos : 0 < b.val := lt_trans ha_pos hab
    have hc_pos : 0 < c.val := lt_trans hb_pos hbc
    rw [Fin.lt_def, val_headLastPerm_of_pos hc_pos, val_headLastPerm_of_pos ha_pos] at hca_val
    rw [Fin.lt_def, val_headLastPerm_of_pos hb_pos, val_headLastPerm_of_pos hc_pos] at hba_val
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc; omega

private lemma eq_headLastPerm_of_avoids_perm321 (m : ℕ) {ω : Perm (Fin (m + 4))}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h0 : (ω ⟨0, by omega⟩).val = m + 3) (h1 : (ω ⟨1, by omega⟩).val = 0) :
    ω = headLastPerm (m + 3) := by
  have hpos_sm : ∀ i j : Fin (m + 4), 1 ≤ i.val → i < j → ω i < ω j := by
    intro i j hi1 hij
    by_cases hi1_eq : i.val = 1
    · have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1_eq
      have hj_ne1 : j ≠ ⟨1, by omega⟩ := Fin.ne_of_gt (hieq ▸ hij)
      have hj_v0 : (ω j).val ≠ 0 := fun h ↦ hj_ne1 (ω.injective (Fin.ext (h.trans h1.symm)))
      rw [Fin.lt_def, hieq, h1]; exact Nat.pos_of_ne_zero hj_v0
    · rcases lt_or_gt_of_ne (fun h ↦ hij.ne (ω.injective h)) with hlt | hgt
      · exact hlt
      · exfalso
        have hi_ne0 : i ≠ ⟨0, by omega⟩ := Fin.ne_of_gt (Fin.lt_def.mpr (show 0 < i.val by omega))
        have hi_lt : (ω i).val < m + 3 := by
          have := (ω i).isLt
          have hne : (ω i).val ≠ m + 3 := fun h ↦ hi_ne0 (ω.injective (Fin.ext (h.trans h0.symm)))
          omega
        exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ i j
          (Fin.lt_def.mpr (show 0 < i.val by omega)) hij
          ⟨hgt, Fin.lt_def.mpr (by rw [h0]; exact hi_lt)⟩
  let f : Fin (m + 3) → Fin (m + 3) := fun i ↦
    ⟨(ω i.succ).val, by
      have hi_ne0 : i.succ ≠ ⟨0, by omega⟩ := Fin.ne_of_gt (Fin.lt_def.mpr (by simp))
      have hne : (ω i.succ).val ≠ m + 3 :=
        fun h ↦ hi_ne0 (ω.injective (Fin.ext (h.trans h0.symm)))
      have := (ω i.succ).isLt; omega⟩
  have hf_sm : StrictMono f := fun a b hab ↦
    Fin.lt_def.mpr (hpos_sm a.succ b.succ (by simp) (Fin.succ_lt_succ_iff.mpr hab))
  ext x
  cases x using Fin.cases with
  | zero =>
    have hz : (0 : Fin (m + 4)) = ⟨0, by omega⟩ := rfl
    rw [headLastPerm_zero, Fin.val_last, hz, h0]
  | succ i =>
    have hfeq := congrArg Fin.val (congrFun hf_sm.eq_id i)
    rw [headLastPerm_succ, Fin.val_castSucc]; exact hfeq

end HeadLastHelpers

section EnumeratingPerm1423Perm3124

/-- Direct-sum reduction `|F_{m+1}^{(1)}(321, 1423, 3124)| = Nat.fib (m + 1)`. -/
theorem card_fishburnAvoidingPos1_perm1423_perm3124 (m : ℕ) :
    (fishburnAvoidingPos1 (m + 1) [PatternPerm.perm1423, PatternPerm.perm3124]).card =
      Nat.fib (m + 1) := by
  have hdir := card_fishburnAvoidingPos1_succ_directSum_one_of_le m
    PatternPerm.perm312 PatternPerm.perm3124 (by decide) perm312_le_perm3124
  rw [← perm1423_eq_directSum] at hdir
  exact hdir.trans (card_fishburnAvoiding_perm321_perm312 m)

/-- For `4 ≤ n`, `|F_n^{(2)}(321, 1423, 3124)| = Nat.fib (n - 1) + 2`. -/
theorem prop_1423_3124_2 {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoidingPos2 n [PatternPerm.perm1423, PatternPerm.perm3124]).card =
      Nat.fib (n - 1) + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : m + 4 - 1 = m + 3 := by omega
  rw [hsub]
  let S := fishburnAvoidingPos2 (m + 4) [PatternPerm.perm1423, PatternPerm.perm3124]
  have htri : ∀ ω ∈ S, (ω ⟨0, by omega⟩).val = 1 ∨ (ω ⟨0, by omega⟩).val = 2 ∨
      (ω ⟨0, by omega⟩).val = m + 3 := by
    intro ω hω
    have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega)
      [PatternPerm.perm1423, PatternPerm.perm3124] ω).mp hω
    have h1 := hmem.2
    rw [mem_fishburnAvoiding_triple] at hmem
    rcases hmem.1 with ⟨_, h321, h1423, h3124⟩
    have hk_pos : 1 ≤ (ω ⟨0, by omega⟩).val := by
      by_contra hlt
      have hz : ω ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (show (ω ⟨0, by omega⟩).val = 0 by omega)
      have heq := congrArg Fin.val (ω.injective (hz.trans h1.symm))
      change 0 = 1 at heq; omega
    by_contra hnot
    have hk_ge3 : 3 ≤ (ω ⟨0, by omega⟩).val := by omega
    have hk_lt : (ω ⟨0, by omega⟩).val < m + 3 := by
      have := (ω ⟨0, by omega⟩).isLt; omega
    let p₁ : Fin (m + 4) := ω.symm ⟨1, by omega⟩
    let pₘ : Fin (m + 4) := ω.symm ⟨(ω ⟨0, by omega⟩).val - 1, by omega⟩
    let pₙ : Fin (m + 4) := ω.symm ⟨m + 3, by omega⟩
    have hp₁_v : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
    have hpₘ_v : (ω pₘ).val = (ω ⟨0, by omega⟩).val - 1 := congrArg Fin.val (ω.apply_symm_apply _)
    have hpₙ_v : (ω pₙ).val = m + 3 := congrArg Fin.val (ω.apply_symm_apply _)
    have h1v : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h1
    have hp₁_ge2 : 2 ≤ p₁.val :=
      symm_ge_two_of_pos2 (by omega) h1 (by omega) (by omega) (by omega)
    have hpₘ_ge2 : 2 ≤ pₘ.val :=
      symm_ge_two_of_pos2 (by omega) h1 (by omega) (by omega) (by omega)
    have hpₙ_ge2 : 2 ≤ pₙ.val :=
      symm_ge_two_of_pos2 (by omega) h1 (by omega) (by omega) (by omega)
    have hp₁ₘ : p₁ < pₘ := by
      have hne : p₁ ≠ pₘ := fun h ↦ by
        have := congrArg (fun x ↦ (ω x).val) h; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso
        exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ pₘ p₁
          (Fin.lt_def.mpr (show 0 < pₘ.val by omega)) hgt
          ⟨Fin.lt_def.mpr (show (ω p₁).val < (ω pₘ).val by omega),
            Fin.lt_def.mpr (show (ω pₘ).val < (ω ⟨0, by omega⟩).val by omega)⟩
    have hpₙ₁_ne : pₙ ≠ p₁ := fun h ↦ by
      have := congrArg (fun x ↦ (ω x).val) h; omega
    rcases lt_or_gt_of_ne hpₙ₁_ne with hpₙ₁ | hp₁ₙ
    · exact (avoidsPattern_perm1423_iff ω).mp h1423 ⟨1, by omega⟩ pₙ p₁ pₘ
        (Fin.lt_def.mpr (show 1 < pₙ.val by omega)) hpₙ₁ hp₁ₘ
        ⟨Fin.lt_def.mpr (show (ω ⟨1, by omega⟩).val < (ω p₁).val by omega),
          Fin.lt_def.mpr (show (ω p₁).val < (ω pₘ).val by omega),
          Fin.lt_def.mpr (show (ω pₘ).val < (ω pₙ).val by omega)⟩
    · exact (avoidsPattern_perm3124_iff ω).mp h3124 ⟨0, by omega⟩ ⟨1, by omega⟩ p₁ pₙ
        (Fin.lt_def.mpr (show 0 < 1 by omega)) (Fin.lt_def.mpr (show 1 < p₁.val by omega)) hp₁ₙ
        ⟨Fin.lt_def.mpr (show (ω ⟨1, by omega⟩).val < (ω p₁).val by omega),
          Fin.lt_def.mpr (show (ω p₁).val < (ω ⟨0, by omega⟩).val by omega),
          Fin.lt_def.mpr (show (ω ⟨0, by omega⟩).val < (ω pₙ).val by omega)⟩
  have hpart := card_filter_eq_add_three_of_trichotomy S (fun ω ↦ (ω ⟨0, by omega⟩).val)
    1 2 (m + 3) (by omega) (by omega) (by omega) htri
  have hc1 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = 1).card = Nat.fib (m + 3) := by
    have heq := card_filter_pos2_val_zero_eq_one (m + 2)
      [PatternPerm.perm1423, PatternPerm.perm3124] [PatternPerm.perm321, PatternPerm.perm312]
      fun τ ↦ by
        rw [mem_fishburnAvoiding_triple, mem_fishburnAvoiding_pair,
          isFishburn_prependTwoOne_iff, avoidsPattern_prependTwoOne_perm321_iff,
          avoidsPattern_prependTwoOne_perm1423_iff, avoidsPattern_prependTwoOne_perm3124_iff]
        exact ⟨fun ⟨hf, h321, h312, _⟩ ↦ ⟨hf, h321, h312⟩,
          fun ⟨hf, h321, h312⟩ ↦ ⟨hf, h321, h312, h312.mono_right perm312_le_perm3124⟩⟩
    exact heq.trans (card_fishburnAvoiding_perm321_perm312 (m + 2))
  have hc2 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = 2).card = 1 := by
    refine card_filter_eq_one_of_eq S (fun ω ↦ (ω ⟨0, by omega⟩).val = 2)
      (threeOnePrefix (m + 1)) ?_ (threeOnePrefix_zero (m + 1)) ?_
    · rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
      exact ⟨⟨threeOnePrefix_isFishburn _, threeOnePrefix_avoids_perm321 _,
        threeOnePrefix_avoids_perm1423 _, threeOnePrefix_avoids_perm3124 _⟩,
        Fin.ext (threeOnePrefix_one (m + 1))⟩
    · intro ω hω h0
      have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega)
        [PatternPerm.perm1423, PatternPerm.perm3124] ω).mp hω
      exact eq_threeOnePrefix_of_avoids_perm321_perm3124 m
        (mem_fishburnAvoiding_triple.mp hmem.1).2.1
        (mem_fishburnAvoiding_triple.mp hmem.1).2.2.2 h0 (congrArg Fin.val hmem.2)
  have hc3 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = m + 3).card = 1 := by
    refine card_filter_eq_one_of_eq S (fun ω ↦ (ω ⟨0, by omega⟩).val = m + 3)
      (headLastPerm (m + 3)) ?_ ?_ ?_
    · rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
      refine ⟨⟨headLastPerm_isFishburn _, headLastPerm_avoidsPattern_perm321 _,
        headLastPerm_avoidsPattern_perm1423 _, headLastPerm_avoidsPattern_perm3124 _⟩, ?_⟩
      change headLastPerm (m + 3) (0 : Fin (m + 3)).succ = 0
      rw [headLastPerm_succ]; rfl
    · change (headLastPerm (m + 3) 0).val = m + 3
      rw [headLastPerm_zero, Fin.val_last]
    · intro ω hω h0
      have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega)
        [PatternPerm.perm1423, PatternPerm.perm3124] ω).mp hω
      exact eq_headLastPerm_of_avoids_perm321 m (mem_fishburnAvoiding_triple.mp hmem.1).2.1 h0
        (congrArg Fin.val hmem.2)
  change S.card = Nat.fib (m + 3) + 2
  rw [hpart, hc1, hc2, hc3]

/-- For `4 ≤ n`, `|F_n(321, 1423, 3124)| = Nat.fib (n + 1) + 2`. -/
theorem thm_1423_3124 {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm3124]).card =
      Nat.fib (n + 1) + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_fishburnAvoiding_perm321_eq_add (by omega)
      [PatternPerm.perm1423, PatternPerm.perm3124],
    card_fishburnAvoidingPos1_perm1423_perm3124 (m + 3)]
  have hpos2 := prop_1423_3124_2 (by omega : 4 ≤ m + 4)
  have hsub : m + 4 - 1 = m + 3 := by omega
  rw [hsub] at hpos2
  rw [hpos2, ← add_assoc, add_comm (Nat.fib (m + 4)) (Nat.fib (m + 3)), ← Nat.fib_add_two]

end EnumeratingPerm1423Perm3124

section NonVacuityWitnesses

/-- Concrete small-length verification and lower-bound sharpness witnesses on `Fin 3`, `Fin 4`,
and `Fin 5` (for `n = 3`, `|F_3(321, 1423, 3124)| = 4 ≠ 5 = Nat.fib 4 + 2`). -/
theorem fib_first_witnesses :
    (fishburnAvoiding 3 [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm3124]).card =
        4 ∧
      (fishburnAvoidingPos1 4 [PatternPerm.perm1423, PatternPerm.perm3124]).card = 3 ∧
      (fishburnAvoidingPos2 4 [PatternPerm.perm1423, PatternPerm.perm3124]).card = 4 ∧
      (fishburnAvoiding 4
          [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm3124]).card = 7 ∧
      (fishburnAvoidingPos2 5 [PatternPerm.perm1423, PatternPerm.perm3124]).card = 5 ∧
      (fishburnAvoiding 5
          [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm3124]).card = 10 ∧
      threeOnePrefix 2 ∈ fishburnAvoidingPos2 5 [PatternPerm.perm1423, PatternPerm.perm3124] := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · rw [prop_1423_3124_2 (by omega)]; decide
  · rw [thm_1423_3124 (by omega)]; decide

end NonVacuityWitnesses

end Papers.arxiv_2302_13767
