module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalçın Can Kılıç, "A New Series for
   Rogers-Ramanujan-Gordon Identities when k = 3", arXiv:2312.15677,
   https://arxiv.org/abs/2312.15677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15677.BaseAndMoves

/-!
# Forward and Backward Moves and Bijection for $a = 2$

This module formalizes the forward moves, backward moves, Example 2.2, and the full move bijection
for $rrg_{3, 2}$ (Remark 3.4):

1. **Single-step singleton moves** (`forwardSingletonMove2`, `backwardSingletonMove2`):
   - Handle both the simple shift $(c) \leftrightarrow (c + 1)$ and jumping over a maximal
     step-2 run of pairs $[c + 2, c + 2], [c + 4, c + 4], \dots, [c + 2s, c + 2s]$.
   - Prove `IsValidPairSingleton 2` preservation, exact weight change $\pm 1$, exact dual reduced
     coordinate shift ($\hat{c} \mapsto \hat{c} \pm 1$ with all other $\hat{c}'$ and all of
     $\hat{P}$ invariant), and exact two-sided invertibility.
2. **Full move bijection** (`existsUnique_of_isValidRed2`):
   exact bijection between valid $rrg_{3, 2}$ configurations $(P, S)$ and pairs $(\hat{P}, \hat{S})$
   satisfying `IsValidRed2`.
3. **Explicit verification of Example 2.2** (`example_a_eq_two`):
   explicit verification of the $18$-step backward and forward singleton move chains for
   $\lambda = 17 + 13 + 9 + 6 + 6 + 4 + 4 + 1$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_15677

/-! ### Part 1: Contiguous Pair Runs and Single-Step Singleton Moves ($a = 2$) -/

/-- Auxiliary fuel-bounded run length counting step-2 elements $x, x + 2, \dots$ in `P`. -/
def fwdRunLen2Aux (P : Finset ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, fuel + 1 => if x ∈ P then 1 + fwdRunLen2Aux P (x + 2) fuel else 0

/-- Length $s \ge 0$ of the maximal step-2 run of pairs
$c + 2, c + 4, \dots, c + 2s$ in `P` immediately above a singleton $c$. -/
def fwdRunLen2 (P : Finset ℕ) (c : ℕ) : ℕ :=
  fwdRunLen2Aux P (c + 2) (P.card + 1)

/-- Definitional formula for `fwdRunLen2`. -/
theorem fwdRunLen2_def (P : Finset ℕ) (c : ℕ) :
    fwdRunLen2 P c = fwdRunLen2Aux P (c + 2) (P.card + 1) := by
  rfl

/-- Auxiliary fuel-bounded backward run length counting step-2 elements $x, x - 2, \dots$ in
`P`. -/
def bwdRunLen2Aux (P : Finset ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, fuel + 1 => if x ∈ P then 1 + bwdRunLen2Aux P (x - 2) fuel else 0

/-- Length $s \ge 0$ of the maximal step-2 run of pairs
$c_1 - 2, c_1 - 4, \dots, c_1 - 2s$ in `P` immediately below a singleton $c_1$. -/
def bwdRunLen2 (P : Finset ℕ) (c1 : ℕ) : ℕ :=
  bwdRunLen2Aux P (c1 - 2) (P.card + 1)

/-- Definitional formula for `bwdRunLen2`. -/
theorem bwdRunLen2_def (P : Finset ℕ) (c1 : ℕ) :
    bwdRunLen2 P c1 = bwdRunLen2Aux P (c1 - 2) (P.card + 1) := by
  rfl

private lemma fwdRunLen2Aux_mem {P : Finset ℕ} {x fuel k : ℕ}
    (hk : k < fwdRunLen2Aux P x fuel) : x + 2 * k ∈ P := by
  induction fuel generalizing x k with
  | zero => simp [fwdRunLen2Aux] at hk
  | succ f ih =>
    simp only [fwdRunLen2Aux] at hk
    split_ifs at hk with hx
    · cases k with
      | zero => simpa using hx
      | succ k' =>
        have h' := ih (x := x + 2) (k := k') (by omega)
        rwa [show x + 2 * (k' + 1) = x + 2 + 2 * k' by omega]
    · omega

private lemma fwdRunLen2Aux_notMem {P : Finset ℕ} {x fuel : ℕ}
    (hfuel : fwdRunLen2Aux P x fuel < fuel) :
    x + 2 * fwdRunLen2Aux P x fuel ∉ P := by
  induction fuel generalizing x with
  | zero => omega
  | succ f ih =>
    simp only [fwdRunLen2Aux] at hfuel ⊢
    split_ifs at hfuel ⊢ with hx
    · have h' := ih (x := x + 2) (by omega)
      rwa [show x + 2 * (1 + fwdRunLen2Aux P (x + 2) f) =
        x + 2 + 2 * fwdRunLen2Aux P (x + 2) f by omega]
    · simpa using hx

private lemma fwdRunLen2Aux_eq_of_spec {P : Finset ℕ} {x fuel s : ℕ}
    (hs : s < fuel) (hmem : ∀ k < s, x + 2 * k ∈ P) (hnot : x + 2 * s ∉ P) :
    fwdRunLen2Aux P x fuel = s := by
  induction s generalizing x fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [fwdRunLen2Aux]
      have hx : x ∉ P := by simpa using hnot
      simp [hx]
  | succ s' ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [fwdRunLen2Aux]
      have hx : x ∈ P := by simpa using hmem 0 (by omega)
      simp only [hx, ↓reduceIte]
      have hrec := ih (x := x + 2) (fuel := f) (by omega)
        (fun k hk ↦ by
          rw [show x + 2 + 2 * k = x + 2 * (k + 1) by omega]
          exact hmem (k + 1) (by omega))
        (by rw [show x + 2 + 2 * s' = x + 2 * (s' + 1) by omega]; exact hnot)
      omega

/-- Exact specification of `fwdRunLen2 P c`: every `c + 2 + 2 * k` ($k < s$) lies in `P`, and
`c + 2 + 2 * s ∉ P`. -/
theorem fwdRunLen2_spec (P : Finset ℕ) (c : ℕ) :
    (∀ k < fwdRunLen2 P c, c + 2 + 2 * k ∈ P) ∧ c + 2 + 2 * fwdRunLen2 P c ∉ P := by
  have hmem : ∀ k < fwdRunLen2 P c, c + 2 + 2 * k ∈ P := fun k hk ↦ fwdRunLen2Aux_mem hk
  have hlt : fwdRunLen2 P c < P.card + 1 := by
    have hsub : (Finset.range (fwdRunLen2 P c)).image (fun k ↦ c + 2 + 2 * k) ⊆ P := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k (Finset.mem_range.mp hk)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at hcard
    omega
  exact ⟨hmem, fwdRunLen2Aux_notMem hlt⟩

/-- Uniqueness characterization of `fwdRunLen2 P c`. -/
theorem fwdRunLen2_eq_iff (P : Finset ℕ) (c s : ℕ) :
    fwdRunLen2 P c = s ↔ (∀ k < s, c + 2 + 2 * k ∈ P) ∧ c + 2 + 2 * s ∉ P := by
  constructor
  · rintro rfl; exact fwdRunLen2_spec P c
  · rintro ⟨hmem, hnot⟩
    have hsub : (Finset.range s).image (fun k ↦ c + 2 + 2 * k) ⊆ P := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k (Finset.mem_range.mp hk)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at hcard
    exact fwdRunLen2Aux_eq_of_spec (by omega) hmem hnot

private lemma bwdRunLen2Aux_mem {P : Finset ℕ} (h0 : 0 ∉ P) (h1 : 1 ∉ P) {x fuel k : ℕ}
    (hk : k < bwdRunLen2Aux P x fuel) : 2 * k + 2 ≤ x ∧ x - 2 * k ∈ P := by
  induction fuel generalizing x k with
  | zero => simp [bwdRunLen2Aux] at hk
  | succ f ih =>
    simp only [bwdRunLen2Aux] at hk
    split_ifs at hk with hx
    · have hxge : 2 ≤ x := by
        by_contra! h
        rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
        · exact h0 hx
        · exact h1 hx
      cases k with
      | zero => exact ⟨by omega, by simpa using hx⟩
      | succ k' =>
        obtain ⟨hle, hm⟩ := ih (x := x - 2) (k := k') (by omega)
        exact ⟨by omega, by rwa [show x - 2 * (k' + 1) = x - 2 - 2 * k' by omega]⟩
    · omega

private lemma bwdRunLen2Aux_notMem {P : Finset ℕ} (h0 : 0 ∉ P) (h1 : 1 ∉ P) {x fuel : ℕ}
    (hfuel : bwdRunLen2Aux P x fuel < fuel) :
    2 * bwdRunLen2Aux P x fuel ≤ x ∧ x - 2 * bwdRunLen2Aux P x fuel ∉ P := by
  induction fuel generalizing x with
  | zero => omega
  | succ f ih =>
    simp only [bwdRunLen2Aux] at hfuel ⊢
    split_ifs at hfuel ⊢ with hx
    · have hxge : 2 ≤ x := by
        by_contra! h
        rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
        · exact h0 hx
        · exact h1 hx
      obtain ⟨hle, hnot⟩ := ih (x := x - 2) (by omega)
      refine ⟨by omega, ?_⟩
      rwa [show x - 2 * (1 + bwdRunLen2Aux P (x - 2) f) =
        x - 2 - 2 * bwdRunLen2Aux P (x - 2) f by omega]
    · exact ⟨by omega, by simpa using hx⟩

private lemma bwdRunLen2Aux_eq_of_spec {P : Finset ℕ} {x fuel s : ℕ}
    (hs : s < fuel) (hmem : ∀ k < s, x - 2 * k ∈ P) (hnot : x - 2 * s ∉ P) :
    bwdRunLen2Aux P x fuel = s := by
  induction s generalizing x fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [bwdRunLen2Aux]
      have hx : x ∉ P := by simpa using hnot
      simp [hx]
  | succ s' ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [bwdRunLen2Aux]
      have hx : x ∈ P := by simpa using hmem 0 (by omega)
      simp only [hx, ↓reduceIte]
      have hrec := ih (x := x - 2) (fuel := f) (by omega)
        (fun k hk ↦ by
          rw [show x - 2 - 2 * k = x - 2 * (k + 1) by omega]
          exact hmem (k + 1) (by omega))
        (by rw [show x - 2 - 2 * s' = x - 2 * (s' + 1) by omega]; exact hnot)
      omega

/-- Exact specification of `bwdRunLen2 P c1` when `0 ∉ P` and `1 ∉ P`:
`2 * bwdRunLen2 P c1 ≤ c1 - 2`, every `c1 - 2 - 2 * k` ($k < s$) lies in `P`, and
`c1 - 2 - 2 * s ∉ P`. -/
theorem bwdRunLen2_spec {P : Finset ℕ} (h0 : 0 ∉ P) (h1 : 1 ∉ P) (c1 : ℕ) :
    2 * bwdRunLen2 P c1 ≤ c1 - 2 ∧
      (∀ k < bwdRunLen2 P c1, c1 - 2 - 2 * k ∈ P) ∧
      c1 - 2 - 2 * bwdRunLen2 P c1 ∉ P := by
  have hmem : ∀ k < bwdRunLen2 P c1, 2 * k + 2 ≤ c1 - 2 ∧ c1 - 2 - 2 * k ∈ P :=
    fun k hk ↦ bwdRunLen2Aux_mem h0 h1 hk
  have hlt : bwdRunLen2 P c1 < P.card + 1 := by
    have hsub : (Finset.range (bwdRunLen2 P c1)).image (fun k ↦ c1 - 2 - 2 * k) ⊆ P := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact (hmem k (Finset.mem_range.mp hk)).2
    have hinj : Set.InjOn (fun k ↦ c1 - 2 - 2 * k) (Finset.range (bwdRunLen2 P c1)) := by
      intro i hi j hj heq
      dsimp only at heq
      have hi' := (hmem i (Finset.mem_range.mp hi)).1
      have hj' := (hmem j (Finset.mem_range.mp hj)).1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  obtain ⟨hle, hnot⟩ := bwdRunLen2Aux_notMem h0 h1 hlt
  exact ⟨hle, fun k hk ↦ (hmem k hk).2, hnot⟩

/-- Uniqueness characterization of `bwdRunLen2 P c1` when `0 ∉ P` and `1 ∉ P`. -/
theorem bwdRunLen2_eq_iff {P : Finset ℕ} (h0 : 0 ∉ P) (h1 : 1 ∉ P) (c1 s : ℕ)
    (hs : 2 * s ≤ c1 - 2) :
    bwdRunLen2 P c1 = s ↔ (∀ k < s, c1 - 2 - 2 * k ∈ P) ∧ c1 - 2 - 2 * s ∉ P := by
  constructor
  · rintro rfl; exact (bwdRunLen2_spec h0 h1 c1).2
  · rintro ⟨hmem, hnot⟩
    have hsub : (Finset.range s).image (fun k ↦ c1 - 2 - 2 * k) ⊆ P := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k (Finset.mem_range.mp hk)
    have hinj : Set.InjOn (fun k ↦ c1 - 2 - 2 * k) (Finset.range s) := by
      intro i hi j hj heq
      dsimp only at heq
      have hi' : i < s := Finset.mem_range.mp hi
      have hj' : j < s := Finset.mem_range.mp hj
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    exact bwdRunLen2Aux_eq_of_spec (by omega) hmem hnot

/-- **Forward move on a singleton** $c \in S$ for $a = 2$:
if $s = \mathrm{fwdRunLen2}\ P\ c$, shifts the maximal step-2 pair run
$\{c + 2, c + 4, \dots, c + 2s\} \subseteq P$ down by $1$ to
$\{c + 1, c + 3, \dots, c + 2s - 1\}$ and replaces $c$ by $c + 2s + 1$ in $S$. -/
def forwardSingletonMove2 (c : ℕ) (P S : Finset ℕ) : Finset ℕ × Finset ℕ :=
  let s := fwdRunLen2 P c
  ((P \ (Finset.range s).image fun k ↦ c + 2 + 2 * k) ∪
      (Finset.range s).image (fun k ↦ c + 1 + 2 * k),
    insert (c + 2 * s + 1) (S.erase c))

/-- Definitional formula for `forwardSingletonMove2`. -/
theorem forwardSingletonMove2_def (c : ℕ) (P S : Finset ℕ) :
    forwardSingletonMove2 c P S =
      ((P \ (Finset.range (fwdRunLen2 P c)).image fun k ↦ c + 2 + 2 * k) ∪
          (Finset.range (fwdRunLen2 P c)).image (fun k ↦ c + 1 + 2 * k),
        insert (c + 2 * fwdRunLen2 P c + 1) (S.erase c)) := by
  rfl

/-- **Backward move on a singleton** $c_1 \in S$ for $a = 2$:
if $s = \mathrm{bwdRunLen2}\ P\ c_1$, shifts the maximal step-2 pair run
$\{c_1 - 2, c_1 - 4, \dots, c_1 - 2s\} \subseteq P$ up by $1$ to
$\{c_1 - 1, c_1 - 3, \dots, c_1 - 2s + 1\}$ and replaces $c_1$ by $c_1 - 1 - 2s$ in $S$. -/
def backwardSingletonMove2 (c1 : ℕ) (P S : Finset ℕ) : Finset ℕ × Finset ℕ :=
  let s := bwdRunLen2 P c1
  ((P \ (Finset.range s).image fun k ↦ c1 - 2 - 2 * k) ∪
      (Finset.range s).image (fun k ↦ c1 - 1 - 2 * k),
    insert (c1 - 1 - 2 * s) (S.erase c1))

/-- Definitional formula for `backwardSingletonMove2`. -/
theorem backwardSingletonMove2_def (c1 : ℕ) (P S : Finset ℕ) :
    backwardSingletonMove2 c1 P S =
      ((P \ (Finset.range (bwdRunLen2 P c1)).image fun k ↦ c1 - 2 - 2 * k) ∪
          (Finset.range (bwdRunLen2 P c1)).image (fun k ↦ c1 - 1 - 2 * k),
        insert (c1 - 1 - 2 * bwdRunLen2 P c1) (S.erase c1)) := by
  rfl

/-! ### Part 2: Invariance, Reduced-Coordinate Action, and Invertibility of Singleton Moves -/

private lemma mem_sdiff_union_fwd2 {P : Finset ℕ} {c s x : ℕ}
    (hmem : ∀ k < s, c + 2 + 2 * k ∈ P)
    (hnot : c + 2 + 2 * s ∉ P)
    (hPgap : ∀ x₁ ∈ P, ∀ x₂ ∈ P, x₁ < x₂ → x₁ + 2 ≤ x₂)
    (hsep : ∀ y ∈ P, y + 2 ≤ c ∨ c + 2 ≤ y) :
    x ∈ (P \ (Finset.range s).image fun k ↦ c + 2 + 2 * k) ∪
        (Finset.range s).image (fun k ↦ c + 1 + 2 * k) ↔
      (x + 2 ≤ c ∧ x ∈ P) ∨ (∃ k < s, x = c + 1 + 2 * k) ∨
        (c + 2 * s + 3 ≤ x ∧ x ∈ P) := by
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨hxP, hnotrun⟩ | ⟨k, hk, rfl⟩)
    · rcases hsep x hxP with hle | hge
      · exact Or.inl ⟨hle, hxP⟩
      · right; right
        refine ⟨?_, hxP⟩
        by_contra! hlt
        rcases show x < c + 2 + 2 * s ∨ x = c + 2 + 2 * s by omega with h1 | rfl
        · set k := (x - (c + 2)) / 2
          have hk : k < s := by omega
          have hmk : c + 2 + 2 * k ∈ P := hmem k hk
          rcases show x = c + 2 + 2 * k ∨ x = c + 2 + 2 * k + 1 by omega with heq | heq
          · exact hnotrun ⟨k, hk, heq.symm⟩
          · have := hPgap (c + 2 + 2 * k) hmk x hxP (by omega); omega
        · exact hnot hxP
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
  · rintro (⟨hle, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨hge, hxP⟩)
    · left; exact ⟨hxP, by rintro ⟨k, _, hk⟩; omega⟩
    · right; exact ⟨k, hk, rfl⟩
    · left; exact ⟨hxP, by rintro ⟨k, hk, heq⟩; omega⟩

/-- **Fundamental Theorem for Forward Singleton Moves** ($a = 2$):
if $(P, S)$ is valid ($a = 2$), $c \in S$, and every singleton $y \in S$ with $c < y$ satisfies
`redSingleton2 P c + 2 ≤ redSingleton2 P y`, then `(P', S') = forwardSingletonMove2 c P S`
satisfies:
1. `IsValidPairSingleton 2 P' S'`;
2. `P'.card = P.card`, `S'.card = S.card`, and
   `weightOfPairSingleton P' S' = weightOfPairSingleton P S + 1`;
3. `redSingleton2 P' (c + 2 * s + 1) = redSingleton2 P c + 1`,
   `redPairSet2 P' S' = redPairSet2 P S`, and
   `redSingletonSet2 P' S' = insert (redSingleton2 P c + 1)
     ((redSingletonSet2 P S).erase (redSingleton2 P c))`;
4. `backwardSingletonMove2 (c + 2 * s + 1) P' S' = (P, S)`. -/
theorem forwardSingletonMove2_spec {P S : Finset ℕ}
    (hPS : IsValidPairSingleton 2 P S) {c : ℕ} (hc : c ∈ S)
    (hroom : ∀ y ∈ S, c < y → redSingleton2 P c + 2 ≤ redSingleton2 P y) :
    let s := fwdRunLen2 P c
    let res := forwardSingletonMove2 c P S
    IsValidPairSingleton 2 res.1 res.2 ∧
      res.1.card = P.card ∧
      res.2.card = S.card ∧
      weightOfPairSingleton res.1 res.2 = weightOfPairSingleton P S + 1 ∧
      redSingleton2 res.1 (c + 2 * s + 1) = redSingleton2 P c + 1 ∧
      redPairSet2 res.1 res.2 = redPairSet2 P S ∧
      redSingletonSet2 res.1 res.2 =
        insert (redSingleton2 P c + 1) ((redSingletonSet2 P S).erase (redSingleton2 P c)) ∧
      backwardSingletonMove2 (c + 2 * s + 1) res.1 res.2 = (P, S) := by
  rcases (isValidPairSingleton_iff 2 P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, h1a⟩
  have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a; omega
  have h0P : 0 ∉ P := fun h ↦ by have := hP1 0 h; omega
  have hc1 : 1 ≤ c := hS1 c hc
  set s := fwdRunLen2 P c
  obtain ⟨hsmem, hsnot⟩ := fwdRunLen2_spec P c
  set P' := (P \ (Finset.range s).image fun k ↦ c + 2 + 2 * k) ∪
    (Finset.range s).image (fun k ↦ c + 1 + 2 * k)
  set S' := insert (c + 2 * s + 1) (S.erase c)
  have hsep_c : ∀ x ∈ P, x + 2 ≤ c ∨ c + 2 ≤ x := fun x hx ↦ hsep x hx c hc
  have hP'mem : ∀ x, x ∈ P' ↔
      (x + 2 ≤ c ∧ x ∈ P) ∨ (∃ k < s, x = c + 1 + 2 * k) ∨
        (c + 2 * s + 3 ≤ x ∧ x ∈ P) :=
    fun x ↦ mem_sdiff_union_fwd2 hsmem hsnot hPgap hsep_c
  have hc_above : ∀ y ∈ S, c < y → c + 2 * s + 2 ≤ y := by
    intro y hy hlt
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · by_contra! hbad
      have heq : y = c + 1 := by omega
      subst heq
      have hflt : P.filter (· < c + 1) = P.filter (· < c) := by
        ext x; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hx, hx1⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxc⟩ ↦ ⟨hx, by omega⟩⟩
        have := hsep x hx c hc; omega
      have hle := two_mul_card_filter_lt_le_singleton hPS h1P hc
      have hrm := hroom (c + 1) hy (by omega)
      rw [redSingleton2_def, redSingleton2_def, hflt] at hrm
      omega
    · by_contra! hbad
      by_cases h1 : y = c + 1
      · have hm0 : c + 2 ∈ P := by simpa using hsmem 0 hspos
        have := hsep (c + 2) hm0 y hy; omega
      · set k := (y - (c + 2)) / 2
        have hk : k < s := by omega
        have hmk : c + 2 + 2 * k ∈ P := hsmem k hk
        have := hsep (c + 2 + 2 * k) hmk y hy
        omega
  have hnotmemS : c + 2 * s + 1 ∉ S.erase c := by
    intro hmem
    have hy := Finset.mem_of_mem_erase hmem
    have := hc_above (c + 2 * s + 1) hy (by omega)
    omega
  have h1P' : 1 ∉ P' := by
    rw [hP'mem]; rintro (⟨_, h⟩ | ⟨k, _, h⟩ | ⟨_, h⟩)
    · exact h1P h
    · omega
    · exact h1P h
  have hvalid : IsValidPairSingleton 2 P' S' := by
    rw [isValidPairSingleton_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases (hP'mem x).mp hx with ⟨_, hxP⟩ | ⟨k, _, rfl⟩ | ⟨_, hxP⟩
      · exact hP1 x hxP
      · omega
      · exact hP1 x hxP
    · intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · omega
      · exact hS1 y (Finset.mem_of_mem_erase hy)
    · intro x₁ hx₁ x₂ hx₂ hlt
      rcases (hP'mem x₁).mp hx₁ with ⟨hle₁, hx₁P⟩ | ⟨k₁, hk₁, rfl⟩ | ⟨hge₁, hx₁P⟩ <;>
        rcases (hP'mem x₂).mp hx₂ with ⟨hle₂, hx₂P⟩ | ⟨k₂, hk₂, rfl⟩ | ⟨hge₂, hx₂P⟩
      · exact hPgap x₁ hx₁P x₂ hx₂P hlt
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact hPgap x₁ hx₁P x₂ hx₂P hlt
    · intro x hx y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · rcases (hP'mem x).mp hx with ⟨hle, _⟩ | ⟨k, hk, rfl⟩ | ⟨hge, _⟩ <;> omega
      · have hyS := Finset.mem_of_mem_erase hy
        have hyne := Finset.ne_of_mem_erase hy
        rcases (hP'mem x).mp hx with ⟨_, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨_, hxP⟩
        · exact hsep x hxP y hyS
        · rcases lt_or_gt_of_ne hyne with hlt | hgt
          · right; omega
          · have := hc_above y hyS hgt; left; omega
        · exact hsep x hxP y hyS
    · simp only [h1P', ↓reduceIte, zero_add]
      split_ifs <;> omega
  have hrun_sub : (Finset.range s).image (fun k ↦ c + 2 + 2 * k) ⊆ P := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact hsmem k (Finset.mem_range.mp hk)
  have hdisj_ins : Disjoint (P \ (Finset.range s).image fun k ↦ c + 2 + 2 * k)
      ((Finset.range s).image fun k ↦ c + 1 + 2 * k) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_sdiff] at hx1
    rcases Finset.mem_image.mp hx2 with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    cases k with
    | zero =>
      have := hsep (c + 1 + 2 * 0) hx1.1 c hc; omega
    | succ k' =>
      have hmk := hsmem k' (by omega)
      have := hPgap (c + 2 + 2 * k') hmk (c + 1 + 2 * (k' + 1)) hx1.1 (by omega)
      omega
  have hPcard : P'.card = P.card := by
    rw [Finset.card_union_of_disjoint hdisj_ins, Finset.card_sdiff_of_subset hrun_sub,
      Finset.card_image_of_injective _ (fun x y h ↦ by omega),
      Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
    have hle : s ≤ P.card := by
      have := Finset.card_le_card hrun_sub
      rwa [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at this
    omega
  have hScard : S'.card = S.card := by
    rw [Finset.card_insert_of_notMem hnotmemS, Finset.card_erase_add_one hc]
  have hred_new : redSingleton2 P' (c + 2 * s + 1) = redSingleton2 P c + 1 := by
    have hflt : P'.filter (· < c + 2 * s + 1) =
        P.filter (· < c) ∪ (Finset.range s).image (fun k ↦ c + 1 + 2 * k) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range, hP'mem]
      constructor
      · rintro ⟨(⟨hle, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨hge, _⟩), hlt'⟩
        · exact Or.inl ⟨hxP, by omega⟩
        · exact Or.inr ⟨k, hk, rfl⟩
        · omega
      · rintro (⟨hxP, hxc⟩ | ⟨k, hk, rfl⟩)
        · have := hsep x hxP c hc
          exact ⟨Or.inl ⟨by omega, hxP⟩, by omega⟩
        · exact ⟨Or.inr (Or.inl ⟨k, hk, rfl⟩), by omega⟩
    have hdisj : Disjoint (P.filter (· < c)) ((Finset.range s).image fun k ↦ c + 1 + 2 * k) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_filter] at hx1; rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩; omega
    have hcard : (P'.filter (· < c + 2 * s + 1)).card = (P.filter (· < c)).card + s := by
      rw [hflt, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
    have hle := two_mul_card_filter_lt_le_singleton hPS h1P hc
    rw [redSingleton2_def, redSingleton2_def, hcard]
    omega
  have hred_other : ∀ c₀ ∈ S.erase c, redSingleton2 P' c₀ = redSingleton2 P c₀ := by
    intro c₀ hc₀
    have hc₀S := Finset.mem_of_mem_erase hc₀
    have hc₀ne := Finset.ne_of_mem_erase hc₀
    rw [redSingleton2_def, redSingleton2_def]
    congr 2
    rcases lt_or_gt_of_ne hc₀ne with hlt | hgt
    · have hflt : P'.filter (· < c₀) = P.filter (· < c₀) := by
        ext x; simp only [Finset.mem_filter, hP'mem]
        exact ⟨fun ⟨h, hx⟩ ↦ h.elim (fun ⟨_, hP⟩ ↦ ⟨hP, hx⟩)
          (fun h' ↦ h'.elim (fun ⟨k, _, heq⟩ ↦ by omega) (fun ⟨hge, _⟩ ↦ by omega)),
          fun ⟨hP, hx⟩ ↦ ⟨Or.inl ⟨by have := hsep x hP c hc; omega, hP⟩, hx⟩⟩
      rw [hflt]
    · have habove := hc_above c₀ hc₀S hgt
      have hflt1 : P'.filter (· < c₀) =
          (P.filter (· < c₀) \ (Finset.range s).image fun k ↦ c + 2 + 2 * k) ∪
            (Finset.range s).image (fun k ↦ c + 1 + 2 * k) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
          Finset.mem_range, hP'mem]
        constructor
        · rintro ⟨(⟨hle, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨hge, hxP⟩), hxc₀⟩
          · exact Or.inl ⟨⟨hxP, hxc₀⟩, by rintro ⟨k, _, hk⟩; omega⟩
          · exact Or.inr ⟨k, hk, rfl⟩
          · exact Or.inl ⟨⟨hxP, hxc₀⟩, by rintro ⟨k, hk, heq⟩; omega⟩
        · rintro (⟨⟨hxP, hxc₀⟩, hnotrun⟩ | ⟨k, hk, rfl⟩)
          · refine ⟨?_, hxc₀⟩
            rcases hsep_c x hxP with hle | hge
            · exact Or.inl ⟨hle, hxP⟩
            · right; right
              refine ⟨?_, hxP⟩
              by_contra! hlt'
              rcases show x < c + 2 + 2 * s ∨ x = c + 2 + 2 * s by omega with h1 | rfl
              · set k := (x - (c + 2)) / 2
                have hk : k < s := by omega
                have hmk : c + 2 + 2 * k ∈ P := hsmem k hk
                rcases show x = c + 2 + 2 * k ∨ x = c + 2 + 2 * k + 1 by omega with heq | heq
                · exact hnotrun ⟨k, hk, heq.symm⟩
                · have := hPgap (c + 2 + 2 * k) hmk x hxP (by omega); omega
              · exact hsnot hxP
          · exact ⟨Or.inr (Or.inl ⟨k, hk, rfl⟩), by omega⟩
      have hsub1 : (Finset.range s).image (fun k ↦ c + 2 + 2 * k) ⊆ P.filter (· < c₀) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        exact Finset.mem_filter.mpr ⟨hsmem k hk, by omega⟩
      have hdisj1 : Disjoint (P.filter (· < c₀) \ (Finset.range s).image fun k ↦ c + 2 + 2 * k)
          ((Finset.range s).image fun k ↦ c + 1 + 2 * k) :=
        Disjoint.mono_left
          (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl _))
          hdisj_ins
      rw [hflt1, Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff_of_subset hsub1,
        Finset.card_image_of_injective _ (fun x y h ↦ by omega),
        Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
      have hle : s ≤ (P.filter (· < c₀)).card := by
        have := Finset.card_le_card hsub1
        rwa [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at this
      omega
  have hredS : redSingletonSet2 P' S' =
      insert (redSingleton2 P c + 1) ((redSingletonSet2 P S).erase (redSingleton2 P c)) := by
    ext z
    simp only [redSingletonSet2_def, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact Or.inl hred_new
      · right
        rw [hred_other y hy]
        have hyS := Finset.mem_of_mem_erase hy
        have hyne := Finset.ne_of_mem_erase hy
        refine ⟨?_, y, hyS, rfl⟩
        rcases lt_or_gt_of_ne hyne with hlt | hgt
        · have := redSingleton2_lt hPS h1P hyS hc hlt; omega
        · have := redSingleton2_lt hPS h1P hc hyS hgt; omega
    · rintro (rfl | ⟨hne, y, hyS, rfl⟩)
      · exact ⟨c + 2 * s + 1, Finset.mem_insert_self _ _, hred_new⟩
      · have hyne : y ≠ c := fun h ↦ hne (h ▸ rfl)
        have hyer : y ∈ S.erase c := Finset.mem_erase.mpr ⟨hyne, hyS⟩
        exact ⟨y, Finset.mem_insert_of_mem hyer, hred_other y hyer⟩
  have hredP : redPairSet2 P' S' = redPairSet2 P S := by
    have hSgt_lt : ∀ x, x + 2 ≤ c → (S'.filter (x < ·)).card = (S.filter (x < ·)).card := by
      intro x hxc
      have h1 : S'.filter (x < ·) = insert (c + 2 * s + 1) ((S.filter (x < ·)).erase c) := by
        ext y; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hne, hyS⟩), hxy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hyS, hxy⟩
        · rintro (rfl | ⟨hne, hyS, hxy⟩)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr ⟨hne, hyS⟩, hxy⟩
      have hc_in : c ∈ S.filter (x < ·) := Finset.mem_filter.mpr ⟨hc, by omega⟩
      have hnot_in : c + 2 * s + 1 ∉ (S.filter (x < ·)).erase c :=
        fun h ↦ hnotmemS (Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase h, (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1⟩)
      rw [h1, Finset.card_insert_of_notMem hnot_in, Finset.card_erase_add_one hc_in]
    have hSgt_gt : ∀ x, c + 2 * s + 3 ≤ x →
        (S'.filter (x < ·)).card = (S.filter (x < ·)).card := by
      intro x hx
      have h1 : S'.filter (x < ·) = S.filter (x < ·) := by
        ext y; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨_, hyS⟩), hxy⟩
          · omega
          · exact ⟨hyS, hxy⟩
        · rintro ⟨hyS, hxy⟩
          exact ⟨Or.inr ⟨by omega, hyS⟩, hxy⟩
      rw [h1]
    have hSgt_mid : ∀ k < s,
        (S'.filter (c + 1 + 2 * k < ·)).card = (S.filter (c + 2 + 2 * k < ·)).card + 1 := by
      intro k hk
      have h1 : S'.filter (c + 1 + 2 * k < ·) =
          insert (c + 2 * s + 1) (S.filter (c + 2 + 2 * k < ·)) := by
        ext y; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hne, hyS⟩), hxy⟩
          · exact Or.inl rfl
          · right
            refine ⟨hyS, ?_⟩
            have hygt : c < y := by omega
            have := hc_above y hyS hygt
            omega
        · rintro (rfl | ⟨hyS, hxy⟩)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr ⟨by omega, hyS⟩, by omega⟩
      have hnot_in : c + 2 * s + 1 ∉ S.filter (c + 2 + 2 * k < ·) := by
        intro h; rw [Finset.mem_filter] at h
        have := hc_above (c + 2 * s + 1) h.1 (by omega); omega
      rw [h1, Finset.card_insert_of_notMem hnot_in]
    ext z
    simp only [redPairSet2_def, Finset.mem_image, hP'mem]
    constructor
    · rintro ⟨x, (⟨hle, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨hge, hxP⟩), rfl⟩
      · exact ⟨x, hxP, by rw [redPair2_def, redPair2_def, hSgt_lt x hle]⟩
      · refine ⟨c + 2 + 2 * k, hsmem k hk, ?_⟩
        rw [redPair2_def, redPair2_def, hSgt_mid k hk]; omega
      · exact ⟨x, hxP, by rw [redPair2_def, redPair2_def, hSgt_gt x hge]⟩
    · rintro ⟨x, hxP, rfl⟩
      rcases hsep_c x hxP with hle | hge
      · exact ⟨x, Or.inl ⟨hle, hxP⟩, by rw [redPair2_def, redPair2_def, hSgt_lt x hle]⟩
      · by_cases hlt : x < c + 2 + 2 * s
        · set k := (x - (c + 2)) / 2
          have hk : k < s := by omega
          have hmk : c + 2 + 2 * k ∈ P := hsmem k hk
          have hxeq : x = c + 2 + 2 * k := by
            rcases show x = c + 2 + 2 * k ∨ x = c + 2 + 2 * k + 1 by omega with heq | heq
            · exact heq
            · have := hPgap (c + 2 + 2 * k) hmk x hxP (by omega); omega
          refine ⟨c + 1 + 2 * k, Or.inr (Or.inl ⟨k, hk, rfl⟩), ?_⟩
          rw [hxeq, redPair2_def, redPair2_def, hSgt_mid k hk]; omega
        · have hx3 : c + 2 * s + 3 ≤ x := by
            by_contra! hbad
            have : x = c + 2 + 2 * s := by omega
            subst this; exact hsnot hxP
          exact ⟨x, Or.inr (Or.inr ⟨hx3, hxP⟩),
            by rw [redPair2_def, redPair2_def, hSgt_gt x hx3]⟩
  have hwt : weightOfPairSingleton P' S' = weightOfPairSingleton P S + 1 := by
    rw [← weightOfPairSingleton_red2 hvalid h1P', ← weightOfPairSingleton_red2 hPS h1P,
      hredP, hredS, weightOfPairSingleton_def, weightOfPairSingleton_def]
    have hmem_r : redSingleton2 P c ∈ redSingletonSet2 P S := by
      rw [redSingletonSet2_def]; exact Finset.mem_image_of_mem _ hc
    have hnot_r : redSingleton2 P c + 1 ∉ (redSingletonSet2 P S).erase (redSingleton2 P c) := by
      intro h
      have h1 := Finset.mem_of_mem_erase h
      rw [redSingletonSet2_def] at h1
      rcases Finset.mem_image.mp h1 with ⟨y, hyS, hy⟩
      rcases lt_trichotomy y c with hlt | rfl | hgt
      · have := redSingleton2_lt hPS h1P hyS hc hlt; omega
      · omega
      · have := hroom y hyS hgt; omega
    rw [Finset.sum_insert hnot_r, ← Finset.sum_erase_add _ _ hmem_r]
    omega
  have hbwd_run : bwdRunLen2 P' (c + 2 * s + 1) = s := by
    have h0P' : 0 ∉ P' := fun h ↦ by
      have := ((isValidPairSingleton_iff 2 P' S').mp hvalid).1 0 h; omega
    rw [bwdRunLen2_eq_iff h0P' h1P' (c + 2 * s + 1) s (by omega)]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hP'mem]; exact Or.inr (Or.inl ⟨s - 1 - k, by omega, by omega⟩)
    · rw [hP'mem]; rintro (⟨h, hxP⟩ | ⟨k, _, h⟩ | ⟨h, _⟩)
      · have hx1 := hP1 _ hxP; omega
      · omega
      · omega
  have hbwd_inv : backwardSingletonMove2 (c + 2 * s + 1) P' S' = (P, S) := by
    rw [backwardSingletonMove2_def, hbwd_run]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, hP'mem]
      constructor
      · rintro (⟨(⟨_, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨_, hxP⟩), hnot_run⟩ | ⟨k, hk, rfl⟩)
        · exact hxP
        · exfalso; exact hnot_run ⟨s - 1 - k, by omega, by omega⟩
        · exact hxP
        · have := hsmem (s - 1 - k) (by omega)
          rwa [show c + 2 + 2 * (s - 1 - k) = c + 2 * s + 1 - 1 - 2 * k by omega] at this
      · intro hxP
        rcases hsep_c x hxP with hle | hge
        · exact Or.inl ⟨Or.inl ⟨hle, hxP⟩, by rintro ⟨k, hk, heq⟩; omega⟩
        · by_cases hlt : x < c + 2 + 2 * s
          · set k := (x - (c + 2)) / 2
            have hk : k < s := by omega
            have hmk : c + 2 + 2 * k ∈ P := hsmem k hk
            have hxeq : x = c + 2 + 2 * k := by
              rcases show x = c + 2 + 2 * k ∨ x = c + 2 + 2 * k + 1 by omega with heq | heq
              · exact heq
              · have := hPgap (c + 2 + 2 * k) hmk x hxP (by omega); omega
            exact Or.inr ⟨s - 1 - k, by omega, by omega⟩
          · have hx3 : c + 2 * s + 3 ≤ x := by
              by_contra! hbad
              have : x = c + 2 + 2 * s := by omega
              subst this; exact hsnot hxP
            exact Or.inl ⟨Or.inr (Or.inr ⟨hx3, hxP⟩), by rintro ⟨k, hk, heq⟩; omega⟩
    · ext y
      simp only [S', Finset.mem_insert, Finset.mem_erase]
      rw [show c + 2 * s + 1 - 1 - 2 * s = c by omega]
      constructor
      · rintro (rfl | ⟨hne, (rfl | ⟨_, hyS⟩)⟩)
        · exact hc
        · exact absurd rfl hne
        · exact hyS
      · intro hyS
        by_cases hyc : y = c
        · exact Or.inl hyc
        · right; refine ⟨?_, Or.inr ⟨hyc, hyS⟩⟩
          intro h; subst h; exact hnotmemS (Finset.mem_erase.mpr ⟨hyc, hyS⟩)
  exact ⟨hvalid, hPcard, hScard, hwt, hred_new, hredP, hredS, hbwd_inv⟩

private lemma mem_sdiff_union_bwd2 {P : Finset ℕ} {c1 s x : ℕ}
    (hsle : 2 * s + 2 ≤ c1)
    (hmem : ∀ k < s, c1 - 2 - 2 * k ∈ P)
    (hnot : c1 - 2 - 2 * s ∉ P)
    (hPgap : ∀ x₁ ∈ P, ∀ x₂ ∈ P, x₁ < x₂ → x₁ + 2 ≤ x₂)
    (hsep : ∀ y ∈ P, y + 2 ≤ c1 ∨ c1 + 2 ≤ y) :
    x ∈ (P \ (Finset.range s).image fun k ↦ c1 - 2 - 2 * k) ∪
        (Finset.range s).image (fun k ↦ c1 - 1 - 2 * k) ↔
      (x + 2 * s + 3 ≤ c1 ∧ x ∈ P) ∨ (∃ k < s, x = c1 - 1 - 2 * k) ∨
        (c1 + 2 ≤ x ∧ x ∈ P) := by
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨hxP, hnotrun⟩ | ⟨k, hk, rfl⟩)
    · rcases hsep x hxP with hle | hge
      · left; refine ⟨?_, hxP⟩
        by_contra! hgt
        rcases show x = c1 - 2 - 2 * s ∨ c1 - 2 - 2 * s < x by omega with rfl | h1
        · exact hnot hxP
        · set k := (c1 - 2 - x) / 2
          have hk : k < s := by omega
          have hmk : c1 - 2 - 2 * k ∈ P := hmem k hk
          rcases show x = c1 - 2 - 2 * k ∨ x + 1 = c1 - 2 - 2 * k by omega with heq | heq
          · exact hnotrun ⟨k, hk, heq.symm⟩
          · have := hPgap x hxP (c1 - 2 - 2 * k) hmk (by omega); omega
      · exact Or.inr (Or.inr ⟨hge, hxP⟩)
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
  · rintro (⟨hle, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨hge, hxP⟩)
    · left; exact ⟨hxP, by rintro ⟨k, hk, heq⟩; omega⟩
    · right; exact ⟨k, hk, rfl⟩
    · left; exact ⟨hxP, by rintro ⟨k, _, heq⟩; omega⟩

/-- **Fundamental Theorem for Backward Singleton Moves** ($a = 2$):
if $(P, S)$ is valid ($a = 2$), $c_1 \in S$, `2 ≤ redSingleton2 P c1`, and every singleton $y \in S$
with $y < c_1$ satisfies `redSingleton2 P y + 2 ≤ redSingleton2 P c1`, then
`(P', S') = backwardSingletonMove2 c1 P S` satisfies:
1. `IsValidPairSingleton 2 P' S'`;
2. `P'.card = P.card`, `S'.card = S.card`, and
   `weightOfPairSingleton P' S' + 1 = weightOfPairSingleton P S`;
3. `redSingleton2 P' (c1 - 1 - 2 * s) + 1 = redSingleton2 P c1`,
   `redPairSet2 P' S' = redPairSet2 P S`, and
   `redSingletonSet2 P' S' = insert (redSingleton2 P c1 - 1)
     ((redSingletonSet2 P S).erase (redSingleton2 P c1))`;
4. `forwardSingletonMove2 (c1 - 1 - 2 * s) P' S' = (P, S)`. -/
theorem backwardSingletonMove2_spec {P S : Finset ℕ}
    (hPS : IsValidPairSingleton 2 P S) {c1 : ℕ} (hc1 : c1 ∈ S)
    (hge : 2 ≤ redSingleton2 P c1)
    (hroom : ∀ y ∈ S, y < c1 → redSingleton2 P y + 2 ≤ redSingleton2 P c1) :
    let s := bwdRunLen2 P c1
    let res := backwardSingletonMove2 c1 P S
    IsValidPairSingleton 2 res.1 res.2 ∧
      res.1.card = P.card ∧
      res.2.card = S.card ∧
      weightOfPairSingleton res.1 res.2 + 1 = weightOfPairSingleton P S ∧
      redSingleton2 res.1 (c1 - 1 - 2 * s) + 1 = redSingleton2 P c1 ∧
      redPairSet2 res.1 res.2 = redPairSet2 P S ∧
      redSingletonSet2 res.1 res.2 =
        insert (redSingleton2 P c1 - 1) ((redSingletonSet2 P S).erase (redSingleton2 P c1)) ∧
      forwardSingletonMove2 (c1 - 1 - 2 * s) res.1 res.2 = (P, S) := by
  rcases (isValidPairSingleton_iff 2 P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, h1a⟩
  have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a; omega
  have h0P : 0 ∉ P := fun h ↦ by have := hP1 0 h; omega
  set s := bwdRunLen2 P c1
  obtain ⟨hsle, hsmem, hsnot⟩ := bwdRunLen2_spec h0P h1P c1
  have hs_card : s ≤ (P.filter (· < c1)).card := by
    have hsub : (Finset.range s).image (fun k ↦ c1 - 2 - 2 * k) ⊆ P.filter (· < c1) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨hsmem k hk, by omega⟩
    have hinj : Set.InjOn (fun k ↦ c1 - 2 - 2 * k) (Finset.range s) := by
      intro i hi j hj heq; dsimp only at heq
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
  have hsle_c1 : 2 * s + 2 ≤ c1 := by
    rw [redSingleton2_def] at hge
    omega
  set P' := (P \ (Finset.range s).image fun k ↦ c1 - 2 - 2 * k) ∪
    (Finset.range s).image (fun k ↦ c1 - 1 - 2 * k)
  set S' := insert (c1 - 1 - 2 * s) (S.erase c1)
  have hsep_c1 : ∀ x ∈ P, x + 2 ≤ c1 ∨ c1 + 2 ≤ x := fun x hx ↦ hsep x hx c1 hc1
  have hP'mem : ∀ x, x ∈ P' ↔
      (x + 2 * s + 3 ≤ c1 ∧ x ∈ P) ∨ (∃ k < s, x = c1 - 1 - 2 * k) ∨
        (c1 + 2 ≤ x ∧ x ∈ P) :=
    fun x ↦ mem_sdiff_union_bwd2 hsle_c1 hsmem hsnot hPgap hsep_c1
  have hc_below : ∀ y ∈ S, y < c1 → y + 2 * s + 2 ≤ c1 := by
    intro y hy hlt
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · by_contra! hbad
      have heq : c1 = y + 1 := by omega
      have hflt : P.filter (· < c1) = P.filter (· < y) := by
        ext x; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hx, hx1⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxy⟩ ↦ ⟨hx, by omega⟩⟩
        have := hsep x hx y hy; omega
      have hle := two_mul_card_filter_lt_le_singleton hPS h1P hy
      have hrm := hroom y hy hlt
      rw [redSingleton2_def, redSingleton2_def, hflt] at hrm
      omega
    · by_contra! hbad
      by_cases h1 : y = c1 - 1
      · have hm0 : c1 - 2 ∈ P := by simpa using hsmem 0 hspos
        have := hsep (c1 - 2) hm0 y hy; omega
      · by_cases h2 : y = c1 - 2 * s - 1
        · have hbot : c1 - 2 * s ∈ P := by
            have := hsmem (s - 1) (by omega)
            rwa [show c1 - 2 - 2 * (s - 1) = c1 - 2 * s by omega] at this
          have := hsep (c1 - 2 * s) hbot y hy; omega
        · set k := (c1 - 2 - y) / 2
          have hk : k < s := by omega
          have hmk : c1 - 2 - 2 * k ∈ P := hsmem k hk
          have := hsep (c1 - 2 - 2 * k) hmk y hy
          omega
  have hnotmemS : c1 - 1 - 2 * s ∉ S.erase c1 := by
    intro hmem
    have hy := Finset.mem_of_mem_erase hmem
    have hne := Finset.ne_of_mem_erase hmem
    have := hc_below (c1 - 1 - 2 * s) hy (by omega)
    omega
  have h1P' : 1 ∉ P' := by
    rw [hP'mem]; rintro (⟨_, h⟩ | ⟨k, hk, h⟩ | ⟨_, h⟩)
    · exact h1P h
    · omega
    · exact h1P h
  have hvalid : IsValidPairSingleton 2 P' S' := by
    rw [isValidPairSingleton_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases (hP'mem x).mp hx with ⟨_, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨_, hxP⟩
      · exact hP1 x hxP
      · omega
      · exact hP1 x hxP
    · intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · omega
      · exact hS1 y (Finset.mem_of_mem_erase hy)
    · intro x₁ hx₁ x₂ hx₂ hlt
      rcases (hP'mem x₁).mp hx₁ with ⟨hle₁, hx₁P⟩ | ⟨k₁, hk₁, rfl⟩ | ⟨hge₁, hx₁P⟩ <;>
        rcases (hP'mem x₂).mp hx₂ with ⟨hle₂, hx₂P⟩ | ⟨k₂, hk₂, rfl⟩ | ⟨hge₂, hx₂P⟩
      · exact hPgap x₁ hx₁P x₂ hx₂P hlt
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact hPgap x₁ hx₁P x₂ hx₂P hlt
    · intro x hx y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · rcases (hP'mem x).mp hx with ⟨hle, _⟩ | ⟨k, hk, rfl⟩ | ⟨hge, _⟩ <;> omega
      · have hyS := Finset.mem_of_mem_erase hy
        have hyne := Finset.ne_of_mem_erase hy
        rcases (hP'mem x).mp hx with ⟨_, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨_, hxP⟩
        · exact hsep x hxP y hyS
        · rcases lt_or_gt_of_ne hyne with hlt | hgt
          · have := hc_below y hyS hlt; right; omega
          · left; omega
        · exact hsep x hxP y hyS
    · simp only [h1P', ↓reduceIte, zero_add]
      split_ifs <;> omega
  have hfwd_run : fwdRunLen2 P' (c1 - 1 - 2 * s) = s := by
    rw [fwdRunLen2_eq_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hP'mem]; exact Or.inr (Or.inl ⟨s - 1 - k, by omega, by omega⟩)
    · rw [hP'mem]; rintro (⟨h, _⟩ | ⟨k, hk, h⟩ | ⟨h, _⟩) <;> omega
  have hfwd_inv : forwardSingletonMove2 (c1 - 1 - 2 * s) P' S' = (P, S) := by
    rw [forwardSingletonMove2_def, hfwd_run]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, hP'mem]
      constructor
      · rintro (⟨(⟨_, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨_, hxP⟩), hnot_run⟩ | ⟨k, hk, rfl⟩)
        · exact hxP
        · exfalso; exact hnot_run ⟨s - 1 - k, by omega, by omega⟩
        · exact hxP
        · have := hsmem (s - 1 - k) (by omega)
          rwa [show c1 - 2 - 2 * (s - 1 - k) = c1 - 1 - 2 * s + 1 + 2 * k by omega] at this
      · intro hxP
        rcases hsep_c1 x hxP with hle | hge'
        · by_cases hlt : x + 2 * s + 3 ≤ c1
          · exact Or.inl ⟨Or.inl ⟨hlt, hxP⟩, by rintro ⟨k, hk, heq⟩; omega⟩
          · have hnot_eq : x ≠ c1 - 2 - 2 * s := fun h ↦ hsnot (h ▸ hxP)
            set k := (c1 - 2 - x) / 2
            have hk : k < s := by omega
            have hmk : c1 - 2 - 2 * k ∈ P := hsmem k hk
            have hxeq : x = c1 - 2 - 2 * k := by
              rcases show x = c1 - 2 - 2 * k ∨ x + 1 = c1 - 2 - 2 * k by omega with heq | heq
              · exact heq
              · have := hPgap x hxP (c1 - 2 - 2 * k) hmk (by omega); omega
            exact Or.inr ⟨s - 1 - k, by omega, by omega⟩
        · exact Or.inl ⟨Or.inr (Or.inr ⟨hge', hxP⟩), by rintro ⟨k, hk, heq⟩; omega⟩
    · ext y
      simp only [S', Finset.mem_insert, Finset.mem_erase]
      rw [show c1 - 1 - 2 * s + 2 * s + 1 = c1 by omega]
      constructor
      · rintro (rfl | ⟨hne, (rfl | ⟨_, hyS⟩)⟩)
        · exact hc1
        · exact absurd rfl hne
        · exact hyS
      · intro hyS
        by_cases hyc : y = c1
        · exact Or.inl hyc
        · right; refine ⟨?_, Or.inr ⟨hyc, hyS⟩⟩
          intro h; subst h; exact hnotmemS (Finset.mem_erase.mpr ⟨hyc, hyS⟩)
  have hroom' : ∀ y ∈ S', c1 - 1 - 2 * s < y →
      redSingleton2 P' (c1 - 1 - 2 * s) + 2 ≤ redSingleton2 P' y := by
    intro y hy hlt
    have hflt_new : P'.filter (· < c1 - 1 - 2 * s) = P.filter (· < c1 - 1 - 2 * s) := by
      ext x; simp only [Finset.mem_filter, hP'mem]
      constructor
      · rintro ⟨(⟨_, hP⟩ | ⟨k, hk, rfl⟩ | ⟨hge', _⟩), hx⟩
        · exact ⟨hP, hx⟩
        · omega
        · omega
      · rintro ⟨hP, hx⟩
        have hne : x ≠ c1 - 2 - 2 * s := fun h ↦ hsnot (h ▸ hP)
        exact ⟨Or.inl ⟨by omega, hP⟩, hx⟩
    have hsub_new : P.filter (· < c1) =
        P.filter (· < c1 - 1 - 2 * s) ∪ (Finset.range s).image (fun k ↦ c1 - 2 - 2 * k) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hxc1⟩
        have hsep1 := hsep_c1 x hxP
        by_cases hlt' : x < c1 - 1 - 2 * s
        · exact Or.inl ⟨hxP, hlt'⟩
        · have hnot_eq : x ≠ c1 - 2 - 2 * s := fun h ↦ hsnot (h ▸ hxP)
          set k := (c1 - 2 - x) / 2
          have hk : k < s := by omega
          have hmk : c1 - 2 - 2 * k ∈ P := hsmem k hk
          have hxeq : x = c1 - 2 - 2 * k := by
            rcases show x = c1 - 2 - 2 * k ∨ x + 1 = c1 - 2 - 2 * k by omega with heq | heq
            · exact heq
            · have := hPgap x hxP (c1 - 2 - 2 * k) hmk (by omega); omega
          exact Or.inr ⟨k, hk, hxeq.symm⟩
      · rintro (⟨hxP, hlt'⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨hxP, by omega⟩
        · exact ⟨hsmem k hk, by omega⟩
    have hdisj_new : Disjoint (P.filter (· < c1 - 1 - 2 * s))
        ((Finset.range s).image fun k ↦ c1 - 2 - 2 * k) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_filter] at hx1
      rcases Finset.mem_image.mp hx2 with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk; omega
    have hinj_s : Set.InjOn (fun k ↦ c1 - 2 - 2 * k) (Finset.range s) := by
      intro i hi j hj heq; dsimp only at heq
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    have hcard_new : (P'.filter (· < c1 - 1 - 2 * s)).card + s = (P.filter (· < c1)).card := by
      rw [hflt_new, hsub_new, Finset.card_union_of_disjoint hdisj_new,
        Finset.card_image_of_injOn hinj_s, Finset.card_range]
    have hred_new_val : redSingleton2 P' (c1 - 1 - 2 * s) = redSingleton2 P c1 - 1 := by
      have := two_mul_card_filter_lt_le_singleton hPS h1P hc1
      rw [redSingleton2_def, redSingleton2_def]; omega
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · omega
    · have hyS := Finset.mem_of_mem_erase hy
      have hyne := Finset.ne_of_mem_erase hy
      have hygt : c1 < y := by
        by_contra! hle
        have := hc_below y hyS (by omega); omega
      have hcard_y : (P'.filter (· < y)).card = (P.filter (· < y)).card := by
        have hflt' : P'.filter (· < y) =
            (P.filter (· < y) \ (Finset.range s).image fun k ↦ c1 - 2 - 2 * k) ∪
              (Finset.range s).image (fun k ↦ c1 - 1 - 2 * k) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
            Finset.mem_range, hP'mem]
          constructor
          · rintro ⟨(⟨hle, hxP⟩ | ⟨k, hk, rfl⟩ | ⟨hge', hxP⟩), hxy⟩
            · exact Or.inl ⟨⟨hxP, hxy⟩, by rintro ⟨k, hk, heq⟩; omega⟩
            · exact Or.inr ⟨k, hk, rfl⟩
            · exact Or.inl ⟨⟨hxP, hxy⟩, by rintro ⟨k, hk, heq⟩; omega⟩
          · rintro (⟨⟨hxP, hxy⟩, hnotrun⟩ | ⟨k, hk, rfl⟩)
            · refine ⟨?_, hxy⟩
              rcases hsep_c1 x hxP with hle' | hge'
              · left; refine ⟨?_, hxP⟩
                by_contra! hgt'
                rcases show x = c1 - 2 - 2 * s ∨ c1 - 2 - 2 * s < x by omega with rfl | h1
                · exact hsnot hxP
                · set k := (c1 - 2 - x) / 2
                  have hk : k < s := by omega
                  have hmk : c1 - 2 - 2 * k ∈ P := hsmem k hk
                  rcases show x = c1 - 2 - 2 * k ∨ x + 1 = c1 - 2 - 2 * k by omega with heq | heq
                  · exact hnotrun ⟨k, hk, heq.symm⟩
                  · have := hPgap x hxP (c1 - 2 - 2 * k) hmk (by omega); omega
              · exact Or.inr (Or.inr ⟨hge', hxP⟩)
            · exact ⟨Or.inr (Or.inl ⟨k, hk, rfl⟩), by omega⟩
        have hsub' : (Finset.range s).image (fun k ↦ c1 - 2 - 2 * k) ⊆ P.filter (· < y) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          exact Finset.mem_filter.mpr ⟨hsmem k hk, by omega⟩
        have hdisj' : Disjoint (P.filter (· < y) \ (Finset.range s).image fun k ↦ c1 - 2 - 2 * k)
            ((Finset.range s).image fun k ↦ c1 - 1 - 2 * k) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_sdiff, Finset.mem_filter] at hx1
          rcases Finset.mem_image.mp hx2 with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          have hmk := hsmem k hk
          have := hPgap (c1 - 2 - 2 * k) hmk (c1 - 1 - 2 * k) hx1.1.1 (by omega)
          omega
        have hinj2 : Set.InjOn (fun k ↦ c1 - 1 - 2 * k) (Finset.range s) := by
          intro i hi j hj heq; dsimp only at heq
          have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
        rw [hflt', Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hsub',
          Finset.card_image_of_injOn hinj_s, Finset.card_image_of_injOn hinj2, Finset.card_range]
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_image_of_injOn hinj_s, Finset.card_range] at hle
        omega
      have hred_y : redSingleton2 P' y = redSingleton2 P y := by
        rw [redSingleton2_def, redSingleton2_def, hcard_y]
      have hlt_r := redSingleton2_lt hPS h1P hc1 hyS hygt
      omega
  obtain ⟨_, hPcard', hScard', hwt', hred_new', hredP', hredS', _⟩ :=
    forwardSingletonMove2_spec hvalid (Finset.mem_insert_self _ _) hroom'
  rw [hfwd_inv] at hPcard' hScard' hwt' hred_new' hredP' hredS'
  dsimp only at hPcard' hScard' hwt' hred_new' hredP' hredS'
  rw [hfwd_run, show c1 - 1 - 2 * s + 2 * s + 1 = c1 by omega] at hred_new'
  have hred_eq : redSingleton2 P' (c1 - 1 - 2 * s) + 1 = redSingleton2 P c1 := hred_new'.symm
  have hredS_eq : redSingletonSet2 P' S' =
      insert (redSingleton2 P c1 - 1) ((redSingletonSet2 P S).erase (redSingleton2 P c1)) := by
    rw [hredS', show redSingleton2 P' (c1 - 1 - 2 * s) = redSingleton2 P c1 - 1 by omega,
      show redSingleton2 P c1 - 1 + 1 = redSingleton2 P c1 by omega]
    have hmem' : redSingleton2 P c1 - 1 ∈ redSingletonSet2 P' S' := by
      rw [show redSingleton2 P c1 - 1 = redSingleton2 P' (c1 - 1 - 2 * s) by omega,
        redSingletonSet2_def]
      exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    have hnot' : redSingleton2 P c1 ∉ (redSingletonSet2 P' S').erase (redSingleton2 P c1 - 1) := by
      intro h
      have h1 := Finset.mem_of_mem_erase h
      rw [redSingletonSet2_def] at h1
      rcases Finset.mem_image.mp h1 with ⟨y, hyS', hy⟩
      rcases lt_trichotomy y (c1 - 1 - 2 * s) with hlt | rfl | hgt
      · have := redSingleton2_lt hvalid h1P' hyS' (Finset.mem_insert_self _ _) hlt; omega
      · omega
      · have := hroom' y hyS' hgt; omega
    rw [Finset.erase_insert hnot', Finset.insert_erase hmem']
  exact ⟨hvalid, hPcard'.symm, hScard'.symm, hwt'.symm, hred_eq, hredP'.symm, hredS_eq, hfwd_inv⟩

/-! ### Part 3: Full Forward Move Construction and Bijection ($a = 2$) -/

/-- Valid target dual reduced-coordinate pairs $(\hat{P}, \hat{S})$ for $a = 2$:
1. All elements of $\hat{S}$ are $\ge 1$;
2. All elements of $\hat{P}$ are $\ge |\hat{S}| + 2$ and have pairwise gap $\ge 2$. -/
def IsValidRed2 (rP rS : Finset ℕ) : Prop :=
  (∀ y ∈ rS, 1 ≤ y) ∧
  (∀ x ∈ rP, rS.card + 2 ≤ x) ∧
  (∀ x ∈ rP, ∀ y ∈ rP, x < y → x + 2 ≤ y)

/-- Definitional characterization of `IsValidRed2`. -/
theorem isValidRed2_iff (rP rS : Finset ℕ) :
    IsValidRed2 rP rS ↔
      (∀ y ∈ rS, 1 ≤ y) ∧
      (∀ x ∈ rP, rS.card + 2 ≤ x) ∧
      (∀ x ∈ rP, ∀ y ∈ rP, x < y → x + 2 ≤ y) := by
  rfl

/-- Every valid $rrg_{3, 2}$ configuration $(P, S)$ maps under
`(redPairSet2 P S, redSingletonSet2 P S)` into `IsValidRed2`. -/
theorem isValidRed2_of_isValidPairSingleton {P S : Finset ℕ}
    (hPS : IsValidPairSingleton 2 P S) :
    IsValidRed2 (redPairSet2 P S) (redSingletonSet2 P S) := by
  have h1a := ((isValidPairSingleton_iff 2 P S).mp hPS).2.2.2.2
  have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a; omega
  rw [isValidRed2_iff, card_redSingletonSet2 hPS h1P]
  refine ⟨?_, ?_, redPairSet2_gap hPS⟩
  · intro y hy
    rw [redSingletonSet2_def] at hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    exact one_le_redSingleton2 hPS h1P hc
  · intro x hx
    rw [redPairSet2_def] at hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact card_add_two_le_redPair2 hPS h1P hb

private lemma eq_of_redSingletonSet2_eq_base {P S : Finset ℕ}
    (hPS : IsValidPairSingleton 2 P S)
    (hredS : redSingletonSet2 P S = baseSingletons2 S.card) :
    P = redPairSet2 P S ∧ S = redSingletonSet2 P S := by
  rcases (isValidPairSingleton_iff 2 P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, h1a⟩
  have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a; omega
  have hS_lt_P : ∀ c ∈ S, ∀ b ∈ P, c < b := by
    intro c hc b hb
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · exact absurd hb (Finset.notMem_empty b)
    · set b₀ := P.min' hPne
      have hb₀ : b₀ ∈ P := Finset.min'_mem P hPne
      have hb₀_le : b₀ ≤ b := Finset.min'_le P b hb
      have hb₀_ge2 : 2 ≤ b₀ := by
        have h1' := hP1 b₀ hb₀; have : b₀ ≠ 1 := fun h ↦ h1P (h ▸ hb₀); omega
      let Slt := S.filter (· < b₀)
      have hk_le : Slt.card ≤ b₀ - 2 := by
        have hsub : Slt ⊆ Finset.Icc 1 (b₀ - 2) := by
          intro c' hc'
          rw [Finset.mem_filter] at hc'
          have hbc' := hsep b₀ hb₀ c' hc'.1
          rw [Finset.mem_Icc]; exact ⟨hS1 c' hc'.1, by omega⟩
        have hcard : Slt.card ≤ b₀ - 2 + 1 - 1 :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        omega
      have hk_eq : Slt.card = S.card := by
        by_contra! hne
        have hle : Slt.card ≤ S.card := Finset.card_filter_le S _
        have hsub : (Finset.range (Slt.card + 1)).image (fun j ↦ j + 1) ⊆
            Slt.image (redSingleton2 P) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          have hy' : j + 1 ∈ redSingletonSet2 P S := by
            rw [hredS, baseSingletons2_def]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
          rw [redSingletonSet2_def, Finset.mem_image] at hy'
          rcases hy' with ⟨c', hc'S, hc'eq⟩
          refine Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨hc'S, ?_⟩, hc'eq⟩
          by_contra! hge
          have hne' : c' ≠ b₀ := fun h ↦
            Finset.disjoint_right.mp hPS.disjoint hc'S (h ▸ hb₀)
          have hgt' : b₀ < c' := by omega
          let Plt' := P.filter (· < c')
          have hPlt'_ne : Plt'.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hgt'⟩⟩
          have hgap' : ∀ x ∈ Plt', ∀ y ∈ Plt', x < y → x + 2 ≤ y := fun x hx y hy ↦
            hPgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
          have hspan' := le_sub_min_of_gap_two hgap' hPlt'_ne
          have hmin' : b₀ ≤ Plt'.min' hPlt'_ne :=
            Finset.min'_le P _ (Finset.mem_filter.mp (Finset.min'_mem Plt' hPlt'_ne)).1
          have hmax_mem' := Finset.mem_filter.mp (Finset.max'_mem Plt' hPlt'_ne)
          have hsep' := hsep (Plt'.max' hPlt'_ne) hmax_mem'.1 c' hc'S
          have hpos' : 1 ≤ Plt'.card := Finset.Nonempty.card_pos hPlt'_ne
          have hcard_eq : (P.filter (· < c')).card = Plt'.card := rfl
          rw [redSingleton2_def, hcard_eq] at hc'eq
          omega
        have hcard1 : ((Finset.range (Slt.card + 1)).image (fun j ↦ j + 1)).card =
            Slt.card + 1 := by
          rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
        have hcard2 : (Slt.image (redSingleton2 P)).card ≤ Slt.card := Finset.card_image_le
        have := Finset.card_le_card hsub
        omega
      have hSlt_eq : Slt = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hc_in : c ∈ Slt := hSlt_eq ▸ hc
      have hc_lt : c < b₀ := (Finset.mem_filter.mp hc_in).2
      omega
  have hP_eq : P = redPairSet2 P S := by
    rw [redPairSet2_def]
    conv_lhs => rw [← Finset.image_id (s := P)]
    refine Finset.image_congr fun b hb ↦ ?_
    have hemp : S.filter (b < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc; have := hS_lt_P c hc b hb; omega
    simp [redPair2_def, hemp]
  have hS_eq : S = redSingletonSet2 P S := by
    rw [redSingletonSet2_def]
    conv_lhs => rw [← Finset.image_id (s := S)]
    refine Finset.image_congr fun c hc ↦ ?_
    have hemp : P.filter (· < c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb; have := hS_lt_P c hc b hb; omega
    simp [redSingleton2_def, hemp]
  exact ⟨hP_eq, hS_eq⟩

private lemma exists_decrementable_redSingleton2 {rS : Finset ℕ}
    (h1 : ∀ y ∈ rS, 1 ≤ y) (hne : rS ≠ baseSingletons2 rS.card) :
    ∃ y ∈ rS, 2 ≤ y ∧ y - 1 ∉ rS := by
  let bad := rS.filter fun y ↦ 2 ≤ y ∧ y - 1 ∉ rS
  by_cases hbad : bad.Nonempty
  · obtain ⟨y, hy⟩ := hbad
    rw [Finset.mem_filter] at hy
    exact ⟨y, hy.1, hy.2.1, hy.2.2⟩
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hbad
    rcases rS.eq_empty_or_nonempty with rfl | hne'
    · exact hne (by simp [baseSingletons2_def])
    · set M := rS.max' hne'
      have hM : M ∈ rS := Finset.max'_mem rS hne'
      have hdown : ∀ d < M, M - d ∈ rS := by
        intro d
        induction d with
        | zero => intro _; simpa using hM
        | succ d' ih =>
          intro hd
          have hmem : M - d' ∈ rS := ih (by omega)
          have hnot : M - d' ∉ bad := by rw [hbad]; exact Finset.notMem_empty _
          simp only [bad, Finset.mem_filter, not_and, not_not] at hnot
          have hprev : M - d' - 1 ∈ rS := hnot hmem (by omega)
          rwa [show M - (d' + 1) = M - d' - 1 by omega]
      have heqM : rS = baseSingletons2 M := by
        ext y
        rw [baseSingletons2_def, Finset.mem_image]
        constructor
        · intro hy
          have h1y := h1 y hy
          have hle := Finset.le_max' rS y hy
          exact ⟨y - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · rintro ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          have := hdown (M - 1 - j) (by omega)
          rwa [show M - (M - 1 - j) = j + 1 by omega] at this
      have hcard : rS.card = M := by rw [heqM, card_baseSingletons2]
      exact hne (by rw [hcard]; exact heqM)

/-- **Existence and Uniqueness of the Move Bijection** for $a = 2$ (Remark 3.4):
for every valid dual reduced-coordinate target `(rP, rS)` satisfying `IsValidRed2 rP rS`, there
exists a **unique** valid $rrg_{3, 2}$ pair–singleton configuration `(P, S)` with
`redPairSet2 P S = rP` and `redSingletonSet2 P S = rS`. -/
theorem existsUnique_of_isValidRed2 (rP rS : Finset ℕ) (hr : IsValidRed2 rP rS) :
    ∃! PS : Finset ℕ × Finset ℕ,
      IsValidPairSingleton 2 PS.1 PS.2 ∧
        redPairSet2 PS.1 PS.2 = rP ∧
        redSingletonSet2 PS.1 PS.2 = rS := by
  suffices h : ∀ N : ℕ, ∀ rS : Finset ℕ, (∑ y ∈ rS, y) = N → IsValidRed2 rP rS →
      ∃! PS : Finset ℕ × Finset ℕ,
        IsValidPairSingleton 2 PS.1 PS.2 ∧
          redPairSet2 PS.1 PS.2 = rP ∧
          redSingletonSet2 PS.1 PS.2 = rS from h (∑ y ∈ rS, y) rS rfl hr
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro rS hsum hrS
    rcases (isValidRed2_iff rP rS).mp hrS with ⟨h1S, hcardP, hgapP⟩
    by_cases hbase : rS = baseSingletons2 rS.card
    · refine ⟨(rP, rS), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [isValidPairSingleton_iff]
        refine ⟨fun b hb ↦ by have := hcardP b hb; omega, h1S, hgapP, fun b hb c hc ↦ ?_, ?_⟩
        · have hcm : c ∈ baseSingletons2 rS.card := hbase ▸ hc
          rw [baseSingletons2_def] at hcm
          rcases Finset.mem_image.mp hcm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          have hb_ge := hcardP b hb
          right; omega
        · have h1P : 1 ∉ rP := fun h ↦ by have := hcardP 1 h; omega
          simp only [h1P, ↓reduceIte, zero_add]
          split_ifs <;> omega
      · rw [redPairSet2_def]
        conv_rhs => rw [← Finset.image_id (s := rP)]
        refine Finset.image_congr fun b hb ↦ ?_
        have hemp : rS.filter (b < ·) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro c hc
          have hcm : c ∈ baseSingletons2 rS.card := hbase ▸ hc
          rw [baseSingletons2_def] at hcm
          rcases Finset.mem_image.mp hcm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          have := hcardP b hb; omega
        simp [redPair2_def, hemp]
      · rw [redSingletonSet2_def]
        conv_rhs => rw [← Finset.image_id (s := rS)]
        refine Finset.image_congr fun c hc ↦ ?_
        have hcm : c ∈ baseSingletons2 rS.card := hbase ▸ hc
        rw [baseSingletons2_def] at hcm
        rcases Finset.mem_image.mp hcm with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        have hemp : rP.filter (· < j + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro b hb; have := hcardP b hb; omega
        rw [redSingleton2_def, hemp]; simp
      · rintro ⟨P, S⟩ ⟨hPS, hPeq, hSeq⟩
        dsimp only at hPS hPeq hSeq
        have h1a := ((isValidPairSingleton_iff 2 P S).mp hPS).2.2.2.2
        have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a; omega
        have hcardS : S.card = rS.card := by rw [← hSeq, card_redSingletonSet2 hPS h1P]
        have hred_base : redSingletonSet2 P S = baseSingletons2 S.card := by
          rw [hSeq, hcardS]; exact hbase
        obtain ⟨hP_eq, hS_eq⟩ := eq_of_redSingletonSet2_eq_base hPS hred_base
        exact Prod.ext (hP_eq.trans hPeq) (hS_eq.trans hSeq)
    · obtain ⟨y₀, hy₀, hy₀ge, hy₀not⟩ := exists_decrementable_redSingleton2 h1S hbase
      set rS' := insert (y₀ - 1) (rS.erase y₀)
      have hnot_y : y₀ - 1 ∉ rS.erase y₀ := fun h ↦ hy₀not (Finset.mem_of_mem_erase h)
      have hcard' : rS'.card = rS.card := by
        rw [Finset.card_insert_of_notMem hnot_y, Finset.card_erase_add_one hy₀]
      have hsum' : (∑ y ∈ rS', y) < N := by
        have h1 : (∑ y ∈ rS.erase y₀, y) + y₀ = ∑ y ∈ rS, y :=
          Finset.sum_erase_add rS (fun y ↦ y) hy₀
        rw [Finset.sum_insert hnot_y, ← hsum, ← h1]
        omega
      have hrS' : IsValidRed2 rP rS' := by
        rw [isValidRed2_iff, hcard']
        refine ⟨?_, hcardP, hgapP⟩
        intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · omega
        · exact h1S y (Finset.mem_of_mem_erase hy)
      obtain ⟨⟨P', S'⟩, ⟨hPS', hP'eq, hS'eq⟩, huniq'⟩ := ih (∑ y ∈ rS', y) hsum' rS' rfl hrS'
      dsimp only at hPS' hP'eq hS'eq
      have h1a' := ((isValidPairSingleton_iff 2 P' S').mp hPS').2.2.2.2
      have h1P' : 1 ∉ P' := by by_contra h; simp [h] at h1a'; omega
      have hy'mem : y₀ - 1 ∈ redSingletonSet2 P' S' := hS'eq.symm ▸ Finset.mem_insert_self _ _
      rw [redSingletonSet2_def, Finset.mem_image] at hy'mem
      obtain ⟨c', hc'S, hc'red⟩ := hy'mem
      have hroom_fwd : ∀ y ∈ S', c' < y → redSingleton2 P' c' + 2 ≤ redSingleton2 P' y := by
        intro y hy hlt
        have hy_rS' : redSingleton2 P' y ∈ rS' :=
          hS'eq ▸ (redSingletonSet2_def P' S').symm ▸ Finset.mem_image_of_mem _ hy
        have hlt_r := redSingleton2_lt hPS' h1P' hc'S hy hlt
        rw [Finset.mem_insert] at hy_rS'
        rcases hy_rS' with heq | hyer
        · omega
        · have hyne := Finset.ne_of_mem_erase hyer
          omega
      obtain ⟨hvalid, _, _, _, _, hredP_fwd, hredS_fwd, _⟩ :=
        forwardSingletonMove2_spec hPS' hc'S hroom_fwd
      set res := forwardSingletonMove2 c' P' S'
      have hredP_res : redPairSet2 res.1 res.2 = rP := hredP_fwd.trans hP'eq
      have hredS_res : redSingletonSet2 res.1 res.2 = rS := by
        rw [hredS_fwd, hc'red, hS'eq, Finset.erase_insert hnot_y,
          show y₀ - 1 + 1 = y₀ by omega, Finset.insert_erase hy₀]
      refine ⟨res, ⟨hvalid, hredP_res, hredS_res⟩, ?_⟩
      rintro ⟨P, S⟩ ⟨hPS, hPeq, hSeq⟩
      dsimp only at hPS hPeq hSeq
      have h1a := ((isValidPairSingleton_iff 2 P S).mp hPS).2.2.2.2
      have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a; omega
      have hy0mem : y₀ ∈ redSingletonSet2 P S := hSeq.symm ▸ hy₀
      rw [redSingletonSet2_def, Finset.mem_image] at hy0mem
      obtain ⟨c1, hc1S, hc1red⟩ := hy0mem
      have hroom_bwd : ∀ y ∈ S, y < c1 → redSingleton2 P y + 2 ≤ redSingleton2 P c1 := by
        intro y hy hlt
        have hy_rS : redSingleton2 P y ∈ rS :=
          hSeq ▸ (redSingletonSet2_def P S).symm ▸ Finset.mem_image_of_mem _ hy
        have hlt_r := redSingleton2_lt hPS h1P hy hc1S hlt
        have hne : redSingleton2 P y ≠ y₀ - 1 := fun h ↦ hy₀not (h ▸ hy_rS)
        omega
      obtain ⟨hvalid_b, _, _, _, hc_red_b, hredP_b, hredS_b, hfwd_inv⟩ :=
        backwardSingletonMove2_spec hPS hc1S (by rw [hc1red]; exact hy₀ge) hroom_bwd
      set prev := backwardSingletonMove2 c1 P S
      have hprev_eq : prev = (P', S') := huniq' prev ⟨hvalid_b,
        hredP_b.trans hPeq, by rw [hredS_b, hc1red, hSeq]⟩
      have hc_eq : c1 - 1 - 2 * bwdRunLen2 P c1 = c' := by
        have h1 : c1 - 1 - 2 * bwdRunLen2 P c1 ∈ prev.2 := by
          rw [show prev.2 = insert (c1 - 1 - 2 * bwdRunLen2 P c1) (S.erase c1) by
            rw [show prev = backwardSingletonMove2 c1 P S from rfl, backwardSingletonMove2_def]]
          exact Finset.mem_insert_self _ _
        have h1' : c1 - 1 - 2 * bwdRunLen2 P c1 ∈ S' := by
          have := congrArg Prod.snd hprev_eq; rwa [this] at h1
        have hred_eq' : redSingleton2 P' (c1 - 1 - 2 * bwdRunLen2 P c1) =
            redSingleton2 P' c' := by
          have h2 : prev.1 = P' := congrArg Prod.fst hprev_eq
          rw [hc'red, ← h2]
          omega
        rcases lt_trichotomy (c1 - 1 - 2 * bwdRunLen2 P c1) c' with hlt | heq | hgt
        · have := redSingleton2_lt hPS' h1P' h1' hc'S hlt; omega
        · exact heq
        · have := redSingleton2_lt hPS' h1P' hc'S h1' hgt; omega
      have hstep_eq :
          forwardSingletonMove2 (c1 - 1 - 2 * bwdRunLen2 P c1) prev.1 prev.2 = res := by
        rw [hc_eq, congrArg Prod.fst hprev_eq, congrArg Prod.snd hprev_eq]
      exact hfwd_inv.symm.trans hstep_eq

/-! ### Part 4: Explicit Verification of Example 2.2 -/

/-- **Example 2.2**:
for $\lambda = 17 + 13 + 9 + 6 + 6 + 4 + 4 + 1$ ($P = \{4, 6\}$, $S = \{1, 9, 13, 17\}$):
1. $(P, S)$ is a valid $rrg_{3, 2}$ configuration of weight $60$ with $m = 2$ pairs and
   $n = 4$ singletons;
2. Its dual reduced coordinates are $\hat{P} = \{7, 9\}$ (pair move counts $(1, 1)$, i.e.,
   $\mu = 2 + 2$) and $\hat{S} = \{1, 5, 9, 13\}$ (singleton move counts $(9, 6, 3, 0)$,
   i.e., $\nu = 9 + 6 + 3 + 0$);
3. Applying the exact sequence of $18$ backward singleton moves ($3$ on $(9)$, $6$ on $(13)$,
   $9$ on $(17)$) reaches $(\{7, 9\}, \mathrm{baseSingletons2}\ 4)$, and applying the exact
   reverse sequence of $18$ forward singleton moves recovers $(P, S)$. -/
theorem example_a_eq_two :
    let P : Finset ℕ := {4, 6}
    let S : Finset ℕ := {1, 9, 13, 17}
    IsValidPairSingleton 2 P S ∧
      weightOfPairSingleton P S = 60 ∧
      redPairSet2 P S = {7, 9} ∧
      redSingletonSet2 P S = {1, 5, 9, 13} ∧
      (let s1 := backwardSingletonMove2 9 P S
       let s2 := backwardSingletonMove2 8 s1.1 s1.2
       let s3 := backwardSingletonMove2 3 s2.1 s2.2
       let s4 := backwardSingletonMove2 13 s3.1 s3.2
       let s5 := backwardSingletonMove2 12 s4.1 s4.2
       let s6 := backwardSingletonMove2 11 s5.1 s5.2
       let s7 := backwardSingletonMove2 10 s6.1 s6.2
       let s8 := backwardSingletonMove2 9 s7.1 s7.2
       let s9 := backwardSingletonMove2 4 s8.1 s8.2
       let s10 := backwardSingletonMove2 17 s9.1 s9.2
       let s11 := backwardSingletonMove2 16 s10.1 s10.2
       let s12 := backwardSingletonMove2 15 s11.1 s11.2
       let s13 := backwardSingletonMove2 14 s12.1 s12.2
       let s14 := backwardSingletonMove2 13 s13.1 s13.2
       let s15 := backwardSingletonMove2 12 s14.1 s14.2
       let s16 := backwardSingletonMove2 11 s15.1 s15.2
       let s17 := backwardSingletonMove2 10 s16.1 s16.2
       let s18 := backwardSingletonMove2 5 s17.1 s17.2
       s18 = ({7, 9}, baseSingletons2 4)) ∧
      (let t0 : Finset ℕ × Finset ℕ := ({7, 9}, baseSingletons2 4)
       let t1 := forwardSingletonMove2 4 t0.1 t0.2
       let t2 := forwardSingletonMove2 5 t1.1 t1.2
       let t3 := forwardSingletonMove2 10 t2.1 t2.2
       let t4 := forwardSingletonMove2 11 t3.1 t3.2
       let t5 := forwardSingletonMove2 12 t4.1 t4.2
       let t6 := forwardSingletonMove2 13 t5.1 t5.2
       let t7 := forwardSingletonMove2 14 t6.1 t6.2
       let t8 := forwardSingletonMove2 15 t7.1 t7.2
       let t9 := forwardSingletonMove2 16 t8.1 t8.2
       let t10 := forwardSingletonMove2 3 t9.1 t9.2
       let t11 := forwardSingletonMove2 4 t10.1 t10.2
       let t12 := forwardSingletonMove2 9 t11.1 t11.2
       let t13 := forwardSingletonMove2 10 t12.1 t12.2
       let t14 := forwardSingletonMove2 11 t13.1 t13.2
       let t15 := forwardSingletonMove2 12 t14.1 t14.2
       let t16 := forwardSingletonMove2 2 t15.1 t15.2
       let t17 := forwardSingletonMove2 3 t16.1 t16.2
       let t18 := forwardSingletonMove2 8 t17.1 t17.2
       t18 = (P, S)) := by
  dsimp only
  simp only [isValidPairSingleton_iff, weightOfPairSingleton_def, redPairSet2_def,
    redSingletonSet2_def, backwardSingletonMove2_def, forwardSingletonMove2_def,
    baseSingletons2_def, bwdRunLen2_def, fwdRunLen2_def,
    Finset.image_insert, Finset.image_singleton, redPair2_def, redSingleton2_def]
  decide

end Papers.arxiv_2312_15677
