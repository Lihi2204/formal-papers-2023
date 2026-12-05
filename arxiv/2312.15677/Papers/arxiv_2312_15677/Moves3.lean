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
# Forward and Backward Moves and Bijection for $a = 3$ and $a = 1$

This module formalizes the forward moves, backward moves, Example 2.1 (`\label{ex:a=3}`),
and the full move bijection for $rrg_{3, 3}$ (Theorem 3.1 Steps 2–3, `arxiv.tex:418-449`)
and $rrg_{3, 1}$ (Remark 3.3, `arxiv.tex:454-456`):

1. **Single-step pair moves** (`forwardPairMove3`, `backwardPairMove3`):
   - Handle both Case (a) (simple shift $[b, b] \leftrightarrow [b + 1, b + 1]$) and Case (b)
     (jumping over a maximal contiguous singleton run $(b + 2), \dots, (b + s)$).
   - Prove `IsValidPairSingleton` preservation, exact weight change $\pm 2$, exact reduced
     coordinate shift ($\tilde{b} \mapsto \tilde{b} \pm 1$ with all other $\tilde{b}'$ and all
     of $\tilde{S}$ invariant), and exact two-sided invertibility.
2. **Example 2.1** (`\label{ex:a=3}`, `arxiv.tex:247-305`):
   explicit verification of the backward and forward move chains for
   $\lambda = 14 + 14 + 11 + 10 + 7 + 7 + 5 + 5 + 2 + 1$.
3. **Full move bijection** (`forwardBuild3` and `redCoordMap3`):
   exact bijection between valid $rrg_{3, 3}$ (resp. $rrg_{3, 1}$) configurations $(P, S)$ with
   $|P| = m$, $|S| = n$ and pairs $(\tilde{P}, \tilde{S})$ where $\tilde{P} \subseteq [L, \infty)$
   has cardinality $m$ and pairwise gap $\ge 2$, and $\tilde{S} \subseteq [2m + L, \infty)$ has
   cardinality $n$ ($L = 1$ for $a = 3$, $L = 2$ for $a = 1$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_15677

/-! ### Part 1: Contiguous Singleton Runs and Single-Step Pair Moves ($a \in \{1, 3\}$) -/

/-- Auxiliary fuel-bounded run length counting consecutive elements $x, x+1, \dots$ in `S`. -/
def fwdRunLen3Aux (S : Finset ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, fuel + 1 => if x ∈ S then 1 + fwdRunLen3Aux S (x + 1) fuel else 0

/-- Length $r \ge 0$ of the maximal contiguous run of singletons $b + 2, b + 3, \dots, b + 1 + r$
in `S` immediately above a pair $b$. Case (a) of `arxiv.tex:424` is $r = 0$; Case (b) of
`arxiv.tex:425-428` is $r = s - 1 \ge 1$. -/
def fwdRunLen3 (S : Finset ℕ) (b : ℕ) : ℕ :=
  fwdRunLen3Aux S (b + 2) (S.card + 1)

/-- Definitional formula for `fwdRunLen3`. -/
theorem fwdRunLen3_def (S : Finset ℕ) (b : ℕ) :
    fwdRunLen3 S b = fwdRunLen3Aux S (b + 2) (S.card + 1) := by
  rfl

/-- Auxiliary fuel-bounded backward run length counting consecutive elements $x, x-1, \dots$ in
`S`. -/
def bwdRunLen3Aux (S : Finset ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, fuel + 1 => if x ∈ S then 1 + bwdRunLen3Aux S (x - 1) fuel else 0

/-- Length $r \ge 0$ of the maximal contiguous run of singletons $b_1 - 2, b_1 - 3, \dots,
b_1 - 1 - r$ in `S` immediately below a pair $b_1$. Case (a) of `arxiv.tex:437` is $r = 0$;
Case (b) of `arxiv.tex:438-441` is $r = s \ge 1$. -/
def bwdRunLen3 (S : Finset ℕ) (b1 : ℕ) : ℕ :=
  bwdRunLen3Aux S (b1 - 2) (S.card + 1)

/-- Definitional formula for `bwdRunLen3`. -/
theorem bwdRunLen3_def (S : Finset ℕ) (b1 : ℕ) :
    bwdRunLen3 S b1 = bwdRunLen3Aux S (b1 - 2) (S.card + 1) := by
  rfl

private lemma fwdRunLen3Aux_mem {S : Finset ℕ} {x fuel k : ℕ}
    (hk : k < fwdRunLen3Aux S x fuel) : x + k ∈ S := by
  induction fuel generalizing x k with
  | zero => simp [fwdRunLen3Aux] at hk
  | succ f ih =>
    simp only [fwdRunLen3Aux] at hk
    split_ifs at hk with hx
    · cases k with
      | zero => simpa using hx
      | succ k' =>
        have h' := ih (x := x + 1) (k := k') (by omega)
        rwa [show x + (k' + 1) = x + 1 + k' by omega]
    · omega

private lemma fwdRunLen3Aux_le {S : Finset ℕ} {x fuel : ℕ} :
    fwdRunLen3Aux S x fuel ≤ fuel := by
  induction fuel generalizing x with
  | zero => simp [fwdRunLen3Aux]
  | succ f ih =>
    simp only [fwdRunLen3Aux]
    split_ifs
    · have := ih (x := x + 1); omega
    · omega

private lemma fwdRunLen3Aux_notMem {S : Finset ℕ} {x fuel : ℕ}
    (hfuel : fwdRunLen3Aux S x fuel < fuel) :
    x + fwdRunLen3Aux S x fuel ∉ S := by
  induction fuel generalizing x with
  | zero => omega
  | succ f ih =>
    simp only [fwdRunLen3Aux] at hfuel ⊢
    split_ifs at hfuel ⊢ with hx
    · have h' := ih (x := x + 1) (by omega)
      rwa [show x + (1 + fwdRunLen3Aux S (x + 1) f) = x + 1 + fwdRunLen3Aux S (x + 1) f by omega]
    · simpa using hx

private lemma fwdRunLen3Aux_eq_of_spec {S : Finset ℕ} {x fuel r : ℕ}
    (hr : r < fuel) (hmem : ∀ k < r, x + k ∈ S) (hnot : x + r ∉ S) :
    fwdRunLen3Aux S x fuel = r := by
  induction r generalizing x fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [fwdRunLen3Aux]
      have hx : x ∉ S := by simpa using hnot
      simp [hx]
  | succ r' ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [fwdRunLen3Aux]
      have hx : x ∈ S := by simpa using hmem 0 (by omega)
      simp only [hx, ↓reduceIte]
      have hrec := ih (x := x + 1) (fuel := f) (by omega)
        (fun k hk ↦ by rw [show x + 1 + k = x + (k + 1) by omega]; exact hmem (k + 1) (by omega))
        (by rw [show x + 1 + r' = x + (r' + 1) by omega]; exact hnot)
      omega

/-- Exact specification of `fwdRunLen3 S b`: every `b + 2 + k` ($k < r$) lies in `S`, and
`b + 2 + r ∉ S`. -/
theorem fwdRunLen3_spec (S : Finset ℕ) (b : ℕ) :
    (∀ k < fwdRunLen3 S b, b + 2 + k ∈ S) ∧ b + 2 + fwdRunLen3 S b ∉ S := by
  have hmem : ∀ k < fwdRunLen3 S b, b + 2 + k ∈ S := fun k hk ↦ fwdRunLen3Aux_mem hk
  have hlt : fwdRunLen3 S b < S.card + 1 := by
    have hsub : (Finset.range (fwdRunLen3 S b)).image (fun k ↦ b + 2 + k) ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k (Finset.mem_range.mp hk)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at hcard
    omega
  exact ⟨hmem, fwdRunLen3Aux_notMem hlt⟩

/-- Uniqueness characterization of `fwdRunLen3 S b`. -/
theorem fwdRunLen3_eq_iff (S : Finset ℕ) (b r : ℕ) :
    fwdRunLen3 S b = r ↔ (∀ k < r, b + 2 + k ∈ S) ∧ b + 2 + r ∉ S := by
  constructor
  · rintro rfl; exact fwdRunLen3_spec S b
  · rintro ⟨hmem, hnot⟩
    have hsub : (Finset.range r).image (fun k ↦ b + 2 + k) ⊆ S := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k (Finset.mem_range.mp hk)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at hcard
    exact fwdRunLen3Aux_eq_of_spec (by omega) hmem hnot

private lemma bwdRunLen3Aux_mem {S : Finset ℕ} (h0 : 0 ∉ S) {x fuel k : ℕ}
    (hk : k < bwdRunLen3Aux S x fuel) : k < x ∧ x - k ∈ S := by
  induction fuel generalizing x k with
  | zero => simp [bwdRunLen3Aux] at hk
  | succ f ih =>
    simp only [bwdRunLen3Aux] at hk
    split_ifs at hk with hx
    · have hxpos : 1 ≤ x := by
        by_contra! h
        have hx0 : x = 0 := by omega
        subst hx0
        exact h0 hx
      cases k with
      | zero => exact ⟨by omega, by simpa using hx⟩
      | succ k' =>
        obtain ⟨hlt, hm⟩ := ih (x := x - 1) (k := k') (by omega)
        exact ⟨by omega, by rwa [show x - (k' + 1) = x - 1 - k' by omega]⟩
    · omega

private lemma bwdRunLen3Aux_notMem {S : Finset ℕ} (h0 : 0 ∉ S) {x fuel : ℕ}
    (hfuel : bwdRunLen3Aux S x fuel < fuel) :
    bwdRunLen3Aux S x fuel ≤ x ∧ x - bwdRunLen3Aux S x fuel ∉ S := by
  induction fuel generalizing x with
  | zero => omega
  | succ f ih =>
    simp only [bwdRunLen3Aux] at hfuel ⊢
    split_ifs at hfuel ⊢ with hx
    · have hxpos : 1 ≤ x := by
        by_contra! h
        have hx0 : x = 0 := by omega
        subst hx0
        exact h0 hx
      obtain ⟨hle, hnot⟩ := ih (x := x - 1) (by omega)
      refine ⟨by omega, ?_⟩
      rwa [show x - (1 + bwdRunLen3Aux S (x - 1) f) = x - 1 - bwdRunLen3Aux S (x - 1) f by omega]
    · exact ⟨by omega, by simpa using hx⟩

private lemma bwdRunLen3Aux_eq_of_spec {S : Finset ℕ} {x fuel r : ℕ}
    (hr : r < fuel) (hmem : ∀ k < r, x - k ∈ S) (hnot : x - r ∉ S) :
    bwdRunLen3Aux S x fuel = r := by
  induction r generalizing x fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [bwdRunLen3Aux]
      have hx : x ∉ S := by simpa using hnot
      simp [hx]
  | succ r' ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [bwdRunLen3Aux]
      have hx : x ∈ S := by simpa using hmem 0 (by omega)
      simp only [hx, ↓reduceIte]
      have hrec := ih (x := x - 1) (fuel := f) (by omega)
        (fun k hk ↦ by rw [show x - 1 - k = x - (k + 1) by omega]; exact hmem (k + 1) (by omega))
        (by rw [show x - 1 - r' = x - (r' + 1) by omega]; exact hnot)
      omega

/-- Exact specification of `bwdRunLen3 S b1` when `0 ∉ S`:
`bwdRunLen3 S b1 ≤ b1 - 2`, every `b1 - 2 - k` ($k < r$) lies in `S`, and `b1 - 2 - r ∉ S`. -/
theorem bwdRunLen3_spec {S : Finset ℕ} (h0 : 0 ∉ S) (b1 : ℕ) :
    bwdRunLen3 S b1 ≤ b1 - 2 ∧
      (∀ k < bwdRunLen3 S b1, b1 - 2 - k ∈ S) ∧ b1 - 2 - bwdRunLen3 S b1 ∉ S := by
  have hmem : ∀ k < bwdRunLen3 S b1, k < b1 - 2 ∧ b1 - 2 - k ∈ S :=
    fun k hk ↦ bwdRunLen3Aux_mem h0 hk
  have hlt : bwdRunLen3 S b1 < S.card + 1 := by
    have hsub : (Finset.range (bwdRunLen3 S b1)).image (fun k ↦ b1 - 2 - k) ⊆ S := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact (hmem k (Finset.mem_range.mp hk)).2
    have hinj : Set.InjOn (fun k ↦ b1 - 2 - k) (Finset.range (bwdRunLen3 S b1)) := by
      intro i hi j hj heq
      dsimp only at heq
      have hi' := (hmem i (Finset.mem_range.mp hi)).1
      have hj' := (hmem j (Finset.mem_range.mp hj)).1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  obtain ⟨hle, hnot⟩ := bwdRunLen3Aux_notMem h0 hlt
  exact ⟨hle, fun k hk ↦ (hmem k hk).2, hnot⟩

/-- Uniqueness characterization of `bwdRunLen3 S b1` when `0 ∉ S`. -/
theorem bwdRunLen3_eq_iff {S : Finset ℕ} (h0 : 0 ∉ S) (b1 r : ℕ) (hr : r ≤ b1 - 2) :
    bwdRunLen3 S b1 = r ↔ (∀ k < r, b1 - 2 - k ∈ S) ∧ b1 - 2 - r ∉ S := by
  constructor
  · rintro rfl; exact (bwdRunLen3_spec h0 b1).2
  · rintro ⟨hmem, hnot⟩
    have hsub : (Finset.range r).image (fun k ↦ b1 - 2 - k) ⊆ S := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k (Finset.mem_range.mp hk)
    have hinj : Set.InjOn (fun k ↦ b1 - 2 - k) (Finset.range r) := by
      intro i hi j hj heq
      dsimp only at heq
      have hi' : i < r := Finset.mem_range.mp hi
      have hj' : j < r := Finset.mem_range.mp hj
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    exact bwdRunLen3Aux_eq_of_spec (by omega) hmem hnot

/-- **Forward move on a pair** $b \in P$ for $a \in \{1, 3\}$ (`arxiv.tex:421-429`):
if $r = \mathrm{fwdRunLen3}\ S\ b$, replaces $b$ by $b + 1 + r$ in $P$ and shifts the maximal
run $\{b + 2, \dots, b + 1 + r\} \subseteq S$ down by $2$ to $\{b, \dots, b + r - 1\}$. -/
def forwardPairMove3 (b : ℕ) (P S : Finset ℕ) : Finset ℕ × Finset ℕ :=
  let r := fwdRunLen3 S b
  (insert (b + 1 + r) (P.erase b),
    (S \ (Finset.range r).image (fun k ↦ b + 2 + k)) ∪ (Finset.range r).image (fun k ↦ b + k))

/-- Definitional formula for `forwardPairMove3`. -/
theorem forwardPairMove3_def (b : ℕ) (P S : Finset ℕ) :
    forwardPairMove3 b P S =
      (insert (b + 1 + fwdRunLen3 S b) (P.erase b),
        (S \ (Finset.range (fwdRunLen3 S b)).image (fun k ↦ b + 2 + k)) ∪
          (Finset.range (fwdRunLen3 S b)).image (fun k ↦ b + k)) := by
  rfl

/-- **Backward move on a pair** $b_1 \in P$ for $a \in \{1, 3\}$ (`arxiv.tex:435-443`):
if $r = \mathrm{bwdRunLen3}\ S\ b_1$, replaces $b_1$ by $b_1 - 1 - r$ in $P$ and shifts the
maximal run $\{b_1 - 2, \dots, b_1 - 1 - r\} \subseteq S$ up by $2$ to
$\{b_1, \dots, b_1 - r + 1\}$. -/
def backwardPairMove3 (b1 : ℕ) (P S : Finset ℕ) : Finset ℕ × Finset ℕ :=
  let r := bwdRunLen3 S b1
  (insert (b1 - 1 - r) (P.erase b1),
    (S \ (Finset.range r).image (fun k ↦ b1 - 2 - k)) ∪ (Finset.range r).image (fun k ↦ b1 - k))

/-- Definitional formula for `backwardPairMove3`. -/
theorem backwardPairMove3_def (b1 : ℕ) (P S : Finset ℕ) :
    backwardPairMove3 b1 P S =
      (insert (b1 - 1 - bwdRunLen3 S b1) (P.erase b1),
        (S \ (Finset.range (bwdRunLen3 S b1)).image (fun k ↦ b1 - 2 - k)) ∪
          (Finset.range (bwdRunLen3 S b1)).image (fun k ↦ b1 - k)) := by
  rfl

/-! ### Part 2: Invariance, Reduced-Coordinate Action, and Invertibility of Pair Moves -/

private lemma mem_sdiff_union_fwd {S : Finset ℕ} {b r c : ℕ}
    (hnot : b + 2 + r ∉ S)
    (hgap : ∀ y ∈ S, b + 2 ≤ y ∨ y + 2 ≤ b) :
    c ∈ (S \ (Finset.range r).image (fun k ↦ b + 2 + k)) ∪
        (Finset.range r).image (fun k ↦ b + k) ↔
      (c + 2 ≤ b ∧ c ∈ S) ∨ (b ≤ c ∧ c < b + r) ∨ (b + r + 3 ≤ c ∧ c ∈ S) := by
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨hcS, hnotrun⟩ | ⟨k, hk, rfl⟩)
    · rcases hgap c hcS with hge | hle
      · right; right
        refine ⟨?_, hcS⟩
        by_contra! hlt
        rcases show c < b + 2 + r ∨ c = b + 2 + r by omega with h1 | rfl
        · exact hnotrun ⟨c - (b + 2), by omega, by omega⟩
        · exact hnot hcS
      · exact Or.inl ⟨hle, hcS⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rintro (⟨hle, hcS⟩ | ⟨hge, hlt⟩ | ⟨hge, hcS⟩)
    · left; exact ⟨hcS, by rintro ⟨k, _, hk⟩; omega⟩
    · right; exact ⟨c - b, by omega, by omega⟩
    · left; exact ⟨hcS, by rintro ⟨k, hk, heq⟩; omega⟩

/-- **Fundamental Theorem for Forward Pair Moves** ($a \in \{1, 3\}$):
if $(P, S)$ is valid ($a \in \{1, 3\}$), $b \in P$, and every pair $b' \in P$ with $b < b'$
satisfies `redPair3 S b + 3 ≤ redPair3 S b'`, then `(P', S') = forwardPairMove3 b P S` satisfies:
1. `IsValidPairSingleton a P' S'`;
2. `P'.card = P.card` and `S'.card = S.card`;
3. `redPairSet3 P' S' = (redPairSet3 P S).erase (redPair3 S b) ∪ {redPair3 S b + 1}` and
   `redSingletonSet3 P' S' = redSingletonSet3 P S`;
4. `bwdRunLen3 S' (b + 1 + fwdRunLen3 S b) = fwdRunLen3 S b` and
   `backwardPairMove3 (b + 1 + fwdRunLen3 S b) P' S' = (P, S)`. -/
theorem forwardPairMove3_spec {a : ℕ} (ha : a = 1 ∨ a = 3) {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {b : ℕ} (hb : b ∈ P)
    (hroom : ∀ b' ∈ P, b < b' → redPair3 S b + 3 ≤ redPair3 S b') :
    let r := fwdRunLen3 S b
    let res := forwardPairMove3 b P S
    IsValidPairSingleton a res.1 res.2 ∧
      res.1.card = P.card ∧
      res.2.card = S.card ∧
      weightOfPairSingleton res.1 res.2 = weightOfPairSingleton P S + 2 ∧
      redPair3 res.2 (b + 1 + r) = redPair3 S b + 1 ∧
      redPairSet3 res.1 res.2 = insert (redPair3 S b + 1) ((redPairSet3 P S).erase (redPair3 S b)) ∧
      redSingletonSet3 res.1 res.2 = redSingletonSet3 P S ∧
      backwardPairMove3 (b + 1 + r) res.1 res.2 = (P, S) := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, h1a⟩
  set r := fwdRunLen3 S b
  obtain ⟨hrmem, hrnot⟩ := fwdRunLen3_spec S b
  set P' := insert (b + 1 + r) (P.erase b)
  set S' := (S \ (Finset.range r).image (fun k ↦ b + 2 + k)) ∪
    (Finset.range r).image (fun k ↦ b + k)
  have hS'mem : ∀ c, c ∈ S' ↔
      (c + 2 ≤ b ∧ c ∈ S) ∨ (b ≤ c ∧ c < b + r) ∨ (b + r + 3 ≤ c ∧ c ∈ S) :=
    fun c ↦ mem_sdiff_union_fwd hrnot (hsep b hb)
  have hb_above : ∀ b' ∈ P, b < b' → b + r + 3 ≤ b' := by
    intro b' hb' hlt
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hgap := hPgap b hb b' hb' hlt
      by_contra! hbad
      have heq : b' = b + 2 := by omega
      subst heq
      have hflt : S.filter (· < b + 2) = S.filter (· < b) := by
        ext c; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hc, hc2⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hcb⟩ ↦ ⟨hc, by omega⟩⟩
        have := hsep b hb c hc; omega
      have h1 := (card_filter_lt_pair_le hPS hb).1
      have hrm := hroom (b + 2) hb' (by omega)
      rw [redPair3_def, redPair3_def, hflt] at hrm
      omega
    · have htop : b + 1 + r ∈ S := by
        have := hrmem (r - 1) (by omega); rwa [show b + 2 + (r - 1) = b + 1 + r by omega] at this
      by_contra! hbad
      by_cases h1 : b' ≤ b + 1
      · have := hPgap b hb b' hb' hlt; omega
      · by_cases h2 : b' ≤ b + 1 + r
        · have hm : b' ∈ S := by
            have := hrmem (b' - (b + 2)) (by omega)
            rwa [show b + 2 + (b' - (b + 2)) = b' by omega] at this
          have := hsep b' hb' b' hm; omega
        · have := hsep b' hb' (b + 1 + r) htop; omega
  have hnotmemP : b + 1 + r ∉ P.erase b := by
    intro hmem
    have hP := Finset.mem_of_mem_erase hmem
    have hne := Finset.ne_of_mem_erase hmem
    have := hb_above (b + 1 + r) hP (by omega)
    omega
  have hvalid : IsValidPairSingleton a P' S' := by
    rw [isValidPairSingleton_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have := hP1 b hb; omega
      · exact hP1 x (Finset.mem_of_mem_erase hx)
    · intro c hc
      rcases (hS'mem c).mp hc with ⟨_, hcS⟩ | ⟨hge, _⟩ | ⟨_, hcS⟩
      · exact hS1 c hcS
      · have := hP1 b hb; omega
      · exact hS1 c hcS
    · intro x₁ hx₁ x₂ hx₂ hlt
      rw [Finset.mem_insert] at hx₁ hx₂
      rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with rfl | hx₂
      · omega
      · have := hb_above x₂ (Finset.mem_of_mem_erase hx₂) (by
          have hne := Finset.ne_of_mem_erase hx₂; omega)
        omega
      · have hx₁P := Finset.mem_of_mem_erase hx₁
        have hx₁ne := Finset.ne_of_mem_erase hx₁
        have hx₁lt : x₁ < b := by
          by_contra! hge
          have := hb_above x₁ hx₁P (by omega); omega
        have := hPgap x₁ hx₁P b hb hx₁lt; omega
      · exact hPgap x₁ (Finset.mem_of_mem_erase hx₁) x₂ (Finset.mem_of_mem_erase hx₂) hlt
    · intro x hx c hc
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rcases (hS'mem c).mp hc with ⟨hle, _⟩ | ⟨_, hlt⟩ | ⟨hge, _⟩ <;> omega
      · have hxP := Finset.mem_of_mem_erase hx
        have hxne := Finset.ne_of_mem_erase hx
        rcases (hS'mem c).mp hc with ⟨hle, hcS⟩ | ⟨hge, hlt⟩ | ⟨hge, hcS⟩
        · exact hsep x hxP c hcS
        · rcases lt_or_gt_of_ne hxne with hlt' | hgt'
          · have := hPgap x hxP b hb hlt'; left; omega
          · have := hb_above x hxP hgt'; right; omega
        · exact hsep x hxP c hcS
    · rcases ha with rfl | rfl
      · have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a
        have h1S : 1 ∉ S := by by_contra h; simp [h] at h1a
        have hb2 : 2 ≤ b := by have := hP1 b hb; have : b ≠ 1 := fun h ↦ h1P (h ▸ hb); omega
        have h1P' : 1 ∉ P' := by
          rw [Finset.mem_insert]; rintro (h | h)
          · omega
          · exact h1P (Finset.mem_of_mem_erase h)
        have h1S' : 1 ∉ S' := by
          rw [hS'mem]; rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · exact h1S h
          · omega
          · exact h1S h
        simp [h1P', h1S']
      · by_cases h1P' : 1 ∈ P'
        · have h1S' : 1 ∉ S' := by
            intro h1S'
            rw [Finset.mem_insert] at h1P'
            have hb1 := hP1 b hb
            rcases h1P' with h1 | h1
            · omega
            · have h1P := Finset.mem_of_mem_erase h1
              have h1ne := Finset.ne_of_mem_erase h1
              rcases (hS'mem 1).mp h1S' with ⟨_, h1S⟩ | ⟨hge, _⟩ | ⟨_, h1S⟩
              · have := hsep 1 h1P 1 h1S; omega
              · have := hPgap 1 h1P b hb (by omega); omega
              · have := hsep 1 h1P 1 h1S; omega
          simp [h1P', h1S']
        · split_ifs <;> omega
  have hPcard : P'.card = P.card := by
    rw [Finset.card_insert_of_notMem hnotmemP, Finset.card_erase_add_one hb]
  have hrun_sub : (Finset.range r).image (fun k ↦ b + 2 + k) ⊆ S := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact hrmem k (Finset.mem_range.mp hk)
  have hdisj_ins : Disjoint (S \ (Finset.range r).image (fun k ↦ b + 2 + k))
      ((Finset.range r).image (fun k ↦ b + k)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_sdiff] at hy1
    rcases Finset.mem_image.mp hy2 with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rcases show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega with rfl | rfl | hk2
    · have := hsep b hb (b + 0) hy1.1; omega
    · have := hsep b hb (b + 1) hy1.1; omega
    · exact hy1.2 (Finset.mem_image.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩)
  have hScard : S'.card = S.card := by
    rw [Finset.card_union_of_disjoint hdisj_ins, Finset.card_sdiff_of_subset hrun_sub,
      Finset.card_image_of_injective _ (fun x y h ↦ by omega),
      Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
    have hle : r ≤ S.card := by
      have := Finset.card_le_card hrun_sub
      rwa [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at this
    omega
  have hred_new : redPair3 S' (b + 1 + r) = redPair3 S b + 1 := by
    have hflt : S'.filter (· < b + 1 + r) =
        S.filter (· < b) ∪ (Finset.range r).image (fun k ↦ b + k) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range, hS'mem]
      constructor
      · rintro ⟨(⟨hle, hcS⟩ | ⟨hge, hlt⟩ | ⟨hge, _⟩), hlt'⟩
        · exact Or.inl ⟨hcS, by omega⟩
        · exact Or.inr ⟨c - b, by omega, by omega⟩
        · omega
      · rintro (⟨hcS, hcb⟩ | ⟨k, hk, rfl⟩)
        · have := hsep b hb c hcS
          exact ⟨Or.inl ⟨by omega, hcS⟩, by omega⟩
        · exact ⟨Or.inr (Or.inl ⟨by omega, by omega⟩), by omega⟩
    have hdisj : Disjoint (S.filter (· < b)) ((Finset.range r).image (fun k ↦ b + k)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rw [Finset.mem_filter] at hy1; rcases Finset.mem_image.mp hy2 with ⟨k, _, rfl⟩; omega
    have hcard : (S'.filter (· < b + 1 + r)).card = (S.filter (· < b)).card + r := by
      rw [hflt, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
    have hle := (card_filter_lt_pair_le hPS hb).1
    rw [redPair3_def, redPair3_def, hcard]
    omega
  have hred_other : ∀ b₀ ∈ P.erase b, redPair3 S' b₀ = redPair3 S b₀ := by
    intro b₀ hb₀
    have hb₀P := Finset.mem_of_mem_erase hb₀
    have hb₀ne := Finset.ne_of_mem_erase hb₀
    rw [redPair3_def, redPair3_def]
    congr 1
    rcases lt_or_gt_of_ne hb₀ne with hlt | hgt
    · have hgap := hPgap b₀ hb₀P b hb hlt
      have hflt : S'.filter (· < b₀) = S.filter (· < b₀) := by
        ext c; simp only [Finset.mem_filter, hS'mem]
        exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun ⟨_, hS⟩ ↦ ⟨hS, hc⟩)
          (fun h' ↦ h'.elim (fun ⟨hge, _⟩ ↦ by omega) (fun ⟨hge, _⟩ ↦ by omega)),
          fun ⟨hS, hc⟩ ↦ ⟨Or.inl ⟨by omega, hS⟩, hc⟩⟩
      rw [hflt]
    · have habove := hb_above b₀ hb₀P hgt
      have hflt1 : S'.filter (· < b₀) =
          (S.filter (· < b₀) \ (Finset.range r).image (fun k ↦ b + 2 + k)) ∪
            (Finset.range r).image (fun k ↦ b + k) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
          Finset.mem_range, hS'mem]
        constructor
        · rintro ⟨(⟨hle, hcS⟩ | ⟨hge, hlt'⟩ | ⟨hge, hcS⟩), hcb₀⟩
          · exact Or.inl ⟨⟨hcS, hcb₀⟩, by rintro ⟨k, _, hk⟩; omega⟩
          · exact Or.inr ⟨c - b, by omega, by omega⟩
          · exact Or.inl ⟨⟨hcS, hcb₀⟩, by rintro ⟨k, hk, heq⟩; omega⟩
        · rintro (⟨⟨hcS, hcb₀⟩, hnotrun⟩ | ⟨k, hk, rfl⟩)
          · refine ⟨?_, hcb₀⟩
            rcases hsep b hb c hcS with hge | hle
            · right; right
              refine ⟨?_, hcS⟩
              by_contra! hlt'
              rcases show c < b + 2 + r ∨ c = b + 2 + r by omega with h1 | rfl
              · exact hnotrun ⟨c - (b + 2), by omega, by omega⟩
              · exact hrnot hcS
            · exact Or.inl ⟨hle, hcS⟩
          · exact ⟨Or.inr (Or.inl ⟨by omega, by omega⟩), by omega⟩
      have hsub1 : (Finset.range r).image (fun k ↦ b + 2 + k) ⊆ S.filter (· < b₀) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        exact Finset.mem_filter.mpr ⟨hrmem k hk, by omega⟩
      have hdisj1 : Disjoint (S.filter (· < b₀) \ (Finset.range r).image (fun k ↦ b + 2 + k))
          ((Finset.range r).image (fun k ↦ b + k)) :=
        Disjoint.mono_left
          (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl _))
          hdisj_ins
      rw [hflt1, Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff_of_subset hsub1,
        Finset.card_image_of_injective _ (fun x y h ↦ by omega),
        Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
      have hle : r ≤ (S.filter (· < b₀)).card := by
        have := Finset.card_le_card hsub1
        rwa [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range] at this
      omega
  have hredP : redPairSet3 P' S' =
      insert (redPair3 S b + 1) ((redPairSet3 P S).erase (redPair3 S b)) := by
    ext y
    simp only [redPairSet3_def, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Or.inl hred_new
      · right
        rw [hred_other x hx]
        have hxP := Finset.mem_of_mem_erase hx
        have hxne := Finset.ne_of_mem_erase hx
        refine ⟨?_, x, hxP, rfl⟩
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have := redPair3_add_two_le hPS hxP hb hlt; omega
        · have := redPair3_add_two_le hPS hb hxP hgt; omega
    · rintro (rfl | ⟨hne, x, hxP, rfl⟩)
      · exact ⟨b + 1 + r, Finset.mem_insert_self _ _, hred_new⟩
      · have hxne : x ≠ b := fun h ↦ hne (h ▸ rfl)
        have hxer : x ∈ P.erase b := Finset.mem_erase.mpr ⟨hxne, hxP⟩
        exact ⟨x, Finset.mem_insert_of_mem hxer, hred_other x hxer⟩
  have hredS : redSingletonSet3 P' S' = redSingletonSet3 P S := by
    have hPgt_lt : ∀ c, c + 2 ≤ b → (P'.filter (c < ·)).card = (P.filter (c < ·)).card := by
      intro c hcb
      have h1 : P'.filter (c < ·) = insert (b + 1 + r) ((P.filter (c < ·)).erase b) := by
        ext x; simp only [P', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hne, hxP⟩), hcx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hxP, hcx⟩
        · rintro (rfl | ⟨hne, hxP, hcx⟩)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr ⟨hne, hxP⟩, hcx⟩
      have hb_in : b ∈ P.filter (c < ·) := Finset.mem_filter.mpr ⟨hb, by omega⟩
      have hnot_in : b + 1 + r ∉ (P.filter (c < ·)).erase b :=
        fun h ↦ hnotmemP (Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase h, (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1⟩)
      rw [h1, Finset.card_insert_of_notMem hnot_in, Finset.card_erase_add_one hb_in]
    have hPgt_gt : ∀ c, b + r + 3 ≤ c → (P'.filter (c < ·)).card = (P.filter (c < ·)).card := by
      intro c hc
      have h1 : P'.filter (c < ·) = P.filter (c < ·) := by
        ext x; simp only [P', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨_, hxP⟩), hcx⟩
          · omega
          · exact ⟨hxP, hcx⟩
        · rintro ⟨hxP, hcx⟩
          exact ⟨Or.inr ⟨by omega, hxP⟩, hcx⟩
      rw [h1]
    have hPgt_mid : ∀ k < r,
        (P'.filter (b + k < ·)).card = (P.filter (b + 2 + k < ·)).card + 1 := by
      intro k hk
      have h1 : P'.filter (b + k < ·) = insert (b + 1 + r) (P.filter (b + 2 + k < ·)) := by
        ext x; simp only [P', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hne, hxP⟩), hcx⟩
          · exact Or.inl rfl
          · right
            refine ⟨hxP, ?_⟩
            have hxgt : b < x := by omega
            have := hb_above x hxP hxgt
            omega
        · rintro (rfl | ⟨hxP, hcx⟩)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr ⟨by omega, hxP⟩, by omega⟩
      have hnot_in : b + 1 + r ∉ P.filter (b + 2 + k < ·) := by
        intro h; rw [Finset.mem_filter] at h
        have := hb_above (b + 1 + r) h.1 (by omega); omega
      rw [h1, Finset.card_insert_of_notMem hnot_in]
    ext y
    simp only [redSingletonSet3_def, Finset.mem_image, hS'mem]
    constructor
    · rintro ⟨c, (⟨hle, hcS⟩ | ⟨hge, hlt⟩ | ⟨hge, hcS⟩), rfl⟩
      · exact ⟨c, hcS, by rw [redSingleton3_def, redSingleton3_def, hPgt_lt c hle]⟩
      · refine ⟨c + 2, ?_, ?_⟩
        · have := hrmem (c - b) (by omega); rwa [show b + 2 + (c - b) = c + 2 by omega] at this
        · have hm := hPgt_mid (c - b) (by omega)
          rw [show b + (c - b) = c by omega, show b + 2 + (c - b) = c + 2 by omega] at hm
          rw [redSingleton3_def, redSingleton3_def, hm]; omega
      · exact ⟨c, hcS, by rw [redSingleton3_def, redSingleton3_def, hPgt_gt c hge]⟩
    · rintro ⟨c, hcS, rfl⟩
      rcases hsep b hb c hcS with hge | hle
      · by_cases hlt : c < b + 2 + r
        · refine ⟨c - 2, Or.inr (Or.inl ⟨by omega, by omega⟩), ?_⟩
          have hm := hPgt_mid (c - (b + 2)) (by omega)
          rw [show b + (c - (b + 2)) = c - 2 by omega,
            show b + 2 + (c - (b + 2)) = c by omega] at hm
          rw [redSingleton3_def, redSingleton3_def, hm]; omega
        · have hc3 : b + r + 3 ≤ c := by
            by_contra! hbad
            have : c = b + 2 + r := by omega
            subst this; exact hrnot hcS
          exact ⟨c, Or.inr (Or.inr ⟨hc3, hcS⟩),
            by rw [redSingleton3_def, redSingleton3_def, hPgt_gt c hc3]⟩
      · exact ⟨c, Or.inl ⟨hle, hcS⟩,
          by rw [redSingleton3_def, redSingleton3_def, hPgt_lt c hle]⟩
  have hwt : weightOfPairSingleton P' S' = weightOfPairSingleton P S + 2 := by
    rw [← weightOfPairSingleton_red3 hvalid, ← weightOfPairSingleton_red3 hPS,
      hredP, hredS, weightOfPairSingleton_def, weightOfPairSingleton_def]
    have hmem_r : redPair3 S b ∈ redPairSet3 P S := by
      rw [redPairSet3_def]; exact Finset.mem_image_of_mem _ hb
    have hnot_r : redPair3 S b + 1 ∉ (redPairSet3 P S).erase (redPair3 S b) := by
      intro h
      have h1 := Finset.mem_of_mem_erase h
      rw [redPairSet3_def] at h1
      rcases Finset.mem_image.mp h1 with ⟨x, hxP, hx⟩
      rcases lt_trichotomy x b with hlt | rfl | hgt
      · have := redPair3_add_two_le hPS hxP hb hlt; omega
      · omega
      · have := redPair3_add_two_le hPS hb hxP hgt; omega
    rw [Finset.sum_insert hnot_r, ← Finset.sum_erase_add _ _ hmem_r]
    omega
  have hbwd_run : bwdRunLen3 S' (b + 1 + r) = r := by
    have h0S' : 0 ∉ S' := fun h ↦ by
      have := ((isValidPairSingleton_iff a P' S').mp hvalid).2.1 0 h; omega
    have hb1 := hP1 b hb
    rw [bwdRunLen3_eq_iff h0S' (b + 1 + r) r (by omega)]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hS'mem]; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rw [hS'mem]; rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · have := hsep b hb (b + 1 + r - 2 - r) h; omega
      · omega
      · omega
  have hbwd_inv : backwardPairMove3 (b + 1 + r) P' S' = (P, S) := by
    rw [backwardPairMove3_def, hbwd_run]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [P', Finset.mem_insert, Finset.mem_erase]
      rw [show b + 1 + r - 1 - r = b by omega]
      constructor
      · rintro (rfl | ⟨hne, (rfl | ⟨_, hxP⟩)⟩)
        · exact hb
        · exact absurd rfl hne
        · exact hxP
      · intro hxP
        by_cases hxb : x = b
        · exact Or.inl hxb
        · right; refine ⟨?_, Or.inr ⟨hxb, hxP⟩⟩
          intro h; subst h; exact hnotmemP (Finset.mem_erase.mpr ⟨hxb, hxP⟩)
    · ext c
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, hS'mem]
      constructor
      · rintro (⟨(⟨_, hcS⟩ | ⟨hge, hlt⟩ | ⟨_, hcS⟩), hnot_run⟩ | ⟨k, hk, rfl⟩)
        · exact hcS
        · exfalso; exact hnot_run ⟨b + r - 1 - c, by omega, by omega⟩
        · exact hcS
        · have := hrmem (r - 1 - k) (by omega)
          rwa [show b + 2 + (r - 1 - k) = b + 1 + r - k by omega] at this
      · intro hcS
        rcases hsep b hb c hcS with hge | hle
        · by_cases hlt : c < b + 2 + r
          · exact Or.inr ⟨b + 1 + r - c, by omega, by omega⟩
          · have hc3 : b + r + 3 ≤ c := by
              by_contra! hbad
              have : c = b + 2 + r := by omega
              subst this; exact hrnot hcS
            exact Or.inl ⟨Or.inr (Or.inr ⟨hc3, hcS⟩), by rintro ⟨k, hk, heq⟩; omega⟩
        · exact Or.inl ⟨Or.inl ⟨hle, hcS⟩, by rintro ⟨k, hk, heq⟩; omega⟩
  exact ⟨hvalid, hPcard, hScard, hwt, hred_new, hredP, hredS, hbwd_inv⟩

private lemma mem_sdiff_union_bwd {S : Finset ℕ} {b1 r c : ℕ}
    (hnot : b1 - 2 - r ∉ S)
    (hgap : ∀ y ∈ S, b1 + 2 ≤ y ∨ y + 2 ≤ b1) :
    c ∈ (S \ (Finset.range r).image (fun k ↦ b1 - 2 - k)) ∪
        (Finset.range r).image (fun k ↦ b1 - k) ↔
      (c + r + 3 ≤ b1 ∧ c ∈ S) ∨ (b1 + 1 ≤ c + r ∧ c ≤ b1) ∨ (b1 + 2 ≤ c ∧ c ∈ S) := by
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨hcS, hnotrun⟩ | ⟨k, hk, rfl⟩)
    · rcases hgap c hcS with hge | hle
      · exact Or.inr (Or.inr ⟨hge, hcS⟩)
      · left; refine ⟨?_, hcS⟩
        by_contra! hgt
        rcases show c = b1 - 2 - r ∨ b1 - 2 - r < c by omega with rfl | h1
        · exact hnot hcS
        · exact hnotrun ⟨b1 - 2 - c, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rintro (⟨hle, hcS⟩ | ⟨hge, hle⟩ | ⟨hge, hcS⟩)
    · left; exact ⟨hcS, by rintro ⟨k, hk, heq⟩; omega⟩
    · right; exact ⟨b1 - c, by omega, by omega⟩
    · left; exact ⟨hcS, by rintro ⟨k, _, heq⟩; omega⟩

/-- **Fundamental Theorem for Backward Pair Moves** ($a \in \{1, 3\}$):
if $(P, S)$ is valid ($a \in \{1, 3\}$), $b_1 \in P$, `L + 1 ≤ redPair3 S b1` ($L = 1$ for $a = 3$,
$L = 2$ for $a = 1$), and every pair $b' \in P$ with $b' < b_1$ satisfies
`redPair3 S b' + 3 ≤ redPair3 S b1`, then `(P', S') = backwardPairMove3 b1 P S` satisfies:
1. `IsValidPairSingleton a P' S'`;
2. `P'.card = P.card`, `S'.card = S.card`, and
   `weightOfPairSingleton P' S' + 2 = weightOfPairSingleton P S`;
3. `redPairSet3 P' S' = insert (redPair3 S b1 - 1) ((redPairSet3 P S).erase (redPair3 S b1))` and
   `redSingletonSet3 P' S' = redSingletonSet3 P S`;
4. `forwardPairMove3 (b1 - 1 - bwdRunLen3 S b1) P' S' = (P, S)`. -/
theorem backwardPairMove3_spec {a : ℕ} (ha : a = 1 ∨ a = 3) {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) {b1 : ℕ} (hb1 : b1 ∈ P)
    (hge : (if a = 1 then 2 else 1) + 1 ≤ redPair3 S b1)
    (hroom : ∀ b' ∈ P, b' < b1 → redPair3 S b' + 3 ≤ redPair3 S b1) :
    let r := bwdRunLen3 S b1
    let res := backwardPairMove3 b1 P S
    IsValidPairSingleton a res.1 res.2 ∧
      res.1.card = P.card ∧
      res.2.card = S.card ∧
      weightOfPairSingleton res.1 res.2 + 2 = weightOfPairSingleton P S ∧
      redPair3 res.2 (b1 - 1 - r) = redPair3 S b1 - 1 ∧
      redPairSet3 res.1 res.2 =
        insert (redPair3 S b1 - 1) ((redPairSet3 P S).erase (redPair3 S b1)) ∧
      redSingletonSet3 res.1 res.2 = redSingletonSet3 P S ∧
      forwardPairMove3 (b1 - 1 - r) res.1 res.2 = (P, S) := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨hP1, hS1, hPgap, hsep, h1a⟩
  have h0S : 0 ∉ S := fun h ↦ by have := hS1 0 h; omega
  set r := bwdRunLen3 S b1
  obtain ⟨hrle, hrmem, hrnot⟩ := bwdRunLen3_spec h0S b1
  set L := if a = 1 then 2 else 1
  have hL1 : 1 ≤ L := by rcases ha with rfl | rfl <;> simp [L]
  have hr_card : r ≤ (S.filter (· < b1)).card := by
    have hsub : (Finset.range r).image (fun k ↦ b1 - 2 - k) ⊆ S.filter (· < b1) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨hrmem k hk, by omega⟩
    have hinj : Set.InjOn (fun k ↦ b1 - 2 - k) (Finset.range r) := by
      intro i hi j hj heq
      dsimp only at heq
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
  have hb1_new_ge : L ≤ b1 - 1 - r := by
    have := (card_filter_lt_pair_le hPS hb1).1
    rw [redPair3_def] at hge
    omega
  set P' := insert (b1 - 1 - r) (P.erase b1)
  set S' := (S \ (Finset.range r).image (fun k ↦ b1 - 2 - k)) ∪
    (Finset.range r).image (fun k ↦ b1 - k)
  have hS'mem : ∀ c, c ∈ S' ↔
      (c + r + 3 ≤ b1 ∧ c ∈ S) ∨ (b1 + 1 ≤ c + r ∧ c ≤ b1) ∨ (b1 + 2 ≤ c ∧ c ∈ S) :=
    fun c ↦ mem_sdiff_union_bwd hrnot (hsep b1 hb1)
  have hb_below : ∀ b' ∈ P, b' < b1 → b' + r + 3 ≤ b1 := by
    intro b' hb' hlt
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hgap := hPgap b' hb' b1 hb1 hlt
      by_contra! hbad
      have heq : b1 = b' + 2 := by omega
      subst heq
      have hflt : S.filter (· < b' + 2) = S.filter (· < b') := by
        ext c; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hc, hc2⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hcb⟩ ↦ ⟨hc, by omega⟩⟩
        have := hsep b' hb' c hc; omega
      have h1 := (card_filter_lt_pair_le hPS hb').1
      have hrm := hroom b' hb' (by omega)
      rw [redPair3_def, redPair3_def, hflt] at hrm
      omega
    · have hbot : b1 - 1 - r ∈ S := by
        have := hrmem (r - 1) (by omega)
        rwa [show b1 - 2 - (r - 1) = b1 - 1 - r by omega] at this
      by_contra! hbad
      by_cases h1 : b1 - 1 ≤ b'
      · have := hPgap b' hb' b1 hb1 hlt; omega
      · by_cases h2 : b1 - 1 - r ≤ b'
        · have hm : b' ∈ S := by
            have := hrmem (b1 - 2 - b') (by omega)
            rwa [show b1 - 2 - (b1 - 2 - b') = b' by omega] at this
          have := hsep b' hb' b' hm; omega
        · have := hsep b' hb' (b1 - 1 - r) hbot; omega
  have hnotmemP : b1 - 1 - r ∉ P.erase b1 := by
    intro hmem
    have hP := Finset.mem_of_mem_erase hmem
    have hne := Finset.ne_of_mem_erase hmem
    have := hb_below (b1 - 1 - r) hP (by omega)
    omega
  have hvalid : IsValidPairSingleton a P' S' := by
    rw [isValidPairSingleton_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · omega
      · exact hP1 x (Finset.mem_of_mem_erase hx)
    · intro c hc
      rcases (hS'mem c).mp hc with ⟨_, hcS⟩ | ⟨hge', _⟩ | ⟨_, hcS⟩
      · exact hS1 c hcS
      · omega
      · exact hS1 c hcS
    · intro x₁ hx₁ x₂ hx₂ hlt
      rw [Finset.mem_insert] at hx₁ hx₂
      rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with rfl | hx₂
      · omega
      · have hx₂P := Finset.mem_of_mem_erase hx₂
        have hx₂ne := Finset.ne_of_mem_erase hx₂
        have hx₂gt : b1 < x₂ := by
          by_contra! hle
          have := hb_below x₂ hx₂P (by omega); omega
        have := hPgap b1 hb1 x₂ hx₂P hx₂gt; omega
      · have hx₁P := Finset.mem_of_mem_erase hx₁
        have hx₁ne := Finset.ne_of_mem_erase hx₁
        have := hb_below x₁ hx₁P (by omega); omega
      · exact hPgap x₁ (Finset.mem_of_mem_erase hx₁) x₂ (Finset.mem_of_mem_erase hx₂) hlt
    · intro x hx c hc
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rcases (hS'mem c).mp hc with ⟨hle, _⟩ | ⟨hge', _⟩ | ⟨hge', _⟩ <;> omega
      · have hxP := Finset.mem_of_mem_erase hx
        have hxne := Finset.ne_of_mem_erase hx
        rcases (hS'mem c).mp hc with ⟨_, hcS⟩ | ⟨hge', hle'⟩ | ⟨_, hcS⟩
        · exact hsep x hxP c hcS
        · rcases lt_or_gt_of_ne hxne with hlt' | hgt'
          · have := hb_below x hxP hlt'; left; omega
          · have := hPgap b1 hb1 x hxP hgt'; right; omega
        · exact hsep x hxP c hcS
    · rcases ha with rfl | rfl
      · have hL2 : L = 2 := rfl
        have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a
        have h1S : 1 ∉ S := by by_contra h; simp [h] at h1a
        have h1P' : 1 ∉ P' := by
          rw [Finset.mem_insert]; rintro (h | h)
          · omega
          · exact h1P (Finset.mem_of_mem_erase h)
        have h1S' : 1 ∉ S' := by
          rw [hS'mem]; rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · exact h1S h
          · omega
          · exact h1S h
        simp [h1P', h1S']
      · by_cases h1P' : 1 ∈ P'
        · have h1S' : 1 ∉ S' := by
            intro h1S'
            rw [Finset.mem_insert] at h1P'
            rcases h1P' with h1 | h1
            · rcases (hS'mem 1).mp h1S' with ⟨hle, _⟩ | ⟨hge', _⟩ | ⟨hge', _⟩ <;> omega
            · have h1P := Finset.mem_of_mem_erase h1
              have h1ne := Finset.ne_of_mem_erase h1
              rcases (hS'mem 1).mp h1S' with ⟨_, h1S⟩ | ⟨hge', _⟩ | ⟨_, h1S⟩
              · have := hsep 1 h1P 1 h1S; omega
              · have := hb_below 1 h1P (by omega); omega
              · have := hsep 1 h1P 1 h1S; omega
          simp [h1P', h1S']
        · split_ifs <;> omega
  have hfwd_run : fwdRunLen3 S' (b1 - 1 - r) = r := by
    rw [fwdRunLen3_eq_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hS'mem]; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rw [hS'mem]; rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> omega
  have hfwd_inv : forwardPairMove3 (b1 - 1 - r) P' S' = (P, S) := by
    rw [forwardPairMove3_def, hfwd_run]
    refine Prod.ext ?_ ?_
    · ext x
      simp only [P', Finset.mem_insert, Finset.mem_erase]
      rw [show b1 - 1 - r + 1 + r = b1 by omega]
      constructor
      · rintro (rfl | ⟨hne, (rfl | ⟨_, hxP⟩)⟩)
        · exact hb1
        · exact absurd rfl hne
        · exact hxP
      · intro hxP
        by_cases hxb : x = b1
        · exact Or.inl hxb
        · right; refine ⟨?_, Or.inr ⟨hxb, hxP⟩⟩
          intro h; subst h; exact hnotmemP (Finset.mem_erase.mpr ⟨hxb, hxP⟩)
    · ext c
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, hS'mem]
      constructor
      · rintro (⟨(⟨_, hcS⟩ | ⟨hge', hle'⟩ | ⟨_, hcS⟩), hnot_run⟩ | ⟨k, hk, rfl⟩)
        · exact hcS
        · exfalso; exact hnot_run ⟨c - (b1 - 1 - r + 2), by omega, by omega⟩
        · exact hcS
        · have := hrmem (r - 1 - k) (by omega)
          rwa [show b1 - 2 - (r - 1 - k) = b1 - 1 - r + k by omega] at this
      · intro hcS
        rcases hsep b1 hb1 c hcS with hge' | hle'
        · exact Or.inl ⟨Or.inr (Or.inr ⟨hge', hcS⟩), by rintro ⟨k, hk, heq⟩; omega⟩
        · by_cases hlt : c + r + 3 ≤ b1
          · exact Or.inl ⟨Or.inl ⟨hlt, hcS⟩, by rintro ⟨k, hk, heq⟩; omega⟩
          · have hnot_eq : c ≠ b1 - 2 - r := fun h ↦ hrnot (h ▸ hcS)
            exact Or.inr ⟨c - (b1 - 1 - r), by omega, by omega⟩
  have hroom' : ∀ b' ∈ P', b1 - 1 - r < b' → redPair3 S' (b1 - 1 - r) + 3 ≤ redPair3 S' b' := by
    intro b' hb' hlt
    have hflt_new : S'.filter (· < b1 - 1 - r) = S.filter (· < b1 - 1 - r) := by
      ext c; simp only [Finset.mem_filter, hS'mem]
      refine ⟨fun ⟨h, hc⟩ ↦ h.elim (fun ⟨_, hS⟩ ↦ ⟨hS, hc⟩)
        (fun h' ↦ h'.elim (fun ⟨hge', _⟩ ↦ by omega) (fun ⟨hge', _⟩ ↦ by omega)),
        fun ⟨hS, hc⟩ ↦ ⟨Or.inl ⟨?_, hS⟩, hc⟩⟩
      have hne : c ≠ b1 - 2 - r := fun h ↦ hrnot (h ▸ hS)
      omega
    have hsub_new : S.filter (· < b1) =
        S.filter (· < b1 - 1 - r) ∪ (Finset.range r).image (fun k ↦ b1 - 2 - k) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hcS, hcb1⟩
        have hsep1 := hsep b1 hb1 c hcS
        by_cases hlt' : c < b1 - 1 - r
        · exact Or.inl ⟨hcS, hlt'⟩
        · exact Or.inr ⟨b1 - 2 - c, by omega, by omega⟩
      · rintro (⟨hcS, hlt'⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨hcS, by omega⟩
        · exact ⟨hrmem k hk, by omega⟩
    have hdisj_new : Disjoint (S.filter (· < b1 - 1 - r))
        ((Finset.range r).image (fun k ↦ b1 - 2 - k)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rw [Finset.mem_filter] at hy1
      rcases Finset.mem_image.mp hy2 with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk; omega
    have hinj_r : Set.InjOn (fun k ↦ b1 - 2 - k) (Finset.range r) := by
      intro i hi j hj heq; dsimp only at heq
      have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    have hcard_new : (S'.filter (· < b1 - 1 - r)).card + r = (S.filter (· < b1)).card := by
      rw [hflt_new, hsub_new, Finset.card_union_of_disjoint hdisj_new,
        Finset.card_image_of_injOn hinj_r, Finset.card_range]
    have hred_new_val : redPair3 S' (b1 - 1 - r) = redPair3 S b1 - 1 := by
      have := (card_filter_lt_pair_le hPS hb1).1
      rw [redPair3_def, redPair3_def]; omega
    rw [Finset.mem_insert] at hb'
    rcases hb' with rfl | hb'
    · omega
    · have hb'P := Finset.mem_of_mem_erase hb'
      have hb'ne := Finset.ne_of_mem_erase hb'
      have hb'gt : b1 < b' := by
        by_contra! hle
        have := hb_below b' hb'P (by omega); omega
      have hcard_b' : (S'.filter (· < b')).card = (S.filter (· < b')).card := by
        have hgap := hPgap b1 hb1 b' hb'P hb'gt
        have hflt' : S'.filter (· < b') =
            (S.filter (· < b') \ (Finset.range r).image (fun k ↦ b1 - 2 - k)) ∪
              (Finset.range r).image (fun k ↦ b1 - k) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
            Finset.mem_range, hS'mem]
          constructor
          · rintro ⟨(⟨hle, hcS⟩ | ⟨hge', hle'⟩ | ⟨hge', hcS⟩), hcb'⟩
            · exact Or.inl ⟨⟨hcS, hcb'⟩, by rintro ⟨k, hk, heq⟩; omega⟩
            · exact Or.inr ⟨b1 - c, by omega, by omega⟩
            · exact Or.inl ⟨⟨hcS, hcb'⟩, by rintro ⟨k, hk, heq⟩; omega⟩
          · rintro (⟨⟨hcS, hcb'⟩, hnotrun⟩ | ⟨k, hk, rfl⟩)
            · refine ⟨?_, hcb'⟩
              rcases hsep b1 hb1 c hcS with hge' | hle'
              · exact Or.inr (Or.inr ⟨hge', hcS⟩)
              · left; refine ⟨?_, hcS⟩
                by_contra! hgt'
                rcases show c = b1 - 2 - r ∨ b1 - 2 - r < c by omega with rfl | h1
                · exact hrnot hcS
                · exact hnotrun ⟨b1 - 2 - c, by omega, by omega⟩
            · exact ⟨Or.inr (Or.inl ⟨by omega, by omega⟩), by omega⟩
        have hsub' : (Finset.range r).image (fun k ↦ b1 - 2 - k) ⊆ S.filter (· < b') := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          exact Finset.mem_filter.mpr ⟨hrmem k hk, by omega⟩
        have hdisj' : Disjoint (S.filter (· < b') \ (Finset.range r).image (fun k ↦ b1 - 2 - k))
            ((Finset.range r).image (fun k ↦ b1 - k)) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          rw [Finset.mem_sdiff, Finset.mem_filter] at hy1
          rcases Finset.mem_image.mp hy2 with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          rcases show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega with rfl | rfl | hk2
          · have := hsep b1 hb1 b1 hy1.1.1; omega
          · have := hsep b1 hb1 (b1 - 1) hy1.1.1; omega
          · exact hy1.2 (Finset.mem_image.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩)
        have hinj2 : Set.InjOn (fun k ↦ b1 - k) (Finset.range r) := by
          intro i hi j hj heq; dsimp only at heq
          have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
        rw [hflt', Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hsub',
          Finset.card_image_of_injOn hinj_r, Finset.card_image_of_injOn hinj2, Finset.card_range]
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_image_of_injOn hinj_r, Finset.card_range] at hle
        omega
      have hred_b' : redPair3 S' b' = redPair3 S b' := by
        rw [redPair3_def, redPair3_def, hcard_b']
      have hgap_r := redPair3_add_two_le hPS hb1 hb'P hb'gt
      have h1 := (le_redPair3 hPS hb1).1
      omega
  obtain ⟨_, hPcard', hScard', hwt', hred_new', hredP', hredS', _⟩ :=
    forwardPairMove3_spec ha hvalid (Finset.mem_insert_self _ _) hroom'
  rw [hfwd_inv] at hPcard' hScard' hwt' hred_new' hredP' hredS'
  dsimp only at hPcard' hScard' hwt' hred_new' hredP' hredS'
  rw [hfwd_run, show b1 - 1 - r + 1 + r = b1 by omega] at hred_new'
  have hred_eq : redPair3 S' (b1 - 1 - r) = redPair3 S b1 - 1 := by omega
  have hredP_eq : redPairSet3 P' S' =
      insert (redPair3 S b1 - 1) ((redPairSet3 P S).erase (redPair3 S b1)) := by
    rw [hredP', hred_eq, show redPair3 S b1 - 1 + 1 = redPair3 S b1 by omega]
    have hmem' : redPair3 S b1 - 1 ∈ redPairSet3 P' S' := by
      rw [← hred_eq, redPairSet3_def]; exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    have hnot' : redPair3 S b1 ∉ (redPairSet3 P' S').erase (redPair3 S b1 - 1) := by
      intro h
      have h1 := Finset.mem_of_mem_erase h
      have hne := Finset.ne_of_mem_erase h
      have hgap := redPairSet3_gap hvalid _ hmem' _ h1 (by omega)
      omega
    rw [Finset.erase_insert hnot', Finset.insert_erase hmem']
  exact ⟨hvalid, hPcard'.symm, hScard'.symm, hwt'.symm, hred_eq, hredP_eq, hredS'.symm, hfwd_inv⟩

/-! ### Part 3: Full Forward Move Construction and Bijection ($a = 3$ and $a = 1$) -/

/-- Valid target reduced-coordinate pairs $(\tilde{P}, \tilde{S})$ for $a \in \{1, 3\}$
(where $L = 1$ for $a = 3$ and $L = 2$ for $a = 1$):
1. All elements of $\tilde{P}$ are $\ge L$ and have pairwise gap $\ge 2$;
2. All elements of $\tilde{S}$ are $\ge 2 |\tilde{P}| + L$. -/
def IsValidRed3 (L : ℕ) (rP rS : Finset ℕ) : Prop :=
  (∀ x ∈ rP, L ≤ x) ∧
  (∀ x ∈ rP, ∀ y ∈ rP, x < y → x + 2 ≤ y) ∧
  (∀ y ∈ rS, 2 * rP.card + L ≤ y)

/-- Definitional characterization of `IsValidRed3`. -/
theorem isValidRed3_iff (L : ℕ) (rP rS : Finset ℕ) :
    IsValidRed3 L rP rS ↔
      (∀ x ∈ rP, L ≤ x) ∧
      (∀ x ∈ rP, ∀ y ∈ rP, x < y → x + 2 ≤ y) ∧
      (∀ y ∈ rS, 2 * rP.card + L ≤ y) := by
  rfl

/-- Every valid $rrg_{3, a}$ configuration $(P, S)$ ($a \in \{1, 3\}$) maps under
`(redPairSet3 P S, redSingletonSet3 P S)` into `IsValidRed3 (if a = 1 then 2 else 1)`. -/
theorem isValidRed3_of_isValidPairSingleton {a : ℕ} (ha : a = 1 ∨ a = 3) {P S : Finset ℕ}
    (hPS : IsValidPairSingleton a P S) :
    IsValidRed3 (if a = 1 then 2 else 1) (redPairSet3 P S) (redSingletonSet3 P S) := by
  rcases (isValidPairSingleton_iff a P S).mp hPS with ⟨hP1, hS1, _, _, h1a⟩
  rw [isValidRed3_iff, card_redPairSet3 hPS]
  refine ⟨?_, redPairSet3_gap hPS, ?_⟩
  · intro x hx
    rw [redPairSet3_def] at hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rcases ha with rfl | rfl
    · have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a
      have hb2 : 2 ≤ b := by have := hP1 b hb; have : b ≠ 1 := fun h ↦ h1P (h ▸ hb); omega
      exact (le_redPair3 hPS hb).2 hb2
    · exact (le_redPair3 hPS hb).1
  · intro y hy
    rw [redSingletonSet3_def] at hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    rcases ha with rfl | rfl
    · have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a
      have h1S : 1 ∉ S := by by_contra h; simp [h] at h1a
      have hc2 : 2 ≤ c := by have := hS1 c hc; have : c ≠ 1 := fun h ↦ h1S (h ▸ hc); omega
      exact (two_mul_card_add_le_redSingleton3 hPS hc).2 h1P hc2
    · exact (two_mul_card_add_le_redSingleton3 hPS hc).1

private lemma exists_decrementable_redPair3 {L : ℕ} {rP : Finset ℕ}
    (hL : ∀ x ∈ rP, L ≤ x) (hgap : ∀ x ∈ rP, ∀ y ∈ rP, x < y → x + 2 ≤ y)
    (hne : rP ≠ (Finset.range rP.card).image (fun i ↦ 2 * i + L)) :
    ∃ x ∈ rP, L + 1 ≤ x ∧ ∀ y ∈ rP, y < x → y + 3 ≤ x := by
  let bad := rP.filter fun x ↦ L + 1 ≤ x ∧ ∀ y ∈ rP, y < x → y + 3 ≤ x
  by_cases hbad : bad.Nonempty
  · obtain ⟨x, hx⟩ := hbad
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.1, hx.2.1, hx.2.2⟩
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hbad
    have hall : ∀ x ∈ rP, x = L ∨ ∃ y ∈ rP, y + 2 = x := by
      intro x hx
      have hxnot : x ∉ bad := by rw [hbad]; exact Finset.notMem_empty x
      simp only [bad, Finset.mem_filter, not_and, not_forall, not_le] at hxnot
      by_cases hxL : x = L
      · exact Or.inl hxL
      · right
        have hLx := hL x hx
        obtain ⟨y, hy, hylt, hygt⟩ := hxnot hx (by omega)
        have hgap' := hgap y hy x hx hylt
        exact ⟨y, hy, by omega⟩
    have hstep : ∀ k, k < rP.card → 2 * k + L ∈ rP := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        cases k with
        | zero =>
          have hne' : rP.Nonempty := Finset.card_pos.mp (by omega)
          set m := rP.min' hne'
          have hm : m ∈ rP := Finset.min'_mem rP hne'
          rcases hall m hm with rfl | ⟨y, hy, hy2⟩
          · simpa using hm
          · have := Finset.min'_le rP y hy; omega
        | succ k' =>
          have hsub : (Finset.range (k' + 1)).image (fun i ↦ 2 * i + L) ⊆ rP := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
            rw [Finset.mem_range] at hi
            exact ih i (by omega) (by omega)
          have hcard_sub : ((Finset.range (k' + 1)).image (fun i ↦ 2 * i + L)).card = k' + 1 := by
            rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
          let rem := rP \ (Finset.range (k' + 1)).image (fun i ↦ 2 * i + L)
          have hrem_ne : rem.Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hcard_sub]; omega
          set m := rem.min' hrem_ne
          have hm_rem : m ∈ rem := Finset.min'_mem rem hrem_ne
          have hm_rP : m ∈ rP := (Finset.mem_sdiff.mp hm_rem).1
          have hm_not : m ∉ (Finset.range (k' + 1)).image (fun i ↦ 2 * i + L) :=
            (Finset.mem_sdiff.mp hm_rem).2
          rcases hall m hm_rP with hL' | ⟨y, hy, hy2⟩
          · exfalso
            exact hm_not (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by omega⟩)
          · have hy_in : y ∈ (Finset.range (k' + 1)).image (fun i ↦ 2 * i + L) := by
              by_contra hy_not
              have : y ∈ rem := Finset.mem_sdiff.mpr ⟨hy, hy_not⟩
              have := Finset.min'_le rem y this; omega
            rcases Finset.mem_image.mp hy_in with ⟨i, hi, rfl⟩
            rw [Finset.mem_range] at hi
            have hi_eq : i = k' := by
              by_contra hne_i
              have hm_eq : m = 2 * (i + 1) + L := by omega
              exact hm_not
                (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), hm_eq.symm⟩)
            subst hi_eq
            rwa [show 2 * (i + 1) + L = 2 * i + L + 2 by omega, hy2]
    have hsub : (Finset.range rP.card).image (fun i ↦ 2 * i + L) ⊆ rP := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      exact hstep i (Finset.mem_range.mp hi)
    have hcard : ((Finset.range rP.card).image (fun i ↦ 2 * i + L)).card = rP.card := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- **Existence and Uniqueness of the Move Bijection** for $a \in \{1, 3\}$
(Theorem 3.1 Steps 2–3, `arxiv.tex:418-449`, and Remark 3.3, `arxiv.tex:454-456`):
for every valid reduced-coordinate target `(rP, rS)` satisfying
`IsValidRed3 (if a = 1 then 2 else 1) rP rS`, there exists a **unique** valid
$rrg_{3, a}$ pair–singleton configuration `(P, S)` with
`redPairSet3 P S = rP` and `redSingletonSet3 P S = rS` (constructed inductively from the base
partition via forward moves and inverted via backward moves). -/
theorem existsUnique_of_isValidRed3 {a : ℕ} (ha : a = 1 ∨ a = 3) (rP rS : Finset ℕ)
    (hr : IsValidRed3 (if a = 1 then 2 else 1) rP rS) :
    ∃! PS : Finset ℕ × Finset ℕ,
      IsValidPairSingleton a PS.1 PS.2 ∧
        redPairSet3 PS.1 PS.2 = rP ∧
        redSingletonSet3 PS.1 PS.2 = rS := by
  set L := if a = 1 then 2 else 1
  suffices h : ∀ N : ℕ, ∀ rP : Finset ℕ, (∑ x ∈ rP, x) = N → IsValidRed3 L rP rS →
      ∃! PS : Finset ℕ × Finset ℕ,
        IsValidPairSingleton a PS.1 PS.2 ∧
          redPairSet3 PS.1 PS.2 = rP ∧
          redSingletonSet3 PS.1 PS.2 = rS from h (∑ x ∈ rP, x) rP rfl hr
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro rP hsum hrP
    rcases (isValidRed3_iff L rP rS).mp hrP with ⟨hLP, hgapP, hLS⟩
    by_cases hbase : rP = (Finset.range rP.card).image (fun i ↦ 2 * i + L)
    · refine ⟨(rP, rS), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [isValidPairSingleton_iff]
        refine ⟨fun b hb ↦ by
            have := hLP b hb; rcases ha with rfl | rfl <;> simp [L] at this ⊢ <;> omega,
          fun c hc ↦ by
            have := hLS c hc; rcases ha with rfl | rfl <;> simp [L] at this ⊢ <;> omega,
          hgapP, fun b hb c hc ↦ ?_, ?_⟩
        · have hbm : b ∈ (Finset.range rP.card).image (fun i ↦ 2 * i + L) := hbase ▸ hb
          rcases Finset.mem_image.mp hbm with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          have hcL := hLS c hc
          left; omega
        · rcases ha with rfl | rfl
          · have h1P : 1 ∉ rP := fun h ↦ by have := hLP 1 h; simp [L] at this
            have h1S : 1 ∉ rS := fun h ↦ by have := hLS 1 h; simp [L] at this
            simp [h1P, h1S]
          · by_cases h1P : 1 ∈ rP
            · have h1S : 1 ∉ rS := fun h ↦ by
                have hpos : 0 < rP.card := Finset.card_pos.mpr ⟨1, h1P⟩
                have := hLS 1 h; have hL3 : L = 1 := rfl; omega
              simp [h1P, h1S]
            · simp only [h1P, ↓reduceIte, zero_add]; split_ifs <;> omega
      · rw [redPairSet3_def]
        conv_rhs => rw [← Finset.image_id (s := rP)]
        refine Finset.image_congr fun b hb ↦ ?_
        have hbm : b ∈ (Finset.range rP.card).image (fun i ↦ 2 * i + L) := hbase ▸ hb
        rcases Finset.mem_image.mp hbm with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        have hemp : rS.filter (· < 2 * i + L) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro c hc; have := hLS c hc; omega
        simp [redPair3_def, hemp]
      · rw [redSingletonSet3_def]
        conv_rhs => rw [← Finset.image_id (s := rS)]
        refine Finset.image_congr fun c hc ↦ ?_
        have hemp : rP.filter (c < ·) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro b hb
          have hbm : b ∈ (Finset.range rP.card).image (fun i ↦ 2 * i + L) := hbase ▸ hb
          rcases Finset.mem_image.mp hbm with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi; have := hLS c hc; omega
        simp [redSingleton3_def, hemp]
      · rintro ⟨P, S⟩ ⟨hPS, hPeq, hSeq⟩
        dsimp only at hPS hPeq hSeq
        have hLP' : ∀ b ∈ P, L ≤ b := by
          intro b hb
          rcases ha with rfl | rfl
          · have h1a := ((isValidPairSingleton_iff 1 P S).mp hPS).2.2.2.2
            have h1P : 1 ∉ P := by by_contra h; simp [h] at h1a
            have := ((isValidPairSingleton_iff 1 P S).mp hPS).1 b hb
            have : b ≠ 1 := fun h ↦ h1P (h ▸ hb)
            simp only [L, ↓reduceIte]; omega
          · have := ((isValidPairSingleton_iff 3 P S).mp hPS).1 b hb
            simp only [L, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; omega
        have hLS' : ∀ c ∈ S, L ≤ c := by
          intro c hc
          rcases ha with rfl | rfl
          · have h1a := ((isValidPairSingleton_iff 1 P S).mp hPS).2.2.2.2
            have h1S : 1 ∉ S := by by_contra h; simp [h] at h1a
            have := ((isValidPairSingleton_iff 1 P S).mp hPS).2.1 c hc
            have : c ≠ 1 := fun h ↦ h1S (h ▸ hc)
            simp only [L, ↓reduceIte]; omega
          · have := ((isValidPairSingleton_iff 3 P S).mp hPS).2.1 c hc
            simp only [L, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; omega
        have hcardP : P.card = rP.card := by rw [← hPeq, card_redPairSet3 hPS]
        have hred_base : redPairSet3 P S = (Finset.range P.card).image (fun i ↦ 2 * i + L) := by
          rw [hPeq, hcardP]; exact hbase
        obtain ⟨hP_eq, hS_eq⟩ := eq_of_redPairSet3_eq_base hPS hLP' hLS' hred_base
        exact Prod.ext (hP_eq.trans hPeq) (hS_eq.trans hSeq)
    · obtain ⟨x₀, hx₀, hx₀ge, hx₀room⟩ := exists_decrementable_redPair3 hLP hgapP hbase
      set rP' := insert (x₀ - 1) (rP.erase x₀)
      have hnot_x : x₀ - 1 ∉ rP.erase x₀ := by
        intro h
        have h1 := Finset.mem_of_mem_erase h
        have hne := Finset.ne_of_mem_erase h
        have := hx₀room (x₀ - 1) h1 (by omega); omega
      have hcard' : rP'.card = rP.card := by
        rw [Finset.card_insert_of_notMem hnot_x, Finset.card_erase_add_one hx₀]
      have hsum' : (∑ x ∈ rP', x) < N := by
        have h1 : (∑ x ∈ rP.erase x₀, x) + x₀ = ∑ x ∈ rP, x :=
          Finset.sum_erase_add rP (fun x ↦ x) hx₀
        rw [Finset.sum_insert hnot_x, ← hsum, ← h1]
        omega
      have hrP' : IsValidRed3 L rP' rS := by
        rw [isValidRed3_iff, hcard']
        refine ⟨?_, ?_, hLS⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · omega
          · exact hLP x (Finset.mem_of_mem_erase hx)
        · intro x hx y hy hlt
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · omega
          · have hyP := Finset.mem_of_mem_erase hy
            have hyne := Finset.ne_of_mem_erase hy
            have hygt : x₀ < y := by
              by_contra! hle
              have := hx₀room y hyP (by omega); omega
            have := hgapP x₀ hx₀ y hyP hygt; omega
          · have hxP := Finset.mem_of_mem_erase hx
            have hxne := Finset.ne_of_mem_erase hx
            have := hx₀room x hxP (by omega); omega
          · exact hgapP x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hlt
      obtain ⟨⟨P', S'⟩, ⟨hPS', hP'eq, hS'eq⟩, huniq'⟩ := ih (∑ x ∈ rP', x) hsum' rP' rfl hrP'
      dsimp only at hPS' hP'eq hS'eq
      have hx'mem : x₀ - 1 ∈ redPairSet3 P' S' := hP'eq.symm ▸ Finset.mem_insert_self _ _
      rw [redPairSet3_def, Finset.mem_image] at hx'mem
      obtain ⟨b', hb'P, hb'red⟩ := hx'mem
      have hroom_fwd : ∀ y ∈ P', b' < y → redPair3 S' b' + 3 ≤ redPair3 S' y := by
        intro y hy hlt
        have hy_rP' : redPair3 S' y ∈ rP' :=
          hP'eq ▸ (redPairSet3_def P' S').symm ▸ Finset.mem_image_of_mem _ hy
        have hlt_r := redPair3_add_two_le hPS' hb'P hy hlt
        rw [Finset.mem_insert] at hy_rP'
        rcases hy_rP' with heq | hyer
        · omega
        · have hyrP := Finset.mem_of_mem_erase hyer
          have hyne := Finset.ne_of_mem_erase hyer
          have hygt : x₀ < redPair3 S' y := by
            by_contra! hle
            have := hx₀room (redPair3 S' y) hyrP (by omega); omega
          have := hgapP x₀ hx₀ (redPair3 S' y) hyrP hygt; omega
      obtain ⟨hvalid, _, _, _, _, hredP_fwd, hredS_fwd, _⟩ :=
        forwardPairMove3_spec ha hPS' hb'P hroom_fwd
      set res := forwardPairMove3 b' P' S'
      have hredP_res : redPairSet3 res.1 res.2 = rP := by
        rw [hredP_fwd, hb'red, hP'eq, Finset.erase_insert hnot_x,
          show x₀ - 1 + 1 = x₀ by omega, Finset.insert_erase hx₀]
      have hredS_res : redSingletonSet3 res.1 res.2 = rS := hredS_fwd.trans hS'eq
      refine ⟨res, ⟨hvalid, hredP_res, hredS_res⟩, ?_⟩
      rintro ⟨P, S⟩ ⟨hPS, hPeq, hSeq⟩
      dsimp only at hPS hPeq hSeq
      have hx0mem : x₀ ∈ redPairSet3 P S := hPeq.symm ▸ hx₀
      rw [redPairSet3_def, Finset.mem_image] at hx0mem
      obtain ⟨b1, hb1P, hb1red⟩ := hx0mem
      have hroom_bwd : ∀ y ∈ P, y < b1 → redPair3 S y + 3 ≤ redPair3 S b1 := by
        intro y hy hlt
        have hy_rP : redPair3 S y ∈ rP :=
          hPeq ▸ (redPairSet3_def P S).symm ▸ Finset.mem_image_of_mem _ hy
        have hlt_r := redPair3_add_two_le hPS hy hb1P hlt
        rw [hb1red]
        exact hx₀room (redPair3 S y) hy_rP (by omega)
      obtain ⟨hvalid_b, _, _, _, hb_red_b, hredP_b, hredS_b, hfwd_inv⟩ :=
        backwardPairMove3_spec ha hPS hb1P (by rw [hb1red]; exact hx₀ge) hroom_bwd
      set prev := backwardPairMove3 b1 P S
      have hprev_eq : prev = (P', S') := huniq' prev ⟨hvalid_b,
        by rw [hredP_b, hb1red, hPeq], hredS_b.trans hSeq⟩
      have hb_eq : b1 - 1 - bwdRunLen3 S b1 = b' := by
        have h1 : b1 - 1 - bwdRunLen3 S b1 ∈ prev.1 := by
          rw [show prev.1 = insert (b1 - 1 - bwdRunLen3 S b1) (P.erase b1) by
            rw [show prev = backwardPairMove3 b1 P S from rfl, backwardPairMove3_def]]
          exact Finset.mem_insert_self _ _
        have h1' : b1 - 1 - bwdRunLen3 S b1 ∈ P' := by
          have := congrArg Prod.fst hprev_eq; rwa [this] at h1
        have hred_eq' : redPair3 S' (b1 - 1 - bwdRunLen3 S b1) = redPair3 S' b' := by
          have h2 : prev.2 = S' := congrArg Prod.snd hprev_eq
          rw [hb'red, ← h2, hb_red_b, hb1red]
        rcases lt_trichotomy (b1 - 1 - bwdRunLen3 S b1) b' with hlt | heq | hgt
        · have := redPair3_add_two_le hPS' h1' hb'P hlt; omega
        · exact heq
        · have := redPair3_add_two_le hPS' hb'P h1' hgt; omega
      have hstep_eq : forwardPairMove3 (b1 - 1 - bwdRunLen3 S b1) prev.1 prev.2 = res := by
        rw [hb_eq, congrArg Prod.fst hprev_eq, congrArg Prod.snd hprev_eq]
      exact hfwd_inv.symm.trans hstep_eq

/-! ### Part 4: Explicit Verification of Example 2.1 (`\label{ex:a=3}`, `arxiv.tex:247-305`) -/

/-- **Example 2.1** (`\label{ex:a=3}`, `arxiv.tex:247-305`):
for $\lambda = 14 + 14 + 11 + 10 + 7 + 7 + 5 + 5 + 2 + 1$ ($P = \{5, 7, 14\}$,
$S = \{1, 2, 10, 11\}$):
1. $(P, S)$ is a valid $rrg_{3, 3}$ configuration of weight $76$ with $m = 3$ pairs and
   $n = 4$ singletons;
2. Its reduced coordinates are $\tilde{P} = \{3, 5, 10\}$ (pair move counts $(5, 2, 2)$, i.e.,
   $\mu = 10 + 4 + 4$) and $\tilde{S} = \{7, 8, 12, 13\}$ (singleton move counts $(3, 3, 0, 0)$,
   i.e., $\nu = 3 + 3 + 0 + 0$);
3. Applying the paper's exact sequence of $9$ backward pair moves (2 on $[5,5]$, 2 on $[7,7]$,
   5 on $[14,14]$) reaches $(\{1, 3, 5\}, \{7, 8, 12, 13\})$, and applying the exact reverse
   sequence of $9$ forward pair moves recovers $(P, S)$. -/
theorem example_a_eq_three :
    let P : Finset ℕ := {5, 7, 14}
    let S : Finset ℕ := {1, 2, 10, 11}
    IsValidPairSingleton 3 P S ∧
      weightOfPairSingleton P S = 76 ∧
      redPairSet3 P S = {3, 5, 10} ∧
      redSingletonSet3 P S = {7, 8, 12, 13} ∧
      (let s1 := backwardPairMove3 5 P S
       let s2 := backwardPairMove3 4 s1.1 s1.2
       let s3 := backwardPairMove3 7 s2.1 s2.2
       let s4 := backwardPairMove3 6 s3.1 s3.2
       let s5 := backwardPairMove3 14 s4.1 s4.2
       let s6 := backwardPairMove3 13 s5.1 s5.2
       let s7 := backwardPairMove3 10 s6.1 s6.2
       let s8 := backwardPairMove3 9 s7.1 s7.2
       let s9 := backwardPairMove3 8 s8.1 s8.2
       s9 = (basePairs3 3, {7, 8, 12, 13})) ∧
      (let t0 : Finset ℕ × Finset ℕ := (basePairs3 3, {7, 8, 12, 13})
       let t1 := forwardPairMove3 5 t0.1 t0.2
       let t2 := forwardPairMove3 8 t1.1 t1.2
       let t3 := forwardPairMove3 9 t2.1 t2.2
       let t4 := forwardPairMove3 10 t3.1 t3.2
       let t5 := forwardPairMove3 13 t4.1 t4.2
       let t6 := forwardPairMove3 3 t5.1 t5.2
       let t7 := forwardPairMove3 6 t6.1 t6.2
       let t8 := forwardPairMove3 1 t7.1 t7.2
       let t9 := forwardPairMove3 4 t8.1 t8.2
       t9 = (P, S)) := by
  dsimp only
  simp only [isValidPairSingleton_iff, weightOfPairSingleton_def, redPairSet3_def,
    redSingletonSet3_def, backwardPairMove3_def, forwardPairMove3_def,
    basePairs3_def, bwdRunLen3_def, fwdRunLen3_def,
    Finset.image_insert, Finset.image_singleton, redPair3_def, redSingleton3_def]
  decide

end Papers.arxiv_2312_15677
