module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.KernelGER
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Pigeonhole Principle: Kernel and Cook's `ER` Upper Bound

Formalization of `PHP_n` (Section 5.1), its kernel invariance `ker(PHP_n) = PHP_n`, and Cook's
polynomial-size `ER` proof of `PHP_n` [Cook 1976] for Yolcu and Heule, *Exponential Separations
Using Guarded Extension Variables*, LIPIcs ITCS 2023.

## Main definitions

* `phpVar`, `phpPigeonClause`, `phpHoleClause`, `PHP`: the propositional pigeonhole principle
  `PHP_n` over `ℕ` (Section 5.1).
* `phpOfLits`: parameterized `PHP_m` over an arbitrary injective grid of literals `L` (reused in
  both Cook's inductive `ER` proof of `PHP_n` and Buss–Thapen's `ER` proof of `BPHP_{2^k}`).

## Main results

* `kernel_PHP`: `ker(PHP_n) = PHP_n` for all `n ≥ 1`.
* `erProof_phpOfLits`, `sizeER_PHP_le`: Cook's `O(n^4)` extended resolution proof of `PHP_n`.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-! ### Parameterized Pigeonhole Formula `phpOfLits` and Standard `PHP_n` -/

/-- Variable encoding `p_{i, k}` for `i : Fin (n + 1)` and `k : Fin n` into `ℕ`. -/
def phpVar (n : ℕ) (i : Fin (n + 1)) (k : Fin n) : ℕ :=
  i.1 * n + k.1

theorem phpVar_lt (n : ℕ) (i : Fin (n + 1)) (k : Fin n) : phpVar n i k < (n + 1) * n := by
  unfold phpVar
  have hi : i.1 ≤ n := Nat.lt_succ_iff.1 i.2
  have hk : k.1 < n := k.2
  nlinarith

theorem phpVar_injective (n : ℕ) : Function.Injective (fun p : Fin (n + 1) × Fin n =>
    phpVar n p.1 p.2) := by
  rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
  unfold phpVar at h
  have hk1 : k₁.1 < n := k₁.2
  have hk2 : k₂.1 < n := k₂.2
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.1 + 1) * n ≤ i₂.1 * n := Nat.mul_le_mul_right n hlt
      nlinarith
    · have : (i₂.1 + 1) * n ≤ i₁.1 * n := Nat.mul_le_mul_right n hgt
      nlinarith
  have hk : k₁.1 = k₂.1 := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext hk)

theorem phpVar_eq {n : ℕ} {i₁ i₂ : Fin (n + 1)} {k₁ k₂ : Fin n}
    (h : phpVar n i₁ k₁ = phpVar n i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ :=
  Prod.mk.inj (phpVar_injective n (a₁ := (i₁, k₁)) (a₂ := (i₂, k₂)) h)

/-- A literal grid `L : Fin (m + 1) → Fin m → Literal V` is valid if all `(m + 1) * m` underlying
variables are pairwise distinct. -/
def ValidLitGrid {V : Type*} {m : ℕ} (L : Fin (m + 1) → Fin m → Literal V) : Prop :=
  Function.Injective fun p : Fin (m + 1) × Fin m => (L p.1 p.2).1

theorem validLitGrid_iff {V : Type*} {m : ℕ} {L : Fin (m + 1) → Fin m → Literal V} :
    ValidLitGrid L ↔ Function.Injective fun p : Fin (m + 1) × Fin m => (L p.1 p.2).1 :=
  Iff.rfl

theorem ValidLitGrid.eq {V : Type*} {m : ℕ} {L : Fin (m + 1) → Fin m → Literal V}
    (hL : ValidLitGrid L) {i₁ i₂ : Fin (m + 1)} {k₁ k₂ : Fin m}
    (h : (L i₁ k₁).1 = (L i₂ k₂).1) : i₁ = i₂ ∧ k₁ = k₂ :=
  Prod.mk.inj (hL (a₁ := (i₁, k₁)) (a₂ := (i₂, k₂)) h)

/-- Pigeon clause `⋁_{k < m} L i k` for a valid literal grid `L`. -/
def pigeonClauseOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L) (i : Fin (m + 1)) : Clause V :=
  ⟨Finset.univ.image (L i), by
    rintro ⟨l, h1, h2⟩
    obtain ⟨k₁, -, hk1⟩ := Finset.mem_image.1 h1
    obtain ⟨k₂, -, hk2⟩ := Finset.mem_image.1 h2
    have hv : (L i k₁).1 = (L i k₂).1 := by
      have h1' := congrArg Prod.fst hk1
      have h2' := congrArg Prod.fst hk2
      simp only [litNeg_fst] at h2'
      exact h1'.trans h2'.symm
    have hkeq : k₁ = k₂ := (hL.eq hv).2
    subst hkeq
    rw [hk1] at hk2
    exact litNeg_ne_self l hk2.symm⟩

@[simp] theorem lits_pigeonClauseOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L) (i : Fin (m + 1)) :
    (pigeonClauseOfLits L hL i).lits = Finset.univ.image (L i) := by
  simp [pigeonClauseOfLits]

/-- Hole clause `¬L i k ∨ ¬L j k` (`i ≠ j`) for a valid literal grid `L`. -/
def holeClauseOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L)
    (i j : Fin (m + 1)) (k : Fin m) (hij : i ≠ j) : Clause V :=
  Clause.pair (litNeg (L i k)) (litNeg (L j k)) fun h =>
    hij (hL.eq (by simpa using congrArg Prod.fst h)).1

@[simp] theorem lits_holeClauseOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L)
    (i j : Fin (m + 1)) (k : Fin m) (hij : i ≠ j) :
    (holeClauseOfLits L hL i j k hij).lits = {litNeg (L i k), litNeg (L j k)} := by
  simp [holeClauseOfLits]

/-- The pigeonhole formula `PHP_m` instantiated on a valid literal grid `L`. -/
def phpOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L) : CNF V :=
  Finset.univ.image (pigeonClauseOfLits L hL) ∪
    ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1) × Fin m)).biUnion fun t =>
      if h : t.1 ≠ t.2.1 then {holeClauseOfLits L hL t.1 t.2.1 t.2.2 h} else ∅)

theorem pigeonClauseOfLits_mem_phpOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L) (i : Fin (m + 1)) :
    pigeonClauseOfLits L hL i ∈ phpOfLits L hL :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem holeClauseOfLits_mem_phpOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L)
    (i j : Fin (m + 1)) (k : Fin m) (hij : i ≠ j) :
    holeClauseOfLits L hL i j k hij ∈ phpOfLits L hL := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j, k), Finset.mem_univ _, ?_⟩)
  rw [dite_eq_left hij, Finset.mem_singleton]

theorem mem_phpOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    {L : Fin (m + 1) → Fin m → Literal V} {hL : ValidLitGrid L} {C : Clause V} :
    C ∈ phpOfLits L hL ↔
      (∃ i, C = pigeonClauseOfLits L hL i) ∨
      (∃ i j k, ∃ hij : i ≠ j, C = holeClauseOfLits L hL i j k hij) := by
  simp only [phpOfLits, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨⟨i, j, k⟩, hC⟩)
    · exact Or.inl ⟨i, rfl⟩
    · by_cases hij : i ≠ j
      · rw [dite_eq_left hij, Finset.mem_singleton] at hC
        exact Or.inr ⟨i, j, k, hij, hC⟩
      · rw [dite_eq_right hij] at hC
        simp at hC
  · rintro (⟨i, rfl⟩ | ⟨i, j, k, hij, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr ⟨(i, j, k), ?_⟩
      rw [dite_eq_left hij, Finset.mem_singleton]

theorem vars_phpOfLits {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L) :
    (phpOfLits L hL).vars = Finset.univ.image fun p : Fin (m + 1) × Fin m => (L p.1 p.2).1 := by
  ext v
  simp only [CNF.mem_vars, mem_phpOfLits, Clause.mem_vars, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩ | ⟨i, j, k, hij, rfl⟩, b, hb⟩
    · simp only [lits_pigeonClauseOfLits, Finset.mem_image, Finset.mem_univ, true_and] at hb
      obtain ⟨k, hk⟩ := hb
      exact ⟨i, k, congrArg Prod.fst hk⟩
    · simp only [lits_holeClauseOfLits, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h
      · exact ⟨i, k, by simpa using (congrArg Prod.fst h).symm⟩
      · exact ⟨j, k, by simpa using (congrArg Prod.fst h).symm⟩
  · rintro ⟨i, k, rfl⟩
    exact ⟨pigeonClauseOfLits L hL i, Or.inl ⟨i, rfl⟩, (L i k).2, by simp⟩

/-- Standard literal grid for `PHP_n` over `ℕ`. -/
def phpLitGrid (n : ℕ) (i : Fin (n + 1)) (k : Fin n) : Literal ℕ :=
  (phpVar n i k, true)

theorem validLitGrid_phpLitGrid (n : ℕ) : ValidLitGrid (phpLitGrid n) :=
  phpVar_injective n

/-- The standard pigeonhole principle formula `PHP_n` over `ℕ` (Section 5.1). -/
def PHP (n : ℕ) : CNF ℕ :=
  phpOfLits (phpLitGrid n) (validLitGrid_phpLitGrid n)

/-- Pigeon axiom `P_i = p_{i, 1} ∨ ... ∨ p_{i, n}` of `PHP_n`. -/
def phpPigeonClause (n : ℕ) (i : Fin (n + 1)) : Clause ℕ :=
  pigeonClauseOfLits (phpLitGrid n) (validLitGrid_phpLitGrid n) i

@[simp] theorem lits_phpPigeonClause (n : ℕ) (i : Fin (n + 1)) :
    (phpPigeonClause n i).lits = Finset.univ.image fun k : Fin n => (phpVar n i k, true) := by
  simp [phpPigeonClause]; rfl

/-- Hole axiom `H_{i, j, k} = ¬p_{i, k} ∨ ¬p_{j, k}` (`i ≠ j`) of `PHP_n`. -/
def phpHoleClause (n : ℕ) (i j : Fin (n + 1)) (k : Fin n) (hij : i ≠ j) : Clause ℕ :=
  holeClauseOfLits (phpLitGrid n) (validLitGrid_phpLitGrid n) i j k hij

@[simp] theorem lits_phpHoleClause (n : ℕ) (i j : Fin (n + 1)) (k : Fin n) (hij : i ≠ j) :
    (phpHoleClause n i j k hij).lits = {(phpVar n i k, false), (phpVar n j k, false)} := by
  simp [phpHoleClause, phpLitGrid]

theorem mem_PHP {n : ℕ} {C : Clause ℕ} :
    C ∈ PHP n ↔
      (∃ i, C = phpPigeonClause n i) ∨
      (∃ i j k, ∃ hij : i ≠ j, C = phpHoleClause n i j k hij) :=
  mem_phpOfLits

theorem vars_PHP (n : ℕ) :
    (PHP n).vars = Finset.univ.image fun p : Fin (n + 1) × Fin n => phpVar n p.1 p.2 :=
  vars_phpOfLits _ _

theorem card_vars_PHP (n : ℕ) : (PHP n).vars.card = (n + 1) * n := by
  rw [vars_PHP, Finset.card_image_of_injective _ (phpVar_injective n)]
  simp

theorem phpOfLits_not_satisfiable {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin (m + 1) → Fin m → Literal V) (hL : ValidLitGrid L) :
    ¬ CNF.Satisfiable (phpOfLits L hL) := by
  intro hsat
  obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
  have hpig : ∀ i : Fin (m + 1), ∃ k : Fin m, σ (L i k).1 = (L i k).2 := by
    intro i
    obtain ⟨l, hl, hsatl⟩ := totalSatisfiesClause_iff.1
      (totalSatisfiesCNF_iff.1 hσ _ (pigeonClauseOfLits_mem_phpOfLits L hL i))
    simp only [lits_pigeonClauseOfLits, Finset.mem_image, Finset.mem_univ, true_and] at hl
    obtain ⟨k, rfl⟩ := hl
    exact ⟨k, hsatl⟩
  choose f hf using hpig
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨l, hl, hsatl⟩ := totalSatisfiesClause_iff.1
      (totalSatisfiesCNF_iff.1 hσ _ (holeClauseOfLits_mem_phpOfLits L hL i j (f i) hne))
    simp only [lits_holeClauseOfLits, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · have h1 := hf i
      simp only [litNeg_fst, litNeg_snd] at hsatl
      rw [h1] at hsatl
      cases h2 : (L i (f i)).2 <;> simp [h2] at hsatl
    · have h1 := hf j
      rw [← hij] at h1
      simp only [litNeg_fst, litNeg_snd] at hsatl
      rw [h1] at hsatl
      cases h2 : (L j (f i)).2 <;> simp [h2] at hsatl
  have hle : Fintype.card (Fin (m + 1)) ≤ Fintype.card (Fin m) :=
    Fintype.card_le_of_injective f hfinj
  simp at hle

/-- **Kernel of `PHP_n`**: for all `n ≥ 1`, `ker(PHP_n) = PHP_n` (Section 5.1). -/
theorem kernel_PHP {n : ℕ} (hn : 1 ≤ n) : kernel (PHP n) = PHP n := by
  rw [kernel_eq_self_iff]
  ext C
  simp only [mem_blockedIn, Finset.notMem_empty, iff_false, not_and]
  intro hC hblk
  obtain ⟨p, hpf⟩ := isBlocked_iff.1 hblk
  obtain ⟨hpC, hres⟩ := isBlockedFor_iff.1 hpf
  rcases mem_PHP.1 hC with ⟨i, rfl⟩ | ⟨i, j, k, hij, rfl⟩
  · -- Pigeon clause `P_i`: `p = (phpVar n i k, true)` for some `k`.
    -- Resolve with `H_{i, j, k}` (`j ≠ i`): resolvent is `{p_{i, k'} | k' ≠ k} ∪ {¬p_{j, k}}`,
    -- which has NO complementary pair since `i ≠ j`!
    simp only [phpPigeonClause, lits_pigeonClauseOfLits, Finset.mem_image, Finset.mem_univ,
      true_and] at hpC
    obtain ⟨k, rfl⟩ := hpC
    obtain ⟨j, hji⟩ : ∃ j : Fin (n + 1), j ≠ i := by
      by_cases h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = i
      · exact ⟨⟨1, Nat.succ_lt_succ hn⟩, fun h => by
          have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
      · exact ⟨⟨0, Nat.succ_pos n⟩, h0⟩
    have hH : phpHoleClause n i j k hji.symm ∈ PHP n := mem_PHP.2 (Or.inr ⟨i, j, k, hji.symm, rfl⟩)
    obtain ⟨m, hm1, hm2⟩ := hres _ hH (by simp [phpHoleClause, phpLitGrid])
    have hmem : ∀ l ∈ (phpPigeonClause n i).lits.erase (phpLitGrid n i k) ∪
        (phpHoleClause n i j k hji.symm).lits.erase (litNeg (phpLitGrid n i k)),
        (l.2 = true ∧ ∃ k', l.1 = phpVar n i k') ∨ (l.2 = false ∧ l.1 = phpVar n j k) := by
      intro l hl
      rcases Finset.mem_union.1 hl with h1 | h2
      · obtain ⟨-, h1⟩ := Finset.mem_erase.1 h1
        simp only [phpPigeonClause, lits_pigeonClauseOfLits, Finset.mem_image, Finset.mem_univ,
          true_and] at h1
        obtain ⟨k', rfl⟩ := h1
        exact Or.inl ⟨rfl, k', rfl⟩
      · obtain ⟨hne, h2⟩ := Finset.mem_erase.1 h2
        simp only [phpHoleClause, lits_holeClauseOfLits, Finset.mem_insert,
          Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inr ⟨rfl, rfl⟩
    rcases hmem m hm1 with ⟨hb1, k', hv1⟩ | ⟨hb1, hv1⟩ <;>
      rcases hmem (litNeg m) hm2 with ⟨hb2, k'', hv2⟩ | ⟨hb2, hv2⟩
    · simp [hb1] at hb2
    · exact hji (phpVar_eq (by simpa [litNeg_fst] using hv2.symm.trans hv1)).1
    · exact hji (phpVar_eq (by simpa [litNeg_fst] using hv1.symm.trans hv2)).1
    · simp [hb1] at hb2
  · -- Hole clause `H_{i, j, k}`: `p = ¬p_{i, k}` or `¬p_{j, k}`.
    -- Resolve with `P_i` (or `P_j`): resolvent is `{¬p_{j, k}} ∪ {p_{i, k'} | k' ≠ k}` (no taut!).
    simp only [phpHoleClause, lits_holeClauseOfLits, Finset.mem_insert,
      Finset.mem_singleton] at hpC
    have hcontra : ∀ (a b : Fin (n + 1)) (hab : a ≠ b),
        ¬ IsTautological ((phpHoleClause n a b k hab).lits.erase (litNeg (phpLitGrid n a k)) ∪
          (phpPigeonClause n a).lits.erase (phpLitGrid n a k)) := by
      intro a b hab ⟨m, hm1, hm2⟩
      have hmem : ∀ l ∈ (phpHoleClause n a b k hab).lits.erase (litNeg (phpLitGrid n a k)) ∪
          (phpPigeonClause n a).lits.erase (phpLitGrid n a k),
          (l.2 = false ∧ l.1 = phpVar n b k) ∨ (l.2 = true ∧ ∃ k', l.1 = phpVar n a k') := by
        intro l hl
        rcases Finset.mem_union.1 hl with h1 | h2
        · obtain ⟨hne, h1⟩ := Finset.mem_erase.1 h1
          simp only [phpHoleClause, lits_holeClauseOfLits, Finset.mem_insert,
            Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact absurd rfl hne
          · exact Or.inl ⟨rfl, rfl⟩
        · obtain ⟨-, h2⟩ := Finset.mem_erase.1 h2
          simp only [phpPigeonClause, lits_pigeonClauseOfLits, Finset.mem_image, Finset.mem_univ,
            true_and] at h2
          obtain ⟨k', rfl⟩ := h2
          exact Or.inr ⟨rfl, k', rfl⟩
      rcases hmem m hm1 with ⟨hb1, hv1⟩ | ⟨hb1, k', hv1⟩ <;>
        rcases hmem (litNeg m) hm2 with ⟨hb2, hv2⟩ | ⟨hb2, k'', hv2⟩
      · simp [hb1] at hb2
      · exact hab (phpVar_eq (by simpa [litNeg_fst] using hv2.symm.trans hv1)).1
      · exact hab (phpVar_eq (by simpa [litNeg_fst] using hv1.symm.trans hv2)).1
      · simp [hb1] at hb2
    rcases hpC with rfl | rfl
    · exact hcontra i j hij (by
        simpa [litNeg_litNeg] using
          hres _ (mem_PHP.2 (Or.inl ⟨i, rfl⟩)) (by simp [phpPigeonClause]))
    · have hswap : phpHoleClause n i j k hij = phpHoleClause n j i k hij.symm := by
        ext l; simp [phpHoleClause, or_comm]
      exact hcontra j i hij.symm (by
        simpa [hswap, litNeg_litNeg] using
          hres _ (mem_PHP.2 (Or.inl ⟨j, rfl⟩)) (by simp [phpPigeonClause]))

/-! ### Generic Resolution Helpers -/

/-- Helper: resolving two clauses `D` (containing `l`) and `E` (containing `litNeg l`) yields
their resolvent as a `ResStep`. -/
theorem resStep_of_lit {V : Type*} [DecidableEq V] {Γ : CNF V} {D E R : Clause V}
    (hD : D ∈ Γ) (hE : E ∈ Γ) (l : Literal V) (hlD : l ∈ D.lits) (hnlE : litNeg l ∈ E.lits)
    (hR : R.lits = D.lits.erase l ∪ E.lits.erase (litNeg l)) : ResStep Γ R := by
  obtain ⟨v, b⟩ := l
  cases b
  · exact resStep_iff.2 (Or.inl ⟨E, hE, D, hD, v, isResolvent_iff.2 ⟨hnlE, hlD, by
      rw [hR, Finset.union_comm]; rfl⟩⟩)
  · exact resStep_iff.2 (Or.inl ⟨D, hD, E, hE, v, isResolvent_iff.2 ⟨hlD, hnlE, hR⟩⟩)

/-- Helper: resolve a clause `C` successively against a family of clauses `F k` (`k ∈ S`), where
each `F k` contains `litNeg (f k)` and `F k \ {litNeg (f k)} ⊆ Base` (`f : α → Literal V`),
stripping `{f k | k ∈ S}` from `C` and adding at most `Base` in at most `S.card` resolution
steps. -/
theorem resDeriv_strip_finset {V α : Type*} [DecidableEq V]
    {Γ : CNF V} {Base : LitSet V} (hntBase : ¬ IsTautological Base)
    (f : α → Literal V) (S : Finset α)
    (hf_disj : ∀ k ∈ S, f k ∉ Base ∧ litNeg (f k) ∉ Base)
    (hf_inj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, (f k₁).1 = (f k₂).1 → k₁ = k₂)
    (hF : ∀ k ∈ S, ∃ F ∈ Γ, litNeg (f k) ∈ F.lits ∧ F.lits.erase (litNeg (f k)) ⊆ Base)
    {C : Clause V} (hC : C ∈ Γ) (hCsub : C.lits ⊆ Base ∪ S.image f) :
    ∃ (Δ : CNF V) (N : ℕ) (R : Clause V),
      ResDeriv Γ Δ N ∧ N ≤ S.card + 1 ∧ R ∈ Δ ∧ R.lits ⊆ Base := by
  classical
  induction S using Finset.induction_on generalizing Γ C with
  | empty =>
    refine ⟨Γ, 1, C, .refl, by simp, hC, ?_⟩
    simpa using hCsub
  | @insert k S hkS ih =>
    by_cases hfk : f k ∈ C.lits
    · obtain ⟨F, hFΓ, hnf, hFsub⟩ := hF k (Finset.mem_insert_self k S)
      have hnt_Union : ¬ IsTautological (Base ∪ S.image f) := by
        rintro ⟨l, h1, h2⟩
        rw [Finset.mem_union] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hntBase ⟨l, h1, h2⟩
        · obtain ⟨k₂, hk2, heq⟩ := Finset.mem_image.1 h2
          have hdisj := hf_disj k₂ (Finset.mem_insert_of_mem hk2)
          exact hdisj.2 (by rw [heq, litNeg_litNeg]; exact h1)
        · obtain ⟨k₁, hk1, heq⟩ := Finset.mem_image.1 h1
          have hdisj := hf_disj k₁ (Finset.mem_insert_of_mem hk1)
          exact hdisj.2 (by rw [heq]; exact h2)
        · obtain ⟨k₁, hk1, heq1⟩ := Finset.mem_image.1 h1
          obtain ⟨k₂, hk2, heq2⟩ := Finset.mem_image.1 h2
          have hveq : (f k₁).1 = (f k₂).1 := by
            have h1' := congrArg Prod.fst heq1
            have h2' := congrArg Prod.fst heq2
            simp only [litNeg_fst] at h2'
            exact h1'.trans h2'.symm
          have hkeq :=
            hf_inj k₁ (Finset.mem_insert_of_mem hk1) k₂ (Finset.mem_insert_of_mem hk2) hveq
          subst hkeq
          rw [heq1] at heq2
          exact litNeg_ne_self l heq2.symm
      have hRsub : C.lits.erase (f k) ∪ F.lits.erase (litNeg (f k)) ⊆ Base ∪ S.image f := by
        intro l hl
        rcases Finset.mem_union.1 hl with h1 | h2
        · obtain ⟨hne, h1⟩ := Finset.mem_erase.1 h1
          rcases Finset.mem_union.1 (hCsub h1) with hB | hImg
          · exact Finset.mem_union_left _ hB
          · rw [Finset.image_insert, Finset.mem_insert] at hImg
            rcases hImg with rfl | hS
            · exact absurd rfl hne
            · exact Finset.mem_union_right _ hS
        · exact Finset.mem_union_left _ (hFsub h2)
      let C' : Clause V := ⟨_, not_isTautological_subset hRsub hnt_Union⟩
      have hstep : ResStep Γ C' := resStep_of_lit hC hFΓ (f k) hfk hnf rfl
      have hder1 : ResDeriv Γ (insert C' Γ) 2 := ResDeriv.refl.step hstep
      obtain ⟨Δ, N, R, hder2, hNle, hRmem, hRbase⟩ :=
        ih (fun j hj => hf_disj j (Finset.mem_insert_of_mem hj))
          (fun k₁ hk1 k₂ hk2 => hf_inj k₁ (Finset.mem_insert_of_mem hk1) k₂
            (Finset.mem_insert_of_mem hk2))
          (fun j hj => by
            obtain ⟨G, hG, h1, h2⟩ := hF j (Finset.mem_insert_of_mem hj)
            exact ⟨G, Finset.mem_insert_of_mem hG, h1, h2⟩)
          (Finset.mem_insert_self C' Γ) hRsub
      refine ⟨Δ, 2 + N - 1, R, hder1.trans hder2, ?_, hRmem, hRbase⟩
      rw [Finset.card_insert_of_notMem hkS]
      have hpos := hder2.pos
      omega
    · have hCsub' : C.lits ⊆ Base ∪ S.image f := by
        intro l hl
        rcases Finset.mem_union.1 (hCsub hl) with hB | hImg
        · exact Finset.mem_union_left _ hB
        · rw [Finset.image_insert, Finset.mem_insert] at hImg
          rcases hImg with rfl | hS
          · exact absurd hl hfk
          · exact Finset.mem_union_right _ hS
      obtain ⟨Δ, N, R, hder, hNle, hRmem, hRbase⟩ :=
        ih (fun j hj => hf_disj j (Finset.mem_insert_of_mem hj))
          (fun k₁ hk1 k₂ hk2 => hf_inj k₁ (Finset.mem_insert_of_mem hk1) k₂
            (Finset.mem_insert_of_mem hk2))
          (fun j hj => hF j (Finset.mem_insert_of_mem hj))
          hC hCsub'
      refine ⟨Δ, N, R, hder, ?_, hRmem, hRbase⟩
      rw [Finset.card_insert_of_notMem hkS]
      omega

/-! ### Cook's Polynomial-Size `ER` Proof of `PHP_n` [Cook 1976] -/

/-- Helper: build an extension sequence from a list of fresh steps whose target variables lie in
disjoint ranges above `bound`. -/
private theorem isExtensionSeq_of_fresh_list {Γ : CNF ℕ} {seq : List (ExtStep ℕ)}
    (hΓ : ∀ s ∈ seq, s.x ∉ Γ.vars)
    (hpair : seq.Pairwise fun s₁ s₂ => s₂.x ≠ s₁.x ∧ s₂.x ≠ s₁.p.1 ∧ s₂.x ≠ s₁.q.1) :
    IsExtensionSeq Γ seq := by
  induction seq generalizing Γ with
  | nil => exact .nil Γ
  | cons s rest ih =>
    rw [List.pairwise_cons] at hpair
    refine .cons (hΓ s List.mem_cons_self) (ih (fun t ht => ?_) hpair.2)
    rw [CNF.vars_union, s.vars_clauses, Finset.mem_union, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h2 | h3 | h4)
    · exact hΓ t (List.mem_cons_of_mem s ht) h1
    · exact (hpair.1 t ht).1 h2
    · exact (hpair.1 t ht).2.1 h3
    · exact (hpair.1 t ht).2.2 h4

theorem clauses_subset_extCNF_of_mem {V : Type*} [DecidableEq V] {s : ExtStep V}
    {seq : List (ExtStep V)} (hs : s ∈ seq) : s.clauses ⊆ extCNF seq := by
  induction seq with
  | nil => simp at hs
  | cons t rest ih =>
    rw [extCNF_cons]
    rcases List.mem_cons.1 hs with rfl | hrest
    · exact Finset.subset_union_left
    · exact (ih hrest).trans Finset.subset_union_right

/-- Helper: derive a hole clause `w_i ∨ w_j` in `≤ 11` resolution steps from the Cook reduction
extension clauses and `PHP_{m+1}` hole axioms. -/
private theorem cook_derive_hole_clause {Γ : CNF ℕ}
    {wi wj qi qj : ℕ} {lik ljk lim ljm lmk : Literal ℕ}
    (hdist : [wi, wj, qi, qj, lik.1, ljk.1, lim.1, ljm.1, lmk.1].Nodup)
    {Bi Bj Qim Qjm Qik Qjk Hij Him Hmk_i Hmk_j : Clause ℕ}
    (hBi : Bi ∈ Γ) (hBi_lits : Bi.lits = {(wi, true), lik, (qi, true)})
    (hBj : Bj ∈ Γ) (hBj_lits : Bj.lits = {(wj, true), ljk, (qj, true)})
    (hQim : Qim ∈ Γ) (hQim_lits : Qim.lits = {(qi, false), lim})
    (hQjm : Qjm ∈ Γ) (hQjm_lits : Qjm.lits = {(qj, false), ljm})
    (hQik : Qik ∈ Γ) (hQik_lits : Qik.lits = {(qi, false), lmk})
    (hQjk : Qjk ∈ Γ) (hQjk_lits : Qjk.lits = {(qj, false), lmk})
    (hHij : Hij ∈ Γ) (hHij_lits : Hij.lits = {litNeg lik, litNeg ljk})
    (hHim : Him ∈ Γ) (hHim_lits : Him.lits = {litNeg lim, litNeg ljm})
    (hHmk_i : Hmk_i ∈ Γ) (hHmk_i_lits : Hmk_i.lits = {litNeg lik, litNeg lmk})
    (hHmk_j : Hmk_j ∈ Γ) (hHmk_j_lits : Hmk_j.lits = {litNeg ljk, litNeg lmk}) :
    ∃ Δ N, ResDeriv Γ Δ N ∧ N ≤ 11 ∧
      ∃ C ∈ Δ, C.lits = {(wi, true), (wj, true)} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨hwi_wj, hwi_qi, hwi_qj, hwi_lik, hwi_ljk, hwi_lim, hwi_ljm, hwi_lmk⟩,
    ⟨hwj_qi, hwj_qj, hwj_lik, hwj_ljk, hwj_lim, hwj_ljm, hwj_lmk⟩,
    ⟨hqi_qj, hqi_lik, hqi_ljk, hqi_lim, hqi_ljm, hqi_lmk⟩,
    ⟨hqj_lik, hqj_ljk, hqj_lim, hqj_ljm, hqj_lmk⟩,
    ⟨hlik_ljk, hlik_lim, hlik_ljm, hlik_lmk⟩,
    ⟨hljk_lim, hljk_ljm, hljk_lmk⟩,
    ⟨hlim_ljm, hlim_lmk⟩,
    hljm_lmk, -⟩ := hdist
  let mkPair : ∀ (l₁ l₂ : Literal ℕ), l₁.1 ≠ l₂.1 → Clause ℕ := fun l₁ l₂ h =>
    Clause.pair l₁ l₂ fun he => h (by simpa using congrArg Prod.fst he)
  let mkTriple : ∀ (l₁ l₂ l₃ : Literal ℕ), l₁.1 ≠ l₂.1 → l₁.1 ≠ l₃.1 → l₂.1 ≠ l₃.1 →
      Clause ℕ := fun l₁ l₂ l₃ h12 h13 h23 =>
    ⟨{l₁, l₂, l₃}, by
      rintro ⟨m, hm1, hm2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with h | h | h
      · exact litNeg_ne_self _ h
      · exact h12 (by simpa using congrArg Prod.fst h)
      · exact h13 (by simpa using congrArg Prod.fst h)
      · exact h12 (by simpa using (congrArg Prod.fst h).symm)
      · exact litNeg_ne_self _ h
      · exact h23 (by simpa using congrArg Prod.fst h)
      · exact h13 (by simpa using (congrArg Prod.fst h).symm)
      · exact h23 (by simpa using (congrArg Prod.fst h).symm)
      · exact litNeg_ne_self _ h⟩
  let c1 := mkPair (qi, false) (litNeg ljm) (by simpa using hqi_ljm)
  let c2 := mkPair (qi, false) (qj, false) hqi_qj
  let c3 := mkPair (qi, false) (litNeg ljk) (by simpa using hqi_ljk)
  let c4 := mkPair (qj, false) (litNeg lik) (by simpa using hqj_lik)
  let c5 := mkTriple (wi, true) (qi, true) (litNeg ljk) hwi_qi (by simpa using hwi_ljk)
    (by simpa using hqi_ljk)
  let c6 := mkPair (wi, true) (litNeg ljk) (by simpa using hwi_ljk)
  let c7 := mkTriple (wi, true) (qi, true) (qj, false) hwi_qi hwi_qj hqi_qj
  let c8 := mkPair (wi, true) (qj, false) hwi_qj
  let c9 := mkTriple (wi, true) (wj, true) (qj, true) hwi_wj hwi_qj hwj_qj
  let c10 := mkPair (wi, true) (wj, true) hwi_wj
  have hs1 : ResStep Γ c1 := resStep_of_lit hQim hHim lim
    (by simp [hQim_lits]) (by simp [hHim_lits])
    (by
      ext l
      simp only [c1, mkPair, Clause.lits_pair, hQim_lits, hHim_lits, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
      have h1 : (qi, false) ≠ lim := fun h => hqi_lim (congrArg Prod.fst h)
      have h2 : litNeg ljm ≠ litNeg lim := fun h =>
        hlim_ljm (by simpa using (congrArg Prod.fst h).symm)
      grind)
  let Δ1 := insert c1 Γ
  have hs2 : ResStep Δ1 c2 := resStep_of_lit (Finset.mem_insert_of_mem hQjm)
    (Finset.mem_insert_self c1 Γ) ljm (by simp [hQjm_lits]) (by simp [c1, mkPair]) (by
    ext l
    simp only [c2, c1, mkPair, Clause.lits_pair, hQjm_lits, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, Finset.mem_erase]
    have h1 : (qj, false) ≠ ljm := fun h => hqj_ljm (congrArg Prod.fst h)
    have h2 : (qi, false) ≠ litNeg ljm := fun h => hqi_ljm (by simpa using congrArg Prod.fst h)
    grind)
  let Δ2 := insert c2 Δ1
  have hs3 : ResStep Δ2 c3 := resStep_of_lit
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hQik))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hHmk_j)) lmk
    (by simp [hQik_lits]) (by simp [hHmk_j_lits]) (by
    ext l
    simp only [c3, mkPair, Clause.lits_pair, hQik_lits, hHmk_j_lits, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
    have h1 : (qi, false) ≠ lmk := fun h => hqi_lmk (congrArg Prod.fst h)
    have h2 : litNeg ljk ≠ litNeg lmk := fun h => hljk_lmk (by simpa using congrArg Prod.fst h)
    grind)
  let Δ3 := insert c3 Δ2
  have hs4 : ResStep Δ3 c4 := resStep_of_lit
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hQjk)))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hHmk_i)))
    lmk (by simp [hQjk_lits]) (by simp [hHmk_i_lits]) (by
    ext l
    simp only [c4, mkPair, Clause.lits_pair, hQjk_lits, hHmk_i_lits, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
    have h1 : (qj, false) ≠ lmk := fun h => hqj_lmk (congrArg Prod.fst h)
    have h2 : litNeg lik ≠ litNeg lmk := fun h => hlik_lmk (by simpa using congrArg Prod.fst h)
    grind)
  let Δ4 := insert c4 Δ3
  have hs5 : ResStep Δ4 c5 := resStep_of_lit
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBi))))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hHij))))
    lik (by simp [hBi_lits]) (by simp [hHij_lits]) (by
    ext l
    simp only [c5, mkTriple, hBi_lits, hHij_lits, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, Finset.mem_erase]
    have h1 : (wi, true) ≠ lik := fun h => hwi_lik (congrArg Prod.fst h)
    have h2 : (qi, true) ≠ lik := fun h => hqi_lik (congrArg Prod.fst h)
    have h3 : litNeg ljk ≠ litNeg lik := fun h =>
      hlik_ljk (by simpa using (congrArg Prod.fst h).symm)
    grind)
  let Δ5 := insert c5 Δ4
  have hs6 : ResStep Δ5 c6 := resStep_of_lit
    (Finset.mem_insert_self c5 Δ4)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c3 Δ2)))
    (qi, true) (by simp [c5, mkTriple]) (by simp [c3, mkPair]) (by
    ext l
    simp only [c6, c5, c3, mkPair, mkTriple, Clause.lits_pair, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, litNeg_mk, Bool.not_true]
    have h1 : (wi, true) ≠ (qi, true) := fun h => hwi_qi (congrArg Prod.fst h)
    have h2 : litNeg ljk ≠ (qi, true) := fun h =>
      hqi_ljk (by simpa using (congrArg Prod.fst h).symm)
    have h3 : litNeg ljk ≠ (qi, false) := fun h =>
      hqi_ljk (by simpa using (congrArg Prod.fst h).symm)
    grind)
  let Δ6 := insert c6 Δ5
  have hs7 : ResStep Δ6 c7 := resStep_of_lit
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBi))))))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c4 Δ3)))
    lik (by simp [hBi_lits]) (by simp [c4, mkPair]) (by
    ext l
    simp only [c7, c4, mkPair, mkTriple, Clause.lits_pair, hBi_lits, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
    have h1 : (wi, true) ≠ lik := fun h => hwi_lik (congrArg Prod.fst h)
    have h2 : (qi, true) ≠ lik := fun h => hqi_lik (congrArg Prod.fst h)
    have h3 : (qj, false) ≠ litNeg lik := fun h => hqj_lik (by simpa using congrArg Prod.fst h)
    grind)
  let Δ7 := insert c7 Δ6
  have hs8 : ResStep Δ7 c8 := resStep_of_lit
    (Finset.mem_insert_self c7 Δ6)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c2 Δ1))))))
    (qi, true) (by simp [c7, mkTriple]) (by simp [c2, mkPair]) (by
    ext l
    simp only [c8, c7, c2, mkPair, mkTriple, Clause.lits_pair, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, litNeg_mk, Bool.not_true]
    have h1 : (wi, true) ≠ (qi, true) := fun h => hwi_qi (congrArg Prod.fst h)
    have h2 : (qj, false) ≠ (qi, true) := fun h => hqi_qj (congrArg Prod.fst h).symm
    have h3 : (qj, false) ≠ (qi, false) := fun h => hqi_qj (congrArg Prod.fst h).symm
    grind)
  let Δ8 := insert c8 Δ7
  have hs9 : ResStep Δ8 c9 := resStep_of_lit
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBj))))))))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c6 Δ5)))
    ljk (by simp [hBj_lits]) (by simp [c6, mkPair]) (by
    ext l
    simp only [c9, c6, mkPair, mkTriple, Clause.lits_pair, hBj_lits, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
    have h1 : (wj, true) ≠ ljk := fun h => hwj_ljk (congrArg Prod.fst h)
    have h2 : (qj, true) ≠ ljk := fun h => hqj_ljk (congrArg Prod.fst h)
    have h3 : (wi, true) ≠ litNeg ljk := fun h => hwi_ljk (by simpa using congrArg Prod.fst h)
    grind)
  let Δ9 := insert c9 Δ8
  have hs10 : ResStep Δ9 c10 := resStep_of_lit
    (Finset.mem_insert_self c9 Δ8)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self c8 Δ7))
    (qj, true) (by simp [c9, mkTriple]) (by simp [c8, mkPair]) (by
    ext l
    simp only [c10, c9, c8, mkPair, mkTriple, Clause.lits_pair, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, litNeg_mk, Bool.not_true]
    have h1 : (wi, true) ≠ (qj, true) := fun h => hwi_qj (congrArg Prod.fst h)
    have h2 : (wj, true) ≠ (qj, true) := fun h => hwj_qj (congrArg Prod.fst h)
    have h3 : (wi, true) ≠ (qj, false) := fun h => hwi_qj (congrArg Prod.fst h)
    grind)
  exact ⟨insert c10 Δ9, 11,
    ((((((((((ResDeriv.refl.step hs1).step hs2).step hs3).step hs4).step hs5).step
      hs6).step hs7).step hs8).step hs9).step hs10),
    le_rfl, c10, Finset.mem_insert_self c10 Δ9, by simp [c10, mkPair]⟩

/-- Helper: Cook's one-level inductive reduction from `phpOfLits L` (`m + 1` holes) to
`phpOfLits L'` (`m` holes) via `2 * (m + 1) * m` extension steps and `≤ 12 * (m + 1)^3`
resolution steps, placing all new extension variables in `[B, B + 2 * (m + 1) * m)`. -/
private theorem cook_reduce_one_level {m : ℕ} (hm : 1 ≤ m) (B : ℕ)
    (L : Fin (m + 2) → Fin (m + 1) → Literal ℕ) (hL : ValidLitGrid L)
    (hLlt : ∀ i k, (L i k).1 < B) :
    ∃ (L' : Fin (m + 1) → Fin m → Literal ℕ) (hL' : ValidLitGrid L')
      (seq : List (ExtStep ℕ)) (Δ : CNF ℕ) (r : ℕ),
      (∀ i k, (L' i k).1 < B + 2 * (m + 1) * m) ∧
      IsExtensionSeq (phpOfLits L hL) seq ∧
      (extCNF seq).card ≤ 6 * (m + 1) * m ∧
      (∀ v ∈ (extCNF seq).vars, v < B + 2 * (m + 1) * m) ∧
      (∀ v ∈ extVars seq, B ≤ v ∧ v < B + 2 * (m + 1) * m) ∧
      ResDeriv (phpOfLits L hL ∪ extCNF seq) Δ r ∧
      phpOfLits L' hL' ⊆ Δ ∧
      r ≤ 15 * (m + 1) ^ 3 := by
  let qVar (i : Fin (m + 1)) (k : Fin m) : ℕ := B + i.1 * m + k.1
  let wVar (i : Fin (m + 1)) (k : Fin m) : ℕ := B + (m + 1) * m + i.1 * m + k.1
  let pairs : List (Fin (m + 1) × Fin m) :=
    (List.finRange (m + 1)).flatMap fun i => (List.finRange m).map fun k => (i, k)
  have hpairs_len : pairs.length = (m + 1) * m := by
    simp [pairs, List.length_flatMap]
  have hpairs_nodup : pairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange m).map (fun _ _ h =>
      congrArg Prod.snd h), ?_⟩
    exact (List.nodup_finRange (m + 1)).imp fun {i₁ i₂} hne p h1 h2 => by
      simp only [List.mem_map] at h1 h2
      obtain ⟨_, -, rfl⟩ := h1
      obtain ⟨_, -, heq⟩ := h2
      exact hne (congrArg Prod.fst heq).symm
  have hpairs_mem : ∀ i k, (i, k) ∈ pairs := fun i k =>
    List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩⟩
  have hq_ge : ∀ i k, B ≤ qVar i k := fun i k => by dsimp [qVar]; omega
  have hq_lt : ∀ i k, qVar i k < B + (m + 1) * m := fun i k => by
    dsimp [qVar]; have := phpVar_lt m i k; unfold phpVar at this; omega
  have hw_ge : ∀ i k, B + (m + 1) * m ≤ wVar i k := fun i k => by dsimp [wVar]; omega
  have hw_lt : ∀ i k, wVar i k < B + 2 * (m + 1) * m := fun i k => by
    dsimp [wVar]; have := phpVar_lt m i k; unfold phpVar at this; nlinarith
  have hq_inj : Function.Injective (fun p : Fin (m + 1) × Fin m => qVar p.1 p.2) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    dsimp [qVar] at h
    have hEq : phpVar m i₁ k₁ = phpVar m i₂ k₂ := by unfold phpVar; omega
    exact phpVar_injective m hEq
  have hw_inj : Function.Injective (fun p : Fin (m + 1) × Fin m => wVar p.1 p.2) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    dsimp [wVar] at h
    have hEq : phpVar m i₁ k₁ = phpVar m i₂ k₂ := by unfold phpVar; omega
    exact phpVar_injective m hEq
  let lastP : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self _⟩
  let lastH : Fin (m + 1) := ⟨m, Nat.lt_succ_self _⟩
  let stepQ (p : Fin (m + 1) × Fin m) : ExtStep ℕ :=
    { x := qVar p.1 p.2
      p := L p.1.castSucc lastH
      q := L lastP p.2.castSucc
      x_ne_p := fun h => by have := hq_ge p.1 p.2; have := hLlt p.1.castSucc lastH; omega
      x_ne_q := fun h => by have := hq_ge p.1 p.2; have := hLlt lastP p.2.castSucc; omega
      p_ne_neg_q := fun h => by
        have hfst := congrArg Prod.fst h
        simp only [litNeg_fst] at hfst
        have h1 : p.1.1 = m + 1 := congrArg Fin.val (hL.eq hfst).1
        omega }
  let stepW (p : Fin (m + 1) × Fin m) : ExtStep ℕ :=
    { x := wVar p.1 p.2
      p := litNeg (L p.1.castSucc p.2.castSucc)
      q := (qVar p.1 p.2, false)
      x_ne_p := fun h => by
        have := hw_ge p.1 p.2; have := hLlt p.1.castSucc p.2.castSucc; simp at h; omega
      x_ne_q := fun h => by
        have := hw_ge p.1 p.2; have := hq_lt p.1 p.2; simp at h; omega
      p_ne_neg_q := fun h => by
        have hfst := congrArg Prod.fst h
        simp only [litNeg_fst] at hfst
        have := hLlt p.1.castSucc p.2.castSucc; have := hq_ge p.1 p.2; omega }
  let seqQ := pairs.map stepQ
  let seqW := pairs.map stepW
  let seq := seqQ ++ seqW
  let L' : Fin (m + 1) → Fin m → Literal ℕ := fun i k => (wVar i k, false)
  have hL' : ValidLitGrid L' := hw_inj
  have hseq_valid : IsExtensionSeq (phpOfLits L hL) seq := by
    refine isExtensionSeq_of_fresh_list (fun s hs hv => ?_) ?_
    · rw [vars_phpOfLits] at hv
      obtain ⟨⟨i, k⟩, -, heq⟩ := Finset.mem_image.1 hv
      have hlt := hLlt i k
      rcases List.mem_append.1 hs with h1 | h2
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
        have := hq_ge p.1 p.2; dsimp [stepQ] at heq; omega
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h2
        have := hw_ge p.1 p.2; dsimp [stepW] at heq; omega
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · refine List.pairwise_map.2 (hpairs_nodup.imp fun {p₁ p₂} hne => ?_)
        dsimp [stepQ]
        refine ⟨fun h => hne (hq_inj h.symm), ?_, ?_⟩
        · have := hq_ge p₂.1 p₂.2; have := hLlt p₁.1.castSucc lastH; omega
        · have := hq_ge p₂.1 p₂.2; have := hLlt lastP p₁.2.castSucc; omega
      · refine List.pairwise_map.2 (hpairs_nodup.imp fun {p₁ p₂} hne => ?_)
        dsimp [stepW]
        refine ⟨fun h => hne (hw_inj h.symm), ?_, ?_⟩
        · have := hw_ge p₂.1 p₂.2; have := hLlt p₁.1.castSucc p₁.2.castSucc; simp; omega
        · have := hw_ge p₂.1 p₂.2; have := hq_lt p₁.1 p₁.2; simp; omega
      · intro s₁ hs₁ s₂ hs₂
        obtain ⟨p₁, -, rfl⟩ := List.mem_map.1 hs₁
        obtain ⟨p₂, -, rfl⟩ := List.mem_map.1 hs₂
        dsimp [stepQ, stepW]
        have := hw_ge p₂.1 p₂.2; have := hq_lt p₁.1 p₁.2
        have := hLlt p₁.1.castSucc lastH; have := hLlt lastP p₁.2.castSucc
        omega
  have hstepQ_mem : ∀ i k, (stepQ (i, k)).clauses ⊆ extCNF seq := fun i k =>
    clauses_subset_extCNF_of_mem
      (List.mem_append_left seqW (List.mem_map.2 ⟨(i, k), hpairs_mem i k, rfl⟩))
  have hstepW_mem : ∀ i k, (stepW (i, k)).clauses ⊆ extCNF seq := fun i k =>
    clauses_subset_extCNF_of_mem
      (List.mem_append_right seqQ (List.mem_map.2 ⟨(i, k), hpairs_mem i k, rfl⟩))
  let Γ0 := phpOfLits L hL ∪ extCNF seq
  -- Part 1: Derive all pigeon clauses `P_i' = ⋁_{k < m} L' i k` for `i : Fin (m + 1)`.
  have hDerivePigeon : ∀ i : Fin (m + 1),
      ∃ Δ N, ResDeriv Γ0 Δ N ∧ N ≤ 3 * m + 4 ∧ pigeonClauseOfLits L' hL' i ∈ Δ := by
    intro i
    -- Step 1a: for each `k : Fin m`, resolve `(stepW (i, k)).clause2 = {¬w, ¬q}` and
    -- `(stepQ (i, k)).clause3 = {q, ¬L i m, ¬L (m+1) k}` on `q` to get
    -- `c_ik = {¬w, ¬L i m, ¬L (m+1) k}`.
    let cik (k : Fin m) : Clause ℕ :=
      ⟨{L' i k, litNeg (L i.castSucc lastH), litNeg (L lastP k.castSucc)}, by
        rintro ⟨l, h1, h2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have h1lt := hLlt i.castSucc lastH
        have h2lt := hLlt lastP k.castSucc
        have hw := hw_ge i k
        have hne12 : (L i.castSucc lastH).1 ≠ (L lastP k.castSucc).1 := fun h => by
          have := congrArg Fin.val (hL.eq h).1; dsimp [lastP] at this; omega
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
        · exact litNeg_ne_self _ h
        · have := congrArg Prod.fst h; simp [L'] at this; omega
        · have := congrArg Prod.fst h; simp [L'] at this; omega
        · have := congrArg Prod.fst h; simp [L'] at this; omega
        · exact litNeg_ne_self _ h
        · exact hne12 (by simpa using congrArg Prod.fst h)
        · have := congrArg Prod.fst h; simp [L'] at this; omega
        · exact hne12 (by simpa using (congrArg Prod.fst h).symm)
        · exact litNeg_ne_self _ h⟩
    have hDeriveCik : ∀ S : Finset (Fin m),
        ∃ Δ N, ResDeriv Γ0 Δ N ∧ N ≤ S.card + 1 ∧ ∀ k ∈ S, cik k ∈ Δ := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨Γ0, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | @insert k S hkS ih =>
        obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ih
        have hW2 : (stepW (i, k)).clause2 ∈ Δ := hΔ.subset (Finset.mem_union_right _
          (hstepW_mem i k (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))))
        have hQ3 : (stepQ (i, k)).clause3 ∈ Δ := hΔ.subset (Finset.mem_union_right _
          (hstepQ_mem i k (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))))
        have hstep : ResStep Δ (cik k) := resStep_of_lit hQ3 hW2 (qVar i k, true)
          (by simp [stepQ]) (by simp [stepW]) (by
          ext l
          simp only [cik, ExtStep.lits_clause3, ExtStep.lits_clause2, stepQ, stepW, L',
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase,
            litNeg_mk, Bool.not_true]
          have h1 : (qVar i k, true) ≠ litNeg (L i.castSucc lastH) := fun h => by
            have := congrArg Prod.fst h; simp at this
            have := hq_ge i k; have := hLlt i.castSucc lastH; omega
          have h2 : (qVar i k, true) ≠ litNeg (L lastP k.castSucc) := fun h => by
            have := congrArg Prod.fst h; simp at this
            have := hq_ge i k; have := hLlt lastP k.castSucc; omega
          have h3 : (wVar i k, false) ≠ (qVar i k, false) := fun h => by
            have := congrArg Prod.fst h; simp at this
            have := hw_ge i k; have := hq_lt i k; omega
          grind)
        refine ⟨insert (cik k) Δ, N + 1, hΔ.step hstep, ?_, fun k' hk' => ?_⟩
        · rw [Finset.card_insert_of_notMem hkS]; omega
        · rcases Finset.mem_insert.1 hk' with rfl | hk'S
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hmem k' hk'S)
    obtain ⟨Δ1, N1, hΔ1, hN1, hCik⟩ := hDeriveCik Finset.univ
    -- Step 1b: resolve `P_{m+1}` with `H_{i, m+1, m}` on `L (m+1) m`, then strip `L (m+1) k`
    -- using `cik k` (`k : Fin m`), arriving at a subclause of `{¬L i m} ∪ {L' i k | k}`.
    let Base1 : LitSet ℕ := insert (litNeg (L i.castSucc lastH)) (Finset.univ.image (L' i))
    have hntBase1 : ¬ IsTautological Base1 := by
      rintro ⟨l, h1, h2⟩
      simp only [Base1, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      have hlt := hLlt i.castSucc lastH
      rcases h1 with rfl | ⟨k₁, rfl⟩ <;> rcases h2 with h | ⟨k₂, h⟩
      · exact litNeg_ne_self _ h
      · have := congrArg Prod.fst h; simp [L'] at this; have := hw_ge i k₂; omega
      · have := congrArg Prod.fst h; simp [L'] at this; have := hw_ge i k₁; omega
      · simp [L'] at h
    let pm1 : Clause ℕ := pigeonClauseOfLits L hL lastP
    have hne_i_last : i.castSucc ≠ lastP := fun h => by
      have := congrArg Fin.val h; dsimp [lastP] at this; omega
    let him : Clause ℕ := holeClauseOfLits L hL i.castSucc lastP lastH hne_i_last
    -- Strip `L lastP k` for all `k : Fin (m + 1)` from `pm1` using `him` (for `k = lastH`) and
    -- `cik k` (for `k < m`)!
    obtain ⟨Δ2, N2, R1, hΔ2, hN2, hR1mem, hR1sub⟩ :=
      resDeriv_strip_finset (Γ := Δ1) hntBase1 (L lastP) Finset.univ
        (fun k _ => by
          simp only [Base1, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
          have h1 : L lastP k ≠ litNeg (L i.castSucc lastH) := fun h => by
            have := congrArg Fin.val (hL.eq (by simpa using congrArg Prod.fst h)).1
            dsimp [lastP] at this; omega
          have h2 : ∀ k', L' i k' ≠ L lastP k := fun k' h => by
            have := congrArg Prod.fst h; simp [L'] at this
            have := hw_ge i k'; have := hLlt lastP k; omega
          have h3 : litNeg (L lastP k) ≠ litNeg (L i.castSucc lastH) := fun h => by
            have := congrArg Fin.val (hL.eq (by simpa using congrArg Prod.fst h)).1
            dsimp [lastP] at this; omega
          have h4 : ∀ k', L' i k' ≠ litNeg (L lastP k) := fun k' h => by
            have := congrArg Prod.fst h; simp [L'] at this
            have := hw_ge i k'; have := hLlt lastP k; omega
          exact ⟨⟨h1, not_exists.2 h2⟩, ⟨h3, not_exists.2 h4⟩⟩)
        (fun k₁ _ k₂ _ hv => (hL.eq hv).2)
        (fun k _ => by
          by_cases hkm : k.1 < m
          · let k' : Fin m := ⟨k.1, hkm⟩
            have hkeq : k'.castSucc = k := Fin.ext rfl
            refine ⟨cik k', hCik k' (Finset.mem_univ _), by rw [← hkeq]; simp [cik], ?_⟩
            intro l hl
            obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
            simp only [cik, hkeq, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · exact Finset.mem_insert_self _ _
            · exact absurd rfl hne
          · have hkeq : k = lastH := Fin.ext (by dsimp [lastH]; omega)
            subst hkeq
            refine ⟨him, hΔ1.subset (Finset.mem_union_left _
              (holeClauseOfLits_mem_phpOfLits L hL _ _ _ _)), by simp [him], ?_⟩
            intro l hl
            obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
            simp only [him, lits_holeClauseOfLits, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact absurd rfl hne)
        (hΔ1.subset (Finset.mem_union_left _ (pigeonClauseOfLits_mem_phpOfLits L hL lastP)))
        (by simp)
    -- Step 1c: Now strip `L i.castSucc k` (`k : Fin (m + 1)`) from `P_i^{m+1}` using `R1`
    -- (for `k = lastH`, unless `¬L i m ∉ R1` in which case `R1 ⊆ P_i'` already!) and
    -- `(stepW (i, k)).clause1 = {L' i k, ¬L i k}` (for `k < m`)!
    let Pi' := pigeonClauseOfLits L' hL' i
    by_cases hR1has : litNeg (L i.castSucc lastH) ∈ R1.lits
    · obtain ⟨Δ3, N3, R2, hΔ3, hN3, hR2mem, hR2sub⟩ :=
        resDeriv_strip_finset (Γ := Δ2) Pi'.nontaut (L i.castSucc) Finset.univ
          (fun k _ => by
            simp only [Pi', lits_pigeonClauseOfLits, Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨k', hk'⟩
            · have := congrArg Prod.fst hk'; simp [L'] at this
              have := hw_ge i k'; have := hLlt i.castSucc k; omega
            · have := congrArg Prod.fst hk'; simp [L'] at this
              have := hw_ge i k'; have := hLlt i.castSucc k; omega)
          (fun k₁ _ k₂ _ hv => (hL.eq hv).2)
          (fun k _ => by
            by_cases hkm : k.1 < m
            · let k' : Fin m := ⟨k.1, hkm⟩
              have hkeq : k'.castSucc = k := Fin.ext rfl
              refine ⟨(stepW (i, k')).clause1, hΔ2.subset (hΔ1.subset (Finset.mem_union_right _
                (hstepW_mem i k' (ExtStep.mem_clauses.2 (Or.inl rfl))))),
                by simp [stepW, hkeq], ?_⟩
              intro l hl
              obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
              simp only [ExtStep.lits_clause1, stepW, hkeq, Finset.mem_insert,
                Finset.mem_singleton] at hl
              rcases hl with rfl | rfl
              · exact Finset.mem_image_of_mem (L' i) (Finset.mem_univ k')
              · exact absurd rfl hne
            · have hkeq : k = lastH := Fin.ext (by dsimp [lastH]; omega)
              subst hkeq
              refine ⟨R1, hR1mem, hR1has, fun l hl => ?_⟩
              obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
              rcases Finset.mem_insert.1 (hR1sub hl) with rfl | himg
              · exact absurd rfl hne
              · simpa [Pi'] using himg)
          (hΔ2.subset (hΔ1.subset (Finset.mem_union_left _
            (pigeonClauseOfLits_mem_phpOfLits L hL i.castSucc))))
          (by simp)
      have hweak : ResStep Δ3 Pi' := resStep_iff.2 (Or.inr ⟨R2, hR2mem, isWeakening_iff.2 hR2sub⟩)
      have htot := (hΔ1.trans hΔ2).trans (hΔ3.step hweak)
      refine ⟨insert Pi' Δ3, _, htot, ?_, Finset.mem_insert_self Pi' Δ3⟩
      simp only [Finset.card_univ, Fintype.card_fin] at hN1 hN2 hN3
      have h1 := hΔ1.pos; have h2 := hΔ2.pos; have h3 := hΔ3.pos
      omega
    · have hR1sub' : R1.lits ⊆ Pi'.lits := by
        intro l hl
        rcases Finset.mem_insert.1 (hR1sub hl) with rfl | himg
        · exact absurd hl hR1has
        · simpa [Pi'] using himg
      have hweak : ResStep Δ2 Pi' := resStep_iff.2 (Or.inr ⟨R1, hR1mem, isWeakening_iff.2 hR1sub'⟩)
      have htot := hΔ1.trans (hΔ2.step hweak)
      refine ⟨insert Pi' Δ2, _, htot, ?_, Finset.mem_insert_self Pi' Δ2⟩
      simp only [Finset.card_univ, Fintype.card_fin] at hN1 hN2
      have h1 := hΔ1.pos; have h2 := hΔ2.pos
      omega
  -- Part 2: Combine all pigeon clauses (`m + 1` of them) and all hole clauses
  -- (`(m + 1) * (m + 1) * m` triples) into a single `ResDeriv` from `Γ0`.
  have hAllPigeons : ∀ S : Finset (Fin (m + 1)),
      ∃ Δ N, ResDeriv Γ0 Δ N ∧ N ≤ S.card * (3 * m + 3) + 1 ∧
        ∀ i ∈ S, pigeonClauseOfLits L' hL' i ∈ Δ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨Γ0, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert i S hiS ih =>
      obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ih
      obtain ⟨Δi, Ni, hΔi, hNile, himem⟩ := hDerivePigeon i
      have hΔi' : ResDeriv Δ (Δi ∪ Δ) Ni := by
        have h1 := hΔi.mono_union Δ
        rwa [Finset.union_eq_right.2 hΔ.subset] at h1
      refine ⟨Δi ∪ Δ, N + Ni - 1, hΔ.trans hΔi', ?_, fun j hj => ?_⟩
      · rw [Finset.card_insert_of_notMem hiS, Nat.add_mul, one_mul]
        have h1 := hΔ.pos; have h2 := hΔi.pos; omega
      · rcases Finset.mem_insert.1 hj with rfl | hjS
        · exact Finset.mem_union_left _ himem
        · exact Finset.mem_union_right _ (hmem j hjS)
  obtain ⟨ΔP, NP, hΔP, hNP, hPmem⟩ := hAllPigeons Finset.univ
  have hDeriveHole : ∀ (i j : Fin (m + 1)) (k : Fin m) (hij : i ≠ j),
      ∃ Δ N, ResDeriv Γ0 Δ N ∧ N ≤ 11 ∧ holeClauseOfLits L' hL' i j k hij ∈ Δ := by
    intro i j k hij
    have hdist : [wVar i k, wVar j k, qVar i k, qVar j k,
        (L i.castSucc k.castSucc).1, (L j.castSucc k.castSucc).1,
        (L i.castSucc lastH).1, (L j.castSucc lastH).1,
        (L lastP k.castSucc).1].Nodup := by
      have hw1 := hw_ge i k; have hw2 := hw_ge j k
      have hq1 := hq_ge i k; have hq2 := hq_ge j k
      have hq1' := hq_lt i k; have hq2' := hq_lt j k
      have hl1 := hLlt i.castSucc k.castSucc; have hl2 := hLlt j.castSucc k.castSucc
      have hl3 := hLlt i.castSucc lastH; have hl4 := hLlt j.castSucc lastH
      have hl5 := hLlt lastP k.castSucc
      have hwij : wVar i k ≠ wVar j k := fun h =>
        hij (congrArg Prod.fst (hw_inj (a₁ := (i, k)) (a₂ := (j, k)) h))
      have hqij : qVar i k ≠ qVar j k := fun h =>
        hij (congrArg Prod.fst (hq_inj (a₁ := (i, k)) (a₂ := (j, k)) h))
      have hne_ik_jk : (L i.castSucc k.castSucc).1 ≠ (L j.castSucc k.castSucc).1 := fun h =>
        hij (Fin.castSucc_injective _ (hL.eq h).1)
      have hne_ik_im : (L i.castSucc k.castSucc).1 ≠ (L i.castSucc lastH).1 := fun h => by
        have := congrArg Fin.val (hL.eq h).2; dsimp [lastH] at this; omega
      have hne_ik_jm : (L i.castSucc k.castSucc).1 ≠ (L j.castSucc lastH).1 := fun h =>
        hij (Fin.castSucc_injective _ (hL.eq h).1)
      have hne_ik_mk : (L i.castSucc k.castSucc).1 ≠ (L lastP k.castSucc).1 := fun h => by
        have := congrArg Fin.val (hL.eq h).1; dsimp [lastP] at this; omega
      have hne_jk_im : (L j.castSucc k.castSucc).1 ≠ (L i.castSucc lastH).1 := fun h =>
        hij.symm (Fin.castSucc_injective _ (hL.eq h).1)
      have hne_jk_jm : (L j.castSucc k.castSucc).1 ≠ (L j.castSucc lastH).1 := fun h => by
        have := congrArg Fin.val (hL.eq h).2; dsimp [lastH] at this; omega
      have hne_jk_mk : (L j.castSucc k.castSucc).1 ≠ (L lastP k.castSucc).1 := fun h => by
        have := congrArg Fin.val (hL.eq h).1; dsimp [lastP] at this; omega
      have hne_im_jm : (L i.castSucc lastH).1 ≠ (L j.castSucc lastH).1 := fun h =>
        hij (Fin.castSucc_injective _ (hL.eq h).1)
      have hne_im_mk : (L i.castSucc lastH).1 ≠ (L lastP k.castSucc).1 := fun h => by
        have := congrArg Fin.val (hL.eq h).1; dsimp [lastP] at this; omega
      have hne_jm_mk : (L j.castSucc lastH).1 ≠ (L lastP k.castSucc).1 := fun h => by
        have := congrArg Fin.val (hL.eq h).1; dsimp [lastP] at this; omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hwij, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨hqij, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega⟩,
        ⟨hne_ik_jk, hne_ik_im, hne_ik_jm, hne_ik_mk⟩,
        ⟨hne_jk_im, hne_jk_jm, hne_jk_mk⟩,
        ⟨hne_im_jm, hne_im_mk⟩,
        hne_jm_mk⟩
    have hne_cs : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
    have hne_i_last : i.castSucc ≠ lastP := fun h => by
      have := congrArg Fin.val h; dsimp [lastP] at this; omega
    have hne_j_last : j.castSucc ≠ lastP := fun h => by
      have := congrArg Fin.val h; dsimp [lastP] at this; omega
    obtain ⟨Δ, N, hΔ, hNle, C, hCmem, hClits⟩ :=
      cook_derive_hole_clause (Γ := Γ0) hdist
        (Finset.mem_union_right _ (hstepW_mem i k (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))))
        (by simp [stepW])
        (Finset.mem_union_right _ (hstepW_mem j k (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))))
        (by simp [stepW])
        (Finset.mem_union_right _ (hstepQ_mem i k (ExtStep.mem_clauses.2 (Or.inl rfl))))
        (by simp [stepQ])
        (Finset.mem_union_right _ (hstepQ_mem j k (ExtStep.mem_clauses.2 (Or.inl rfl))))
        (by simp [stepQ])
        (Finset.mem_union_right _ (hstepQ_mem i k (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))))
        (by simp [stepQ])
        (Finset.mem_union_right _ (hstepQ_mem j k (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))))
        (by simp [stepQ])
        (Finset.mem_union_left _
          (holeClauseOfLits_mem_phpOfLits L hL i.castSucc j.castSucc k.castSucc hne_cs))
        (by simp)
        (Finset.mem_union_left _
          (holeClauseOfLits_mem_phpOfLits L hL i.castSucc j.castSucc lastH hne_cs))
        (by simp)
        (Finset.mem_union_left _
          (holeClauseOfLits_mem_phpOfLits L hL i.castSucc lastP k.castSucc hne_i_last))
        (by simp)
        (Finset.mem_union_left _
          (holeClauseOfLits_mem_phpOfLits L hL j.castSucc lastP k.castSucc hne_j_last))
        (by simp)
    have hEqC : C = holeClauseOfLits L' hL' i j k hij := Clause.ext (by simpa [L'] using hClits)
    exact ⟨Δ, N, hΔ, hNle, hEqC ▸ hCmem⟩
  have hAllHoles : ∀ S : Finset (Fin (m + 1) × Fin (m + 1) × Fin m),
      ∃ Δ N, ResDeriv ΔP Δ N ∧ N ≤ S.card * 10 + 1 ∧
        ∀ t ∈ S, ∀ hij : t.1 ≠ t.2.1, holeClauseOfLits L' hL' t.1 t.2.1 t.2.2 hij ∈ Δ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ΔP, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert t S htS ih =>
      obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ih
      by_cases hij : t.1 ≠ t.2.1
      · obtain ⟨Δt, Nt, hΔt, hNtle, htmem⟩ := hDeriveHole t.1 t.2.1 t.2.2 hij
        have hΔt' : ResDeriv Δ (Δt ∪ Δ) Nt := by
          have h1 := hΔt.mono_union Δ
          rwa [Finset.union_eq_right.2 (hΔP.subset.trans hΔ.subset)] at h1
        refine ⟨Δt ∪ Δ, N + Nt - 1, hΔ.trans hΔt', ?_, fun u hu huij => ?_⟩
        · rw [Finset.card_insert_of_notMem htS, Nat.add_mul, one_mul]
          have h1 := hΔ.pos; have h2 := hΔt.pos; omega
        · rcases Finset.mem_insert.1 hu with rfl | huS
          · exact Finset.mem_union_left _ htmem
          · exact Finset.mem_union_right _ (hmem u huS huij)
      · refine ⟨Δ, N, hΔ, ?_, fun u hu huij => ?_⟩
        · rw [Finset.card_insert_of_notMem htS, Nat.add_mul, one_mul]; omega
        · rcases Finset.mem_insert.1 hu with rfl | huS
          · exact absurd huij hij
          · exact hmem u huS huij
  obtain ⟨ΔH, NH, hΔH, hNH, hHmem⟩ := hAllHoles Finset.univ
  refine ⟨L', hL', seq, ΔH, NP + NH - 1, fun i k => hw_lt i k, hseq_valid, ?_, ?_, ?_,
    hΔP.trans hΔH, ?_, ?_⟩
  · have hcard_ext : ∀ sl : List (ExtStep ℕ), (extCNF sl).card ≤ 3 * sl.length := by
      intro sl
      induction sl with
      | nil => simp
      | cons s rest ih =>
        rw [extCNF_cons, List.length_cons]
        have := s.card_clauses_le
        have := Finset.card_union_le s.clauses (extCNF rest)
        omega
    have hlen : seq.length = 2 * (m + 1) * m := by simp [seq, seqQ, seqW, hpairs_len]; ring
    have := hcard_ext seq
    nlinarith
  · have hvars_ext : ∀ sl : List (ExtStep ℕ),
        (∀ s ∈ sl, s.x < B + 2 * (m + 1) * m ∧ s.p.1 < B + 2 * (m + 1) * m ∧
          s.q.1 < B + 2 * (m + 1) * m) →
        ∀ v ∈ (extCNF sl).vars, v < B + 2 * (m + 1) * m := by
      intro sl
      induction sl with
      | nil => intro _ v hv; simp at hv
      | cons s rest ih =>
        intro hall v hv
        rw [extCNF_cons, CNF.vars_union, s.vars_clauses, Finset.mem_union,
          Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with (rfl | rfl | rfl) | hr
        · exact (hall s List.mem_cons_self).1
        · exact (hall s List.mem_cons_self).2.1
        · exact (hall s List.mem_cons_self).2.2
        · exact ih (fun t ht => hall t (List.mem_cons_of_mem s ht)) v hr
    refine hvars_ext seq fun s hs => ?_
    rcases List.mem_append.1 hs with h1 | h2
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
      dsimp [stepQ]
      have := hq_lt p.1 p.2; have := hLlt p.1.castSucc lastH; have := hLlt lastP p.2.castSucc
      exact ⟨by nlinarith, by omega, by omega⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h2
      dsimp [stepW]
      have h1 := hw_lt p.1 p.2; have h2 := hLlt p.1.castSucc p.2.castSucc; have h3 := hq_lt p.1 p.2
      exact ⟨h1, by simpa [litNeg_fst] using Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _),
        by nlinarith⟩
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := mem_extVars.1 hv
    rcases List.mem_append.1 hs with h1 | h2
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
      exact ⟨hq_ge p.1 p.2, (hq_lt p.1 p.2).trans (by nlinarith)⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h2
      dsimp [stepW]
      exact ⟨by have := hw_ge p.1 p.2; omega, hw_lt p.1 p.2⟩
  · intro C hC
    rcases mem_phpOfLits.1 hC with ⟨i, rfl⟩ | ⟨i, j, k, hij, rfl⟩
    · exact hΔH.subset (hPmem i (Finset.mem_univ i))
    · exact hHmem (i, j, k) (Finset.mem_univ _) hij
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hNP hNH
    have hpoly : (m + 1) * (3 * m + 3) + (m + 1) * ((m + 1) * m) * 10 + 1 ≤
        15 * (m + 1) ^ 3 := by nlinarith
    omega

/-- Clean lifting lemma: if `IsExtensionSeq A seq` and `Disjoint (extVars seq) B.vars`, then
`IsExtensionSeq B seq`. -/
theorem isExtensionSeq_of_disjoint_vars {V : Type*} [DecidableEq V] {A B : CNF V}
    {seq : List (ExtStep V)} (hseq : IsExtensionSeq A seq)
    (hdisj : Disjoint (extVars seq) B.vars) : IsExtensionSeq B seq := by
  induction hseq generalizing B with
  | nil => exact .nil B
  | @cons A s rest _ hrest ih =>
    refine .cons (Finset.disjoint_left.1 hdisj (by simp)) (ih ?_)
    refine Finset.disjoint_right.2 fun v hvB hvrest => ?_
    rw [CNF.vars_union, Finset.mem_union] at hvB
    rcases hvB with h1 | h2
    · exact Finset.disjoint_left.1 hdisj (by simp [hvrest]) h1
    · exact Finset.disjoint_left.1 hrest.disjoint_vars hvrest
        (CNF.vars_mono Finset.subset_union_right h2)

/-- **Cook's `ER` proof of `phpOfLits L`** [Cook 1976]: any valid literal grid `L` for `PHP_m`
(`m ≥ 1`) with variables `< B` admits an extended resolution proof of size at most
`21 * m ^ 4 + 3` using only extension variables `≥ B`. -/
theorem erProof_phpOfLits :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (B : ℕ) (L : Fin (m + 1) → Fin m → Literal ℕ) (hL : ValidLitGrid L),
        (∀ i k, (L i k).1 < B) →
        ∃ (seq : List (ExtStep ℕ)) (r : ℕ),
          IsExtensionSeq (phpOfLits L hL) seq ∧
          (∀ v ∈ extVars seq, B ≤ v) ∧
          ResProof (phpOfLits L hL ∪ extCNF seq) r ∧
          (extCNF seq).card + r ≤ 21 * m ^ 4 + 3
  | 0, hm, _, _, _, _ => absurd hm (by omega)
  | 1, _, B, L, hL, _ => by
    let p0 : Fin 2 := ⟨0, by decide⟩
    let p1 : Fin 2 := ⟨1, by decide⟩
    let h0 : Fin 1 := ⟨0, by decide⟩
    have h01 : p0 ≠ p1 := by decide
    let Γ := phpOfLits L hL
    have hP0 : Clause.unit (L p0 h0) ∈ Γ := by
      have hm := pigeonClauseOfLits_mem_phpOfLits L hL p0
      have heq : pigeonClauseOfLits L hL p0 = Clause.unit (L p0 h0) := by
        ext l; simp [h0]
      rwa [← heq]
    have hP1 : Clause.unit (L p1 h0) ∈ Γ := by
      have hm := pigeonClauseOfLits_mem_phpOfLits L hL p1
      have heq : pigeonClauseOfLits L hL p1 = Clause.unit (L p1 h0) := by
        ext l; simp [h0]
      rwa [← heq]
    have hH : Clause.pair (litNeg (L p0 h0)) (litNeg (L p1 h0)) (by
      intro h; exact h01 (hL.eq (by simpa using congrArg Prod.fst h)).1) ∈ Γ :=
      holeClauseOfLits_mem_phpOfLits L hL p0 p1 h0 h01
    have hne : (L p0 h0).1 ≠ (L p1 h0).1 := fun h => h01 (hL.eq h).1
    have hs1 : ResStep Γ (Clause.unit (litNeg (L p1 h0))) :=
      resStep_of_lit hP0 hH (L p0 h0) (by simp) (by simp) (by
        ext l
        simp only [Clause.lits_unit, Clause.lits_pair, Finset.erase_singleton, Finset.empty_union,
          Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        have h1 : litNeg (L p1 h0) ≠ litNeg (L p0 h0) := fun h =>
          hne (by simpa using (congrArg Prod.fst h).symm)
        grind)
    let Δ1 := insert (Clause.unit (litNeg (L p1 h0))) Γ
    have hs2 : ResStep Δ1 Clause.empty :=
      resStep_of_lit (Finset.mem_insert_of_mem hP1) (Finset.mem_insert_self _ _) (L p1 h0)
        (by simp) (by simp) (by ext l; simp)
    refine ⟨[], 3, .nil _, by simp, resProof_iff.2 ⟨insert Clause.empty Δ1, ?_,
      Finset.mem_insert_self _ _⟩, by simp⟩
    simpa [Γ] using (ResDeriv.refl.step hs1).step hs2
  | m + 2, _, B, L, hL, hLlt => by
    obtain ⟨L', hL', seq1, Δ1, r1, hL'lt, hseq1, hcard1, hvars1, hseq1vars, hΔ1, hsub', hr1⟩ :=
      cook_reduce_one_level (m := m + 1) (Nat.succ_pos m) B L hL hLlt
    obtain ⟨seq2, r2, hseq2, hseq2vars, hres2, hbound2⟩ :=
      erProof_phpOfLits (m + 1) (Nat.succ_pos m) (B + 2 * (m + 2) * (m + 1)) L' hL' hL'lt
    have hdisj2 : Disjoint (extVars seq2) (phpOfLits L hL ∪ extCNF seq1).vars := by
      refine Finset.disjoint_left.2 fun v hv2 hv1 => ?_
      have hge := hseq2vars v hv2
      rw [CNF.vars_union, Finset.mem_union] at hv1
      rcases hv1 with hLmem | hE1
      · rw [vars_phpOfLits] at hLmem
        obtain ⟨⟨i, k⟩, -, rfl⟩ := Finset.mem_image.1 hLmem
        dsimp only at hge
        have := hLlt i k; omega
      · have hlt := hvars1 v hE1
        have hEqB : B + 2 * (m + 1 + 1) * (m + 1) = B + 2 * (m + 2) * (m + 1) := by ring
        omega
    have hseq2_lift : IsExtensionSeq (phpOfLits L hL ∪ extCNF seq1) seq2 :=
      isExtensionSeq_of_disjoint_vars hseq2 hdisj2
    have hseq_all : IsExtensionSeq (phpOfLits L hL) (seq1 ++ seq2) := hseq1.append hseq2_lift
    obtain ⟨Θ2, hΘ2, hempty2⟩ := resProof_iff.1 hres2
    have hΔ1_ext : ResDeriv (phpOfLits L hL ∪ extCNF (seq1 ++ seq2)) (Δ1 ∪ extCNF seq2) r1 := by
      rw [extCNF_append, ← Finset.union_assoc]
      exact hΔ1.mono_union (extCNF seq2)
    have hsub_base : phpOfLits L' hL' ∪ extCNF seq2 ⊆ Δ1 ∪ extCNF seq2 :=
      Finset.union_subset_union hsub' Finset.Subset.rfl
    have hΘ2_ext : ResDeriv (Δ1 ∪ extCNF seq2) (Θ2 ∪ (Δ1 ∪ extCNF seq2)) r2 := by
      have h1 := hΘ2.mono_union (Δ1 ∪ extCNF seq2)
      rwa [Finset.union_eq_right.2 hsub_base] at h1
    have hcomb := hΔ1_ext.trans hΘ2_ext
    refine ⟨seq1 ++ seq2, r1 + r2 - 1, hseq_all, ?_,
      resProof_iff.2 ⟨Θ2 ∪ (Δ1 ∪ extCNF seq2), hcomb, Finset.mem_union_left _ hempty2⟩, ?_⟩
    · intro v hv
      obtain ⟨s, hs, rfl⟩ := mem_extVars.1 hv
      rcases List.mem_append.1 hs with h1 | h2
      · exact (hseq1vars s.x (mem_extVars.2 ⟨s, h1, rfl⟩)).1
      · have := hseq2vars s.x (mem_extVars.2 ⟨s, h2, rfl⟩); omega
    · rw [extCNF_append]
      have hc := Finset.card_union_le (extCNF seq1) (extCNF seq2)
      have hr1p := hΔ1.pos; have hr2p := hΘ2.pos
      have hcard1' : (extCNF seq1).card ≤ 6 * (m + 2) * (m + 1) := hcard1
      have hr1' : r1 ≤ 15 * (m + 2) ^ 3 := hr1
      have hpoly : 6 * (m + 2) * (m + 1) + 15 * (m + 2) ^ 3 + (21 * (m + 1) ^ 4 + 3) ≤
          21 * (m + 2) ^ 4 + 3 := by nlinarith
      omega

/-- **Cook [1976]**: `PHP_n` (`n ≥ 1`) admits extended resolution proofs of size
`≤ 21 * n^4 + 3`. -/
theorem sizeER_PHP_le {n : ℕ} (hn : 1 ≤ n) :
    sizeER (PHP n) ≤ (21 * n ^ 4 + 3 : ℕ) := by
  obtain ⟨seq, r, hseq, -, hres, hle⟩ :=
    erProof_phpOfLits n hn ((n + 1) * n) (phpLitGrid n) (validLitGrid_phpLitGrid n) (phpVar_lt n)
  exact (sizeER_le_of_erProof
    (erProof_iff.2 ⟨extCNF seq, r, isExtension_iff.2 ⟨seq, hseq, rfl⟩, hres, rfl⟩)).trans
    (Nat.cast_le.2 hle)


end Papers.lipics_itcs_2023_101
