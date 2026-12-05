module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Grand Motzkin paths and
   $\{0,1,2\}$-trees -- a simple bijection", arXiv:2308.07884, https://arxiv.org/abs/2308.07884.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07884.GeneratingSeries
public import Papers.arxiv_2308_07884.GrandMotzkinBijection
public import Papers.arxiv_2308_07884.TreesPaths
public import Papers.arxiv_2308_07884.TrinomialResidue

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Enumerative Bridges Between Formal Generating Series and Combinatorial Types

This module connects the algebraic generating series in `GeneratingSeries` and `TrinomialResidue`
with the explicit finite types and bijections in `TreesPaths` and `GrandMotzkinBijection` from
Helmut Prodinger, *"Grand Motzkin paths and $\{0,1,2\}$-trees -- a simple bijection"*
(`arXiv:2308.07884v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.07884».coeff_orderedTreeSeries_eq_card`:
  `PowerSeries.coeff (n + 1) (orderedTreeSeries R) =`
  `(Fintype.card (OrderedTreeOfNodes (n + 1)) : R)`.
- `Papers.«arxiv-2308.07884».coeff_unaryBinaryTreeSeries_eq_card`:
  `PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries R) =`
  `(Fintype.card (UnaryBinaryTree (n + 1)) : R)`.
- `Papers.«arxiv-2308.07884».coeff_levelMotzkinSeries_eq_card`,
  `Papers.«arxiv-2308.07884».card_motzkinPathToLevel_eq_intTrinomialCoeff`:
  `PowerSeries.coeff n (levelMotzkinSeries R k) = (Fintype.card (MotzkinPathToLevel n k) : R)`, and
  therefore `(Fintype.card (MotzkinPathToLevel n k) : ℤ)` equals the trinomial difference
  $\binom{n, 3}{n - k} - \binom{n, 3}{n - k - 2}$.
- `Papers.«arxiv-2308.07884».UnaryBinaryTreeTuple`,
  `Papers.«arxiv-2308.07884».coeff_unaryBinaryTreeSeries_pow_eq_card`,
  `Papers.«arxiv-2308.07884».card_unaryBinaryTreeTuple_eq_intTrinomialCoeff`:
  $j$-tuples of $\{0,1,2\}$-trees on $n$ total vertices and their enumeration by $[X^n] Q(X)^j =
  \binom{n - 1, 3}{n - j} - \binom{n - 1, 3}{n - j - 2}$ for $n \ge 1$.
- `Papers.«arxiv-2308.07884».coeff_grandMotzkinSeries_eq_card`,
  `Papers.«arxiv-2308.07884».card_grandMotzkinPath_eq_centralTrinomial`,
  `Papers.«arxiv-2308.07884».card_superRootedUnaryBinaryTree_eq_centralTrinomial`,
  `Papers.«arxiv-2308.07884».coeff_superTreeSeries_eq_card`:
  `PowerSeries.coeff n (grandMotzkinSeries R) = (Fintype.card (GrandMotzkinPath n) : R)`, and hence
  `Fintype.card (GrandMotzkinPath n) = Nat.centralTrinomial n` and
  `Fintype.card (SuperRootedUnaryBinaryTree (n + 2)) = Nat.centralTrinomial n`.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.07884v1`):

- Sections 1--3 (`P`, `Q`, $z^k M^{k+1}$, $\sum_{k \ge 0} z^{2k} M^{2k+1}$, $z \sum_{k \ge 0}
  Q^{2k+1}$, $[z^n] Q^j$, and central trinomial enumeration): bridges equating formal power series
  coefficients with `Fintype.card` on `OrderedTreeOfNodes`, `UnaryBinaryTree`,
  `MotzkinPathToLevel`, `UnaryBinaryTreeTuple`, `GrandMotzkinPath`, and
  `SuperRootedUnaryBinaryTree`.
-/

public section

open Finset

namespace Papers.arxiv_2308_07884

/-- The ordered-tree generating series `orderedTreeSeries R` counts `OrderedTreeOfNodes`:
$[X^{n+1}] P_R(X) = \lvert \mathrm{OrderedTreeOfNodes}(n + 1) \rvert$. -/
theorem coeff_orderedTreeSeries_eq_card (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff (n + 1) (orderedTreeSeries R) =
      (Fintype.card (OrderedTreeOfNodes (n + 1)) : R) := by
  rw [coeff_succ_orderedTreeSeries, card_orderedTreeOfNodes_succ]

/-- The `{0,1,2}`-tree generating series `unaryBinaryTreeSeries R` counts `UnaryBinaryTree`:
$[X^{n+1}] Q_R(X) = \lvert \mathrm{UnaryBinaryTree}(n + 1) \rvert$. -/
theorem coeff_unaryBinaryTreeSeries_eq_card (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries R) =
      (Fintype.card (UnaryBinaryTree (n + 1)) : R) := by
  rw [coeff_succ_unaryBinaryTreeSeries, card_unaryBinaryTree_succ]

private theorem coeff_pow_motzkinSeries_nat (m d : ℕ) :
    PowerSeries.coeff d (PowerSeries.motzkinSeries ℕ ^ m) =
      ∑ s : LengthSplit m 0 d, ∏ i : Fin m, Nat.motzkin (s.val i) := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with hd
    · subst hd
      have huniq : Unique (LengthSplit 0 0 0) :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun s ↦ LengthSplit.ext (funext fun i ↦ i.elim0)⟩
      rw [Fintype.sum_unique]
      simp
    · have hemp : IsEmpty (LengthSplit 0 0 d) :=
        ⟨fun s ↦ hd (by simpa using s.sum_add_eq.symm)⟩
      simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    let hsplit : LengthSplit (m + 1) 0 d ≃
        Σ ab : Finset.antidiagonal d, LengthSplit m 0 ab.1.1 :=
      { toFun := fun s ↦
          ⟨⟨(∑ i : Fin m, s.val i.castSucc, s.val (Fin.last m)), by
            rw [Finset.mem_antidiagonal, ← Fin.sum_univ_castSucc]
            simpa using s.sum_add_eq⟩,
           ⟨fun i ↦ s.val i.castSucc, by simp⟩⟩
        invFun := fun ⟨⟨⟨a, b⟩, hab⟩, s'⟩ ↦
          ⟨Fin.snoc s'.val b, by
            rw [Finset.mem_antidiagonal] at hab
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hs' := s'.sum_add_eq
            dsimp at hs'
            omega⟩
        left_inv := fun s ↦ by
          apply LengthSplit.ext
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, s'⟩ ↦ by
          dsimp only
          have hhelper : ∀ (ab' : Finset.antidiagonal d) (hab_eq : ab' = ⟨(a, b), hab⟩)
              (t : LengthSplit m 0 ab'.1.1), (∀ i, t.val i = s'.val i) →
              (⟨ab', t⟩ : Σ u : Finset.antidiagonal d, LengthSplit m 0 u.1.1) =
                ⟨⟨(a, b), hab⟩, s'⟩ := by
            intro ab' hab_eq t ht
            subst hab_eq
            exact congrArg (Sigma.mk _) (LengthSplit.ext (funext ht))
          refine hhelper _ (Subtype.ext (Prod.ext ?_ (by simp))) _ fun i ↦ by simp
          simp only [Fin.snoc_castSucc]
          simpa using s'.sum_add_eq }
    have hsum_equiv :
        (∑ s : LengthSplit (m + 1) 0 d, ∏ i : Fin (m + 1), Nat.motzkin (s.val i)) =
          ∑ x : Σ ab : Finset.antidiagonal d, LengthSplit m 0 ab.1.1,
            (∏ i : Fin m, Nat.motzkin (x.2.val i)) * Nat.motzkin x.1.1.2 := by
      refine Fintype.sum_equiv hsplit _ _ fun s ↦ ?_
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hsum_equiv, Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.antidiagonal d)]
    refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
    rw [ih a, PowerSeries.coeff_motzkinSeries, Nat.cast_id, Finset.sum_mul]

private theorem coeff_X_pow_mul_motzkinSeries_pow_nat (m r n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ r * PowerSeries.motzkinSeries ℕ ^ m) =
      ∑ s : LengthSplit m r n, ∏ i : Fin m, Nat.motzkin (s.val i) := by
  by_cases hrn : r ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrn
    rw [add_comm r d, PowerSeries.coeff_X_pow_mul, coeff_pow_motzkinSeries_nat]
    let e : LengthSplit m 0 d ≃ LengthSplit m r (d + r) :=
      { toFun := fun s ↦ ⟨s.val, by have := s.sum_add_eq; omega⟩
        invFun := fun s ↦ ⟨s.val, by have := s.sum_add_eq; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ (hrn h).elim)]
    have hemp : IsEmpty (LengthSplit m r n) :=
      ⟨fun s ↦ by have := s.sum_add_eq; omega⟩
    simp

private theorem coeff_X_pow_mul_motzkinSeries_pow_ring (R : Type*) [Semiring R] (m r n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ r * PowerSeries.motzkinSeries R ^ m) =
      ((∑ s : LengthSplit m r n, ∏ i : Fin m, Nat.motzkin (s.val i) : ℕ) : R) := by
  have hmap : ((PowerSeries.X ^ r * PowerSeries.motzkinSeries ℕ ^ m : PowerSeries ℕ).map
      (Nat.castRingHom R)) = PowerSeries.X ^ r * PowerSeries.motzkinSeries R ^ m := by
    simp
  rw [← hmap, PowerSeries.coeff_map, coeff_X_pow_mul_motzkinSeries_pow_nat]
  rfl

/-- **Level-$k$ Motzkin path enumerative bridge.** For any semiring `R`, `levelMotzkinSeries R k`
counts Motzkin paths of length `n` ending at height `k`:
$[X^n]\bigl(X^k M_R(X)^{k+1}\bigr) = \lvert \mathrm{MotzkinPathToLevel}(n, k) \rvert$. -/
theorem coeff_levelMotzkinSeries_eq_card (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff n (levelMotzkinSeries R k) =
      (Fintype.card (MotzkinPathToLevel n k) : R) := by
  rw [levelMotzkinSeries_def, coeff_X_pow_mul_motzkinSeries_pow_ring, card_motzkinPathToLevel]

/-- Closed trinomial enumeration of Motzkin paths of length `n` ending at level `k` (in `ℤ`):
$\lvert \mathrm{MotzkinPathToLevel}(n, k) \rvert = \binom{n, 3}{n - k} - \binom{n, 3}{n - k - 2}$.
-/
theorem card_motzkinPathToLevel_eq_intTrinomialCoeff (n k : ℕ) :
    (Fintype.card (MotzkinPathToLevel n k) : ℤ) =
      intTrinomialCoeff n ((n : ℤ) - k) - intTrinomialCoeff n ((n : ℤ) - k - 2) := by
  have hcard := coeff_levelMotzkinSeries_eq_card ℤ n k
  rw [coeff_levelMotzkinSeries ℤ n k] at hcard
  simpa using hcard.symm

/-- Ordered $j$-tuple of `Unit`-labelled `{0,1,2}`-trees having `n` total vertices, corresponding
combinatorially to $[X^n] Q(X)^j$. -/
abbrev UnaryBinaryTreeTuple (j n : ℕ) : Type :=
  Σ s : LengthSplit j j n, ∀ i : Fin j, UnaryBinaryTree (s.val i + 1)

/-- Cardinality of `UnaryBinaryTreeTuple j n` as a Motzkin convolution over `LengthSplit j j n`. -/
theorem card_unaryBinaryTreeTuple (j n : ℕ) :
    Fintype.card (UnaryBinaryTreeTuple j n) =
      ∑ s : LengthSplit j j n, ∏ i : Fin j, Nat.motzkin (s.val i) := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ card_unaryBinaryTree_succ (s.val i)

/-- **Power-of-$Q$ enumerative bridge.** For any semiring `R`, `[X^n] (Q_R(X) ^ j)` counts
`UnaryBinaryTreeTuple j n`. -/
theorem coeff_unaryBinaryTreeSeries_pow_eq_card (R : Type*) [Semiring R] (j n : ℕ) :
    PowerSeries.coeff n (unaryBinaryTreeSeries R ^ j) =
      (Fintype.card (UnaryBinaryTreeTuple j n) : R) := by
  have hpow :
      unaryBinaryTreeSeries ℕ ^ j = PowerSeries.X ^ j * PowerSeries.motzkinSeries ℕ ^ j := by
    rw [unaryBinaryTreeSeries_def, mul_pow]
  have hmap : ((unaryBinaryTreeSeries ℕ ^ j : PowerSeries ℕ).map (Nat.castRingHom R)) =
      unaryBinaryTreeSeries R ^ j := by
    simp [map_unaryBinaryTreeSeries]
  rw [← hmap, PowerSeries.coeff_map, hpow, coeff_X_pow_mul_motzkinSeries_pow_nat,
    card_unaryBinaryTreeTuple]
  rfl

/-- Closed trinomial enumeration of $j$-tuples of `{0,1,2}`-trees on $n \ge 1$ total vertices:
$\lvert \mathrm{UnaryBinaryTreeTuple}(j, n) \rvert =
\binom{n - 1, 3}{n - j} - \binom{n - 1, 3}{n - j - 2}$. -/
theorem card_unaryBinaryTreeTuple_eq_intTrinomialCoeff {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (Fintype.card (UnaryBinaryTreeTuple j n) : ℤ) =
      intTrinomialCoeff (n - 1) ((n : ℤ) - j) - intTrinomialCoeff (n - 1) ((n : ℤ) - j - 2) := by
  have hcard := coeff_unaryBinaryTreeSeries_pow_eq_card ℤ j n
  rw [coeff_unaryBinaryTreeSeries_pow ℤ hn j] at hcard
  simpa using hcard.symm

/-- **Grand Motzkin enumerative bridge.** Over any commutative ring `R`, the formal Grand Motzkin
generating series `grandMotzkinSeries R` counts Grand Motzkin paths of length `n`:
$[X^n] G_R(X) = \lvert \mathrm{GrandMotzkinPath}(n) \rvert$. -/
theorem coeff_grandMotzkinSeries_eq_card (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (grandMotzkinSeries R) = (Fintype.card (GrandMotzkinPath n) : R) := by
  rw [coeff_grandMotzkinSeries_eq_sum, card_grandMotzkinPath, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact coeff_X_pow_mul_motzkinSeries_pow_ring R (2 * k + 1) (2 * k) n

/-- **Central trinomial enumeration of Grand Motzkin paths:** for every $n \in \mathbb{N}$,
$\lvert \mathrm{GrandMotzkinPath}(n) \rvert = \binom{n, 3}{n}$. -/
theorem card_grandMotzkinPath_eq_centralTrinomial (n : ℕ) :
    Fintype.card (GrandMotzkinPath n) = Nat.centralTrinomial n := by
  have h1 := coeff_grandMotzkinSeries_eq_card ℤ n
  have h2 := coeff_grandMotzkinSeries_eq_centralTrinomial ℤ n
  exact_mod_cast h1.symm.trans h2

/-- **Central trinomial enumeration of super-rooted `{0,1,2}`-trees:** for every $n \in
\mathbb{N}$, super-rooted `{0,1,2}`-trees on $n + 2$ vertices ($n + 1$ edges) are enumerated by
the central trinomial coefficient $\binom{n, 3}{n}$. -/
theorem card_superRootedUnaryBinaryTree_eq_centralTrinomial (n : ℕ) :
    Fintype.card (SuperRootedUnaryBinaryTree (n + 2)) = Nat.centralTrinomial n := by
  rw [← card_grandMotzkinPath_eq_card_superTree, card_grandMotzkinPath_eq_centralTrinomial]

/-- The super-rooted `{0,1,2}`-tree generating series `superTreeSeries R` counts
`SuperRootedUnaryBinaryTree`:
$[X^{n+2}] S_R(X) = \lvert \mathrm{SuperRootedUnaryBinaryTree}(n + 2) \rvert$. -/
theorem coeff_superTreeSeries_eq_card (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff (n + 2) (superTreeSeries R) =
      (Fintype.card (SuperRootedUnaryBinaryTree (n + 2)) : R) := by
  rw [coeff_add_two_superTreeSeries, trinomialCoeff_self_eq_centralTrinomial,
    card_superRootedUnaryBinaryTree_eq_centralTrinomial]

end Papers.arxiv_2308_07884
