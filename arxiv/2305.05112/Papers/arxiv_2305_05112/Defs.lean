module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Kwan, Lele Wang, "Constructions
   for Nonadaptive Tropical Group Testing", arXiv:2305.05112 (v1),
   https://arxiv.org/abs/2305.05112v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Algebra.Tropical.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Tropical Semiring, Schedule Matrices, and Disjunct Block Designs

This module formalizes the foundational definitions and properties from Sections I and II of
"Constructions for Nonadaptive Tropical Group Testing" by Nicholas Kwan and Lele Wang
(arXiv:2305.05112v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_05112.tropicalAdd`, `Papers.arxiv_2305_05112.tropicalMul`:
  Tropical addition $x \oplus y = \min(x, y)$ and tropical multiplication $x \odot y = x + y$
  on $\mathbb{N} \cup \{0, \infty\}$ modeled by `WithTop ℕ`, together with bridges to
  `MinTropical (WithTop ℕ)`.
* `Papers.arxiv_2305_05112.tropicalMulVec`,
  `Papers.arxiv_2305_05112.trop_tropicalMulVec_eq_mulVec`:
  Tropical matrix-vector multiplication $S \odot x$ for a schedule matrix
  $S \in (\mathbb{N} \cup \{0, \infty\})^{t \times n}$ and Ct-value vector
  $x \in (\mathbb{N} \cup \{0, \infty\})^n$, and its equivalence with `Matrix.mulVec` over
  `MinTropical (WithTop ℕ)`.
* `Papers.arxiv_2305_05112.finiteSupport`, `Papers.arxiv_2305_05112.atMostFinite`,
  `Papers.arxiv_2305_05112.IsTropicalCode`, `Papers.arxiv_2305_05112.maxDelay`:
  Finite support of a Ct-value vector, the set $\mathcal{R}_{n, d}$ of Ct-value vectors with at
  most $d$ finite entries, combinatorial $(t, n, d)$-tropical codes, and the maximum finite delay
  of a schedule matrix.
* `Papers.arxiv_2305_05112.incidenceMatrix`, `Papers.arxiv_2305_05112.matrixBlocks`,
  `Papers.arxiv_2305_05112.scheduleBlocks`, `Papers.arxiv_2305_05112.scheduleIncidenceMatrix`,
  `Papers.arxiv_2305_05112.expScheduleMatrix`:
  Binary incidence matrices of block designs, associated block designs of schedule matrices, and
  the exponential schedule matrix $S_{i, j} = 2^{i + j t}$ for $M_{i, j} = 1$.
* `Papers.arxiv_2305_05112.IsFoldDisjunctDesign`, `Papers.arxiv_2305_05112.IsDisjunctDesign`,
  `Papers.arxiv_2305_05112.IsDoublyDisjunctDesign`,
  `Papers.arxiv_2305_05112.IsExactFoldDisjunctDesign`,
  `Papers.arxiv_2305_05112.IsExactDisjunctDesign`,
  `Papers.arxiv_2305_05112.IsExactDoublyDisjunctDesign`:
  General $m$-fold $d$-disjunct, $d$-disjunct, and $d$-doubly disjunct block designs (in both
  at-most-$d$ and exact-$d$ formulations, plus column-indexed and matrix counterparts).
* `Papers.arxiv_2305_05112.fanoBlocks`, `Papers.arxiv_2305_05112.fanoPlane`,
  `Papers.arxiv_2305_05112.isDoublyDisjunctDesign_fanoPlane_one`,
  `Papers.arxiv_2305_05112.isDisjunctDesign_fanoPlane_two`:
  The Fano plane block design on $7$ vertices and its combinatorial and disjunctness properties.
* `Papers.arxiv_2305_05112.constantWeightDesign`, `Papers.arxiv_2305_05112.grahamSloaneSum`,
  `Papers.arxiv_2305_05112.grahamSloaneDesign`,
  `Papers.arxiv_2305_05112.isExactDoublyDisjunctDesign_grahamSloaneDesign`,
  `Papers.arxiv_2305_05112.isDoublyDisjunctDesign_grahamSloaneDesign`,
  `Papers.arxiv_2305_05112.exists_grahamSloaneDesign_card_ge`:
  The Graham–Sloane modular index-sum construction of $1$-doubly disjunct constant-weight block
  designs and its pigeonhole size lower bound $\binom{t}{w} / t$.

## Source correspondence

* Section I (`\label{sec:Introduction}`, lines 191–206): `tropicalAdd`, `tropicalMul`,
  `tropicalMulVec`, `trop_tropicalMulVec_eq_mulVec`, `finiteSupport`, `atMostFinite`,
  `IsTropicalCode`, `finiteDelays`, `maxDelay`.
* Section II (`\label{sec:summary}`, lines 217–241, 268–272): `incidenceMatrix`, `matrixBlocks`,
  `scheduleBlocks`, `scheduleIncidenceMatrix`, `expScheduleMatrix`,
  `maxDelay_expScheduleMatrix_le`.
* Section II, Definition 1 (`\label{def:doublydisjunct}`, lines 243–251) and Remark:
  `IsFoldDisjunctDesign`, `IsDisjunctDesign`, `IsDoublyDisjunctDesign`,
  `IsExactFoldDisjunctDesign`, `IsExactDisjunctDesign`, `IsExactDoublyDisjunctDesign`,
  `IsFoldDisjunctBlocks`, `IsDisjunctBlocks`, `IsDoublyDisjunctBlocks`,
  `IsExactFoldDisjunctBlocks`, `IsExactDisjunctBlocks`, `IsExactDoublyDisjunctBlocks`,
  `IsDisjunctMatrix`, `IsDoublyDisjunctMatrix`, `IsExactDisjunctMatrix`,
  `IsExactDoublyDisjunctMatrix`, `IsDoublyDisjunctDesign.isDisjunctDesign`.
* Section II, Fano plane example (lines 221, 230–238, 253, 298): `fanoBlocks`, `fanoPlane`,
  `card_fanoPlane`, `card_block_of_mem_fanoPlane`, `card_filter_mem_fanoPlane`,
  `card_inter_of_mem_fanoPlane`, `isDoublyDisjunctDesign_fanoPlane_one`,
  `isDisjunctDesign_fanoPlane_two`.
* Section II, Graham–Sloane construction (lines 253–260): `constantWeightDesign`,
  `grahamSloaneSum`, `grahamSloaneDesign`, `isExactDoublyDisjunctDesign_grahamSloaneDesign`,
  `isDoublyDisjunctDesign_grahamSloaneDesign`, `exists_grahamSloaneDesign_card_ge`,
  `exists_grahamSloaneDesign_card_ge_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_05112

open Finset Matrix

/-! ### Section I: Tropical Semiring Operations and Schedule Matrices -/

/-- Tropical addition $x \oplus y := \min(x, y)$ on $\mathbb{N} \cup \{0, \infty\}$, modeled by
`WithTop ℕ`. -/
def tropicalAdd (x y : WithTop ℕ) : WithTop ℕ :=
  min x y

/-- Unfolding lemma for `tropicalAdd`. -/
theorem tropicalAdd_def (x y : WithTop ℕ) : tropicalAdd x y = min x y :=
  rfl

/-- Tropical addition is commutative. -/
theorem tropicalAdd_comm (x y : WithTop ℕ) : tropicalAdd x y = tropicalAdd y x :=
  min_comm x y

/-- Tropical addition is associative. -/
theorem tropicalAdd_assoc (x y z : WithTop ℕ) :
    tropicalAdd (tropicalAdd x y) z = tropicalAdd x (tropicalAdd y z) :=
  min_assoc x y z

/-- Tropical addition is idempotent. -/
@[simp, grind =]
theorem tropicalAdd_self (x : WithTop ℕ) : tropicalAdd x x = x :=
  min_self x

/-- $\infty$ (`⊤`) is the left additive identity for `tropicalAdd`. -/
@[simp, grind =]
theorem tropicalAdd_top_left (x : WithTop ℕ) : tropicalAdd ⊤ x = x :=
  min_top_left x

/-- $\infty$ (`⊤`) is the right additive identity for `tropicalAdd`. -/
@[simp, grind =]
theorem tropicalAdd_top_right (x : WithTop ℕ) : tropicalAdd x ⊤ = x :=
  min_top_right x

/-- Tropical multiplication $x \odot y := x + y$ on $\mathbb{N} \cup \{0, \infty\}$, modeled by
`WithTop ℕ`. -/
def tropicalMul (x y : WithTop ℕ) : WithTop ℕ :=
  x + y

/-- Unfolding lemma for `tropicalMul`. -/
theorem tropicalMul_def (x y : WithTop ℕ) : tropicalMul x y = x + y :=
  rfl

/-- Tropical multiplication is commutative. -/
theorem tropicalMul_comm (x y : WithTop ℕ) : tropicalMul x y = tropicalMul y x :=
  add_comm x y

/-- Tropical multiplication is associative. -/
theorem tropicalMul_assoc (x y z : WithTop ℕ) :
    tropicalMul (tropicalMul x y) z = tropicalMul x (tropicalMul y z) :=
  add_assoc x y z

/-- $0$ is the left multiplicative identity for `tropicalMul`. -/
@[simp, grind =]
theorem tropicalMul_zero_left (x : WithTop ℕ) : tropicalMul 0 x = x :=
  zero_add x

/-- $0$ is the right multiplicative identity for `tropicalMul`. -/
@[simp, grind =]
theorem tropicalMul_zero_right (x : WithTop ℕ) : tropicalMul x 0 = x :=
  add_zero x

/-- $\infty$ (`⊤`) is a left absorbing element for `tropicalMul`. -/
@[simp, grind =]
theorem tropicalMul_top_left (x : WithTop ℕ) : tropicalMul ⊤ x = ⊤ :=
  WithTop.top_add x

/-- $\infty$ (`⊤`) is a right absorbing element for `tropicalMul`. -/
@[simp, grind =]
theorem tropicalMul_top_right (x : WithTop ℕ) : tropicalMul x ⊤ = ⊤ :=
  WithTop.add_top x

/-- `tropicalMul` distributes from the left over `tropicalAdd`. -/
theorem tropicalMul_tropicalAdd_left (x y z : WithTop ℕ) :
    tropicalMul x (tropicalAdd y z) = tropicalAdd (tropicalMul x y) (tropicalMul x z) :=
  (min_add_add_left x y z).symm

/-- `tropicalMul` distributes from the right over `tropicalAdd`. -/
theorem tropicalMul_tropicalAdd_right (x y z : WithTop ℕ) :
    tropicalMul (tropicalAdd x y) z = tropicalAdd (tropicalMul x z) (tropicalMul y z) :=
  (min_add_add_right x y z).symm

/-- `MinTropical.trop` intertwines `tropicalAdd` with addition in `MinTropical (WithTop ℕ)`. -/
@[simp, grind =]
theorem trop_tropicalAdd (x y : WithTop ℕ) :
    MinTropical.trop (tropicalAdd x y) = MinTropical.trop x + MinTropical.trop y :=
  rfl

/-- `MinTropical.trop` intertwines `tropicalMul` with multiplication in
`MinTropical (WithTop ℕ)`. -/
@[simp, grind =]
theorem trop_tropicalMul (x y : WithTop ℕ) :
    MinTropical.trop (tropicalMul x y) = MinTropical.trop x * MinTropical.trop y :=
  rfl

/-- Tropical matrix-vector multiplication $S \odot x$ for a schedule matrix
$S \in (\mathbb{N} \cup \{0, \infty\})^{t \times n}$ and a Ct-value vector
$x \in (\mathbb{N} \cup \{0, \infty\})^n$, defined componentwise by
$(S \odot x)_i = \min_{1 \le j \le n} (S_{i, j} + x_j)$. -/
def tropicalMulVec {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ))
    (x : Fin n → WithTop ℕ) (i : Fin t) : WithTop ℕ :=
  Finset.univ.inf fun j : Fin n ↦ S i j + x j

/-- Unfolding lemma for `tropicalMulVec`. -/
theorem tropicalMulVec_def {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ))
    (x : Fin n → WithTop ℕ) :
    tropicalMulVec S x = fun i : Fin t ↦ Finset.univ.inf fun j : Fin n ↦ S i j + x j :=
  rfl

/-- Componentwise evaluation of `tropicalMulVec`. -/
@[simp, grind =]
theorem tropicalMulVec_apply {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ))
    (x : Fin n → WithTop ℕ) (i : Fin t) :
    tropicalMulVec S x i = Finset.univ.inf fun j : Fin n ↦ S i j + x j :=
  rfl

/-- The $i$-th test outcome $(S \odot x)_i$ is at most $S_{i, j} + x_j$ for every individual $j$. -/
theorem tropicalMulVec_le {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ))
    (x : Fin n → WithTop ℕ) (i : Fin t) (j : Fin n) :
    tropicalMulVec S x i ≤ S i j + x j :=
  Finset.inf_le (Finset.mem_univ j)

/-- A lower bound $c \le (S \odot x)_i$ holds if and only if $c \le S_{i, j} + x_j$ for all
$j \in \{0, \dots, n - 1\}$. -/
theorem le_tropicalMulVec_iff {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ))
    (x : Fin n → WithTop ℕ) (i : Fin t) (c : WithTop ℕ) :
    c ≤ tropicalMulVec S x i ↔ ∀ j : Fin n, c ≤ S i j + x j :=
  Finset.le_inf_iff.trans ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- Whenever $(S \odot x)_i \ne \infty$, some individual $j$ attains the minimum
$S_{i, j} + x_j = (S \odot x)_i$. -/
theorem exists_eq_tropicalMulVec_of_ne_top {t n : ℕ}
    {S : Matrix (Fin t) (Fin n) (WithTop ℕ)} {x : Fin n → WithTop ℕ} {i : Fin t}
    (h : tropicalMulVec S x i ≠ ⊤) :
    ∃ j : Fin n, S i j + x j = tropicalMulVec S x i := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h
    simp [tropicalMulVec, hemp]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf Finset.univ huniv (fun j : Fin n ↦ S i j + x j)
  exact ⟨j, hj.symm⟩

/-- Under `MinTropical.trop`, `tropicalMulVec` agrees with standard `Matrix.mulVec` over the
commutative semiring `MinTropical (WithTop ℕ)`. -/
theorem trop_tropicalMulVec_eq_mulVec {t n : ℕ}
    (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) (x : Fin n → WithTop ℕ) (i : Fin t) :
    MinTropical.trop (tropicalMulVec S x i) =
      ((S.map MinTropical.trop) *ᵥ (MinTropical.trop ∘ x)) i := by
  simp [tropicalMulVec, MinTropical.Finset.trop_inf, Matrix.mulVec, dotProduct]

/-- The finite support $\{j \in [n] \mid x_j \ne \infty\}$ of a Ct-value vector
$x \in (\mathbb{N} \cup \{0, \infty\})^n$, i.e., the set of infected individuals. -/
def finiteSupport {n : ℕ} (x : Fin n → WithTop ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ x j ≠ ⊤

/-- Unfolding lemma for `finiteSupport`. -/
theorem finiteSupport_def {n : ℕ} (x : Fin n → WithTop ℕ) :
    finiteSupport x = Finset.univ.filter fun j ↦ x j ≠ ⊤ :=
  rfl

/-- An index $j$ belongs to `finiteSupport x` if and only if $x_j \ne \infty$. -/
@[simp, grind =]
theorem mem_finiteSupport_iff {n : ℕ} {x : Fin n → WithTop ℕ} {j : Fin n} :
    j ∈ finiteSupport x ↔ x j ≠ ⊤ := by
  simp [finiteSupport]

/-- The set $\mathcal{R}_{n, d}$ of Ct-value vectors in $(\mathbb{N} \cup \{0, \infty\})^n$ with at
most $d$ finite entries (at most $d$ infected individuals). -/
def atMostFinite (n d : ℕ) : Set (Fin n → WithTop ℕ) :=
  {x | (finiteSupport x).card ≤ d}

/-- Unfolding lemma for `atMostFinite`. -/
theorem atMostFinite_def (n d : ℕ) :
    atMostFinite n d = {x | (finiteSupport x).card ≤ d} :=
  rfl

/-- Membership in `atMostFinite n d` is equivalent to `(finiteSupport x).card ≤ d`. -/
@[simp, grind =]
theorem mem_atMostFinite_iff {n d : ℕ} {x : Fin n → WithTop ℕ} :
    x ∈ atMostFinite n d ↔ (finiteSupport x).card ≤ d :=
  Iff.rfl

/-- The family of sets `atMostFinite n d` is monotone in the defect upper bound $d$. -/
theorem atMostFinite_mono {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    atMostFinite n d₁ ⊆ atMostFinite n d₂ :=
  fun _ hx ↦ le_trans hx hd

/-- A schedule matrix $S \in (\mathbb{N} \cup \{0, \infty\})^{t \times n}$ forms a combinatorial
$(t, n, d)$-tropical code if tropical matrix-vector multiplication $x \mapsto S \odot x$ is
injective on $\mathcal{R}_{n, d}$ (`atMostFinite n d`). -/
def IsTropicalCode {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) : Prop :=
  Set.InjOn (tropicalMulVec S) (atMostFinite n d)

/-- Unfolding lemma for `IsTropicalCode`. -/
theorem isTropicalCode_def {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) (d : ℕ) :
    IsTropicalCode S d ↔ Set.InjOn (tropicalMulVec S) (atMostFinite n d) :=
  Iff.rfl

/-- A schedule matrix $S$ is a $(t, n, d)$-tropical code if and only if any two distinct vectors
$x, y \in \mathcal{R}_{n, d}$ produce distinct test outcomes $S \odot x \ne S \odot y$. -/
theorem isTropicalCode_iff {t n : ℕ} {S : Matrix (Fin t) (Fin n) (WithTop ℕ)} {d : ℕ} :
    IsTropicalCode S d ↔
      ∀ ⦃x y : Fin n → WithTop ℕ⦄,
        x ∈ atMostFinite n d → y ∈ atMostFinite n d → x ≠ y →
          tropicalMulVec S x ≠ tropicalMulVec S y := by
  constructor
  · intro h x y hx hy hne heq
    exact hne (h hx hy heq)
  · intro h x hx y hy heq
    by_contra hne
    exact h hx hy hne heq

/-- Any $(t, n, d_2)$-tropical code is also a $(t, n, d_1)$-tropical code for $d_1 \le d_2$. -/
theorem IsTropicalCode.anti_degree {t n d₁ d₂ : ℕ} {S : Matrix (Fin t) (Fin n) (WithTop ℕ)}
    (h : IsTropicalCode S d₂) (hd : d₁ ≤ d₂) :
    IsTropicalCode S d₁ :=
  h.mono (atMostFinite_mono hd)

/-- The finite set of all finite delay values occurring as entries of a schedule matrix
$S \in (\mathbb{N} \cup \{0, \infty\})^{t \times n}$. -/
def finiteDelays {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) : Finset ℕ :=
  (Finset.univ : Finset (Fin t × Fin n)).biUnion fun p ↦
    if h : S p.1 p.2 = ⊤ then ∅ else {(S p.1 p.2).untop h}

/-- Unfolding lemma for `finiteDelays`. -/
theorem finiteDelays_def {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) :
    finiteDelays S =
      (Finset.univ : Finset (Fin t × Fin n)).biUnion fun p ↦
        if h : S p.1 p.2 = ⊤ then ∅ else {(S p.1 p.2).untop h} :=
  rfl

/-- A natural number $m$ belongs to `finiteDelays S` if and only if $S_{i, j} = m$ for some entry
$(i, j)$. -/
@[simp, grind =]
theorem mem_finiteDelays_iff {t n : ℕ} {S : Matrix (Fin t) (Fin n) (WithTop ℕ)} {m : ℕ} :
    m ∈ finiteDelays S ↔ ∃ i : Fin t, ∃ j : Fin n, S i j = (m : WithTop ℕ) := by
  simp only [finiteDelays, Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists]
  refine exists₂_congr fun i j ↦ ?_
  split_ifs with h
  · simp [h]
  · rw [Finset.mem_singleton, ← WithTop.coe_inj, WithTop.coe_untop (S i j) h, eq_comm]
    rfl

/-- The maximum finite delay $l$ of a schedule matrix
$S \in (\mathbb{N} \cup \{0, \infty\})^{t \times n}$ (or $0$ if all entries of $S$ are $\infty$). -/
def maxDelay {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) : ℕ :=
  (finiteDelays S).sup id

/-- Unfolding lemma for `maxDelay`. -/
theorem maxDelay_def {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) :
    maxDelay S = (finiteDelays S).sup id :=
  rfl

/-- Every finite entry $S_{i, j} = m$ of a schedule matrix $S$ is bounded above by `maxDelay S`. -/
theorem le_maxDelay_of_eq_coe {t n : ℕ} {S : Matrix (Fin t) (Fin n) (WithTop ℕ)}
    {i : Fin t} {j : Fin n} {m : ℕ} (h : S i j = (m : WithTop ℕ)) :
    m ≤ maxDelay S := by
  apply Finset.le_sup (f := id)
  exact mem_finiteDelays_iff.mpr ⟨i, j, h⟩

/-- `maxDelay S ≤ l` holds if and only if every finite entry of $S$ is at most $l$. -/
theorem maxDelay_le_iff {t n : ℕ} {S : Matrix (Fin t) (Fin n) (WithTop ℕ)} {l : ℕ} :
    maxDelay S ≤ l ↔ ∀ i : Fin t, ∀ j : Fin n, ∀ m : ℕ, S i j = (m : WithTop ℕ) → m ≤ l := by
  simp only [maxDelay, Finset.sup_le_iff, mem_finiteDelays_iff, id_eq, forall_exists_index]
  constructor
  · intro h i j m hm
    exact h m i j hm
  · intro h m i j hm
    exact h i j m hm

/-! ### Section II: Block Designs, Incidence Matrices, and Associated Schedule Matrices -/

/-- The $t \times n$ binary incidence matrix $M$ associated with an $n$-tuple of blocks
$B : \mathrm{Fin}\ n \to \mathrm{Finset}\ (\mathrm{Fin}\ t)$, defined by $M_{i, j} = 1$ if
$i \in B_j$ and $M_{i, j} = 0$ otherwise. -/
def incidenceMatrix {t n : ℕ} (B : Fin n → Finset (Fin t)) : Matrix (Fin t) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦ if i ∈ B j then 1 else 0

/-- Unfolding lemma for `incidenceMatrix`. -/
theorem incidenceMatrix_def {t n : ℕ} (B : Fin n → Finset (Fin t)) :
    incidenceMatrix B = Matrix.of fun i j ↦ if i ∈ B j then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `incidenceMatrix`. -/
@[simp, grind =]
theorem incidenceMatrix_apply {t n : ℕ} (B : Fin n → Finset (Fin t)) (i : Fin t) (j : Fin n) :
    incidenceMatrix B i j = if i ∈ B j then 1 else 0 :=
  rfl

/-- An entry of `incidenceMatrix B` equals $1$ if and only if $i \in B_j$. -/
@[grind =]
theorem incidenceMatrix_eq_one_iff {t n : ℕ} {B : Fin n → Finset (Fin t)}
    {i : Fin t} {j : Fin n} :
    incidenceMatrix B i j = 1 ↔ i ∈ B j := by
  simp [incidenceMatrix]

/-- An entry of `incidenceMatrix B` equals $0$ if and only if $i \notin B_j$. -/
@[grind =]
theorem incidenceMatrix_eq_zero_iff {t n : ℕ} {B : Fin n → Finset (Fin t)}
    {i : Fin t} {j : Fin n} :
    incidenceMatrix B i j = 0 ↔ i ∉ B j := by
  simp [incidenceMatrix]

/-- The column-indexed family of blocks associated with a $t \times n$ binary matrix
$M \in \{0, 1\}^{t \times n}$, where the $j$-th block is $\{i \in [t] \mid M_{i, j} = 1\}$. -/
def matrixBlocks {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) (j : Fin n) : Finset (Fin t) :=
  Finset.univ.filter fun i ↦ M i j = 1

/-- Unfolding lemma for `matrixBlocks`. -/
theorem matrixBlocks_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) (j : Fin n) :
    matrixBlocks M j = Finset.univ.filter fun i ↦ M i j = 1 :=
  rfl

/-- A vertex $i$ lies in the $j$-th block `matrixBlocks M j` if and only if $M_{i, j} = 1$. -/
@[simp, grind =]
theorem mem_matrixBlocks_iff {t n : ℕ} {M : Matrix (Fin t) (Fin n) (Fin 2)}
    {j : Fin n} {i : Fin t} :
    i ∈ matrixBlocks M j ↔ M i j = 1 := by
  simp [matrixBlocks]

/-- Taking the column blocks of `incidenceMatrix B` recovers `B`. -/
@[simp, grind =]
theorem matrixBlocks_incidenceMatrix {t n : ℕ} (B : Fin n → Finset (Fin t)) :
    matrixBlocks (incidenceMatrix B) = B := by
  ext j i
  simp

/-- Forming the incidence matrix of `matrixBlocks M` recovers the binary matrix `M`. -/
@[simp, grind =]
theorem incidenceMatrix_matrixBlocks {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    incidenceMatrix (matrixBlocks M) = M := by
  funext i j
  simp only [incidenceMatrix_apply, mem_matrixBlocks_iff]
  split_ifs with h
  · exact h.symm
  · apply Fin.ext
    have hlt : (M i j).1 < 2 := (M i j).2
    have hne : (M i j).1 ≠ 1 := fun h1 ↦ h (Fin.ext h1)
    change 0 = (M i j).1
    omega

/-- The column-indexed block design associated with a schedule matrix
$S \in (\mathbb{N} \cup \{0, \infty\})^{t \times n}$, where the $j$-th block records the tests
involving individual $j$ (the finite entries $S_{i, j} \ne \infty$). -/
def scheduleBlocks {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) (j : Fin n) :
    Finset (Fin t) :=
  Finset.univ.filter fun i ↦ S i j ≠ ⊤

/-- Unfolding lemma for `scheduleBlocks`. -/
theorem scheduleBlocks_def {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) (j : Fin n) :
    scheduleBlocks S j = Finset.univ.filter fun i ↦ S i j ≠ ⊤ :=
  rfl

/-- A test $i$ belongs to `scheduleBlocks S j` if and only if $S_{i, j} \ne \infty$. -/
@[simp, grind =]
theorem mem_scheduleBlocks_iff {t n : ℕ} {S : Matrix (Fin t) (Fin n) (WithTop ℕ)}
    {j : Fin n} {i : Fin t} :
    i ∈ scheduleBlocks S j ↔ S i j ≠ ⊤ := by
  simp [scheduleBlocks]

/-- The binary incidence matrix associated with a schedule matrix
$S \in (\mathbb{N} \cup \{0, \infty\})^{t \times n}$, whose $1$-entries mark the finite entries of
$S$. -/
def scheduleIncidenceMatrix {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) :
    Matrix (Fin t) (Fin n) (Fin 2) :=
  incidenceMatrix (scheduleBlocks S)

/-- Unfolding lemma for `scheduleIncidenceMatrix`. -/
theorem scheduleIncidenceMatrix_def {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) :
    scheduleIncidenceMatrix S = incidenceMatrix (scheduleBlocks S) :=
  rfl

/-- Entrywise evaluation of `scheduleIncidenceMatrix`. -/
@[simp, grind =]
theorem scheduleIncidenceMatrix_apply {t n : ℕ} (S : Matrix (Fin t) (Fin n) (WithTop ℕ))
    (i : Fin t) (j : Fin n) :
    scheduleIncidenceMatrix S i j = if S i j ≠ ⊤ then 1 else 0 := by
  simp [scheduleIncidenceMatrix]

/-- The column blocks of `scheduleIncidenceMatrix S` coincide with `scheduleBlocks S`. -/
@[simp, grind =]
theorem matrixBlocks_scheduleIncidenceMatrix {t n : ℕ}
    (S : Matrix (Fin t) (Fin n) (WithTop ℕ)) :
    matrixBlocks (scheduleIncidenceMatrix S) = scheduleBlocks S :=
  matrixBlocks_incidenceMatrix (scheduleBlocks S)

/-- The exponential schedule matrix constructed from a binary incidence matrix
$M \in \{0, 1\}^{t \times n}$ by setting $S_{i, j} = 2^{i + j t}$ when $M_{i, j} = 1$ and
$S_{i, j} = \infty$ when $M_{i, j} = 0$. -/
def expScheduleMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    Matrix (Fin t) (Fin n) (WithTop ℕ) :=
  Matrix.of fun i j ↦ if M i j = 1 then ((2 ^ (i.1 + j.1 * t) : ℕ) : WithTop ℕ) else ⊤

/-- Unfolding lemma for `expScheduleMatrix`. -/
theorem expScheduleMatrix_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    expScheduleMatrix M =
      Matrix.of fun i j ↦ if M i j = 1 then ((2 ^ (i.1 + j.1 * t) : ℕ) : WithTop ℕ) else ⊤ :=
  rfl

/-- Entrywise evaluation of `expScheduleMatrix`. -/
@[simp, grind =]
theorem expScheduleMatrix_apply {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2))
    (i : Fin t) (j : Fin n) :
    expScheduleMatrix M i j =
      if M i j = 1 then ((2 ^ (i.1 + j.1 * t) : ℕ) : WithTop ℕ) else ⊤ :=
  rfl

/-- The $(i, j)$-entry of `expScheduleMatrix M` is finite if and only if $M_{i, j} = 1$. -/
@[grind =]
theorem expScheduleMatrix_ne_top_iff {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2))
    (i : Fin t) (j : Fin n) :
    expScheduleMatrix M i j ≠ ⊤ ↔ M i j = 1 := by
  by_cases h : M i j = 1 <;> simp [expScheduleMatrix, h]

/-- The associated block design of `expScheduleMatrix M` coincides with `matrixBlocks M`. -/
@[simp, grind =]
theorem scheduleBlocks_expScheduleMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    scheduleBlocks (expScheduleMatrix M) = matrixBlocks M := by
  ext j i
  simp

/-- The binary incidence matrix of `expScheduleMatrix M` is `M` itself. -/
@[simp, grind =]
theorem scheduleIncidenceMatrix_expScheduleMatrix {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    scheduleIncidenceMatrix (expScheduleMatrix M) = M := by
  rw [scheduleIncidenceMatrix, scheduleBlocks_expScheduleMatrix, incidenceMatrix_matrixBlocks]

/-- The maximum delay of `expScheduleMatrix M` is at most $2^{n(t + 1)}$. -/
theorem maxDelay_expScheduleMatrix_le {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    maxDelay (expScheduleMatrix M) ≤ 2 ^ (n * (t + 1)) := by
  rw [maxDelay_le_iff]
  intro i j m hm
  simp only [expScheduleMatrix_apply] at hm
  split_ifs at hm with hM
  · norm_cast at hm
    subst hm
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hi : i.1 ≤ t := le_of_lt i.2
    have hj : (j.1 + 1) * t ≤ n * t := Nat.mul_le_mul_right t j.2
    calc
      i.1 + j.1 * t ≤ t + j.1 * t := Nat.add_le_add_right hi (j.1 * t)
      _ = (j.1 + 1) * t := by ring
      _ ≤ n * t := hj
      _ ≤ n * (t + 1) := Nat.mul_le_mul_left n (Nat.le_succ t)
  · simp at hm

/-! ### Section II, Definition 1: Disjunct, Doubly Disjunct, and $m$-Fold Disjunct Block Designs -/

/-- A block design $\mathcal{F} \subseteq 2^{[t]}$ on $t$ vertices is $m$-fold $d$-disjunct (in the
at-most-$d$ sense) if for every block $Z \in \mathcal{F}$ and every collection
$\mathcal{I} \subseteq \mathcal{F}$ of at most $d$ blocks with $Z \notin \mathcal{I}$,
$|Z \setminus \bigcup_{B \in \mathcal{I}} B| \ge m$. -/
def IsFoldDisjunctDesign {t : ℕ} (F : Finset (Finset (Fin t))) (d m : ℕ) : Prop :=
  ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card ≤ d →
    m ≤ (Z \ I.biUnion id).card

/-- Unfolding lemma for `IsFoldDisjunctDesign`. -/
theorem isFoldDisjunctDesign_def {t : ℕ} (F : Finset (Finset (Fin t))) (d m : ℕ) :
    IsFoldDisjunctDesign F d m ↔
      ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card ≤ d →
        m ≤ (Z \ I.biUnion id).card :=
  Iff.rfl

/-- A block design $\mathcal{F} \subseteq 2^{[t]}$ is $d$-disjunct if for every block
$Z \in \mathcal{F}$ and at most $d$ other blocks $B_1, \dots, B_k \in \mathcal{F}$,
$|Z \setminus \bigcup_{i=1}^k B_i| \ge 1$. -/
def IsDisjunctDesign {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) : Prop :=
  IsFoldDisjunctDesign F d 1

/-- Unfolding lemma for `IsDisjunctDesign`. -/
theorem isDisjunctDesign_def {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) :
    IsDisjunctDesign F d ↔
      ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card ≤ d →
        1 ≤ (Z \ I.biUnion id).card :=
  Iff.rfl

/-- A block design $\mathcal{F} \subseteq 2^{[t]}$ is $d$-doubly disjunct if for every block
$Z \in \mathcal{F}$ and at most $d$ other blocks $B_1, \dots, B_k \in \mathcal{F}$,
$|Z \setminus \bigcup_{i=1}^k B_i| \ge 2$. -/
def IsDoublyDisjunctDesign {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) : Prop :=
  IsFoldDisjunctDesign F d 2

/-- Unfolding lemma for `IsDoublyDisjunctDesign`. -/
theorem isDoublyDisjunctDesign_def {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) :
    IsDoublyDisjunctDesign F d ↔
      ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card ≤ d →
        2 ≤ (Z \ I.biUnion id).card :=
  Iff.rfl

/-- A block design $\mathcal{F} \subseteq 2^{[t]}$ on $t$ vertices is $m$-fold $d$-disjunct in the
exact-$d$ distinct-blocks formulation if for every block $Z \in \mathcal{F}$ and every subset
$\mathcal{I} \subseteq \mathcal{F}$ of cardinality $|\mathcal{I}| = d$ with $Z \notin \mathcal{I}$,
$|Z \setminus \bigcup_{B \in \mathcal{I}} B| \ge m$. -/
def IsExactFoldDisjunctDesign {t : ℕ} (F : Finset (Finset (Fin t))) (d m : ℕ) : Prop :=
  ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card = d →
    m ≤ (Z \ I.biUnion id).card

/-- Unfolding lemma for `IsExactFoldDisjunctDesign`. -/
theorem isExactFoldDisjunctDesign_def {t : ℕ} (F : Finset (Finset (Fin t))) (d m : ℕ) :
    IsExactFoldDisjunctDesign F d m ↔
      ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card = d →
        m ≤ (Z \ I.biUnion id).card :=
  Iff.rfl

/-- Exact-$d$ distinct-blocks formulation of a $d$-disjunct block design: for any distinct blocks
$Z, B_1, \dots, B_d \in \mathcal{F}$, $|Z \setminus \bigcup_{i=1}^d B_i| \ge 1$. -/
def IsExactDisjunctDesign {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) : Prop :=
  IsExactFoldDisjunctDesign F d 1

/-- Unfolding lemma for `IsExactDisjunctDesign`. -/
theorem isExactDisjunctDesign_def {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) :
    IsExactDisjunctDesign F d ↔
      ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card = d →
        1 ≤ (Z \ I.biUnion id).card :=
  Iff.rfl

/-- Exact-$d$ distinct-blocks formulation of a $d$-doubly disjunct block design: for any distinct
blocks $Z, B_1, \dots, B_d \in \mathcal{F}$, $|Z \setminus \bigcup_{i=1}^d B_i| \ge 2$. -/
def IsExactDoublyDisjunctDesign {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) : Prop :=
  IsExactFoldDisjunctDesign F d 2

/-- Unfolding lemma for `IsExactDoublyDisjunctDesign`. -/
theorem isExactDoublyDisjunctDesign_def {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) :
    IsExactDoublyDisjunctDesign F d ↔
      ∀ Z ∈ F, ∀ I : Finset (Finset (Fin t)), I ⊆ F → Z ∉ I → I.card = d →
        2 ≤ (Z \ I.biUnion id).card :=
  Iff.rfl

/-- Monotonicity of `IsFoldDisjunctDesign` in the multiplicity parameter $m$ and anti-monotonicity
in the degree $d$. -/
theorem IsFoldDisjunctDesign.mono {t d₁ d₂ m₁ m₂ : ℕ} {F : Finset (Finset (Fin t))}
    (h : IsFoldDisjunctDesign F d₂ m₂) (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂) :
    IsFoldDisjunctDesign F d₁ m₁ :=
  fun Z hZ I hIF hZI hI ↦ le_trans hm (h Z hZ I hIF hZI (le_trans hI hd))

/-- Monotonicity of `IsExactFoldDisjunctDesign` in the multiplicity parameter $m$. -/
theorem IsExactFoldDisjunctDesign.mono_multiplicity {t d m₁ m₂ : ℕ}
    {F : Finset (Finset (Fin t))} (h : IsExactFoldDisjunctDesign F d m₂) (hm : m₁ ≤ m₂) :
    IsExactFoldDisjunctDesign F d m₁ :=
  fun Z hZ I hIF hZI hI ↦ le_trans hm (h Z hZ I hIF hZI hI)

/-- Every $d$-doubly disjunct block design is $d$-disjunct. -/
theorem IsDoublyDisjunctDesign.isDisjunctDesign {t d : ℕ} {F : Finset (Finset (Fin t))}
    (h : IsDoublyDisjunctDesign F d) :
    IsDisjunctDesign F d :=
  IsFoldDisjunctDesign.mono h le_rfl (by decide : 1 ≤ 2)

/-- Every $d$-doubly disjunct block design (in the exact-$d$ sense) is $d$-disjunct (in the
exact-$d$ sense). -/
theorem IsExactDoublyDisjunctDesign.isExactDisjunctDesign {t d : ℕ}
    {F : Finset (Finset (Fin t))} (h : IsExactDoublyDisjunctDesign F d) :
    IsExactDisjunctDesign F d :=
  IsExactFoldDisjunctDesign.mono_multiplicity h (by decide : 1 ≤ 2)

/-- At-most-$d$ fold-disjunctness always implies exact-$d$ fold-disjunctness. -/
theorem IsFoldDisjunctDesign.isExactFoldDisjunctDesign {t d m : ℕ}
    {F : Finset (Finset (Fin t))} (h : IsFoldDisjunctDesign F d m) :
    IsExactFoldDisjunctDesign F d m :=
  fun Z hZ I hIF hZI hI ↦ h Z hZ I hIF hZI (le_of_eq hI)

/-- When $\mathcal{F}$ has at least $d + 1$ blocks ($d < |\mathcal{F}|$), the exact-$d$ and
at-most-$d$ formulations of $m$-fold $d$-disjunctness are equivalent. -/
theorem isExactFoldDisjunctDesign_iff_isFoldDisjunctDesign {t d m : ℕ}
    {F : Finset (Finset (Fin t))} (hd : d < F.card) :
    IsExactFoldDisjunctDesign F d m ↔ IsFoldDisjunctDesign F d m := by
  refine ⟨fun h Z hZ I hIF hZI hI ↦ ?_, IsFoldDisjunctDesign.isExactFoldDisjunctDesign⟩
  have hsub : I ⊆ F.erase Z := Finset.subset_erase.mpr ⟨hIF, hZI⟩
  have hcard : d ≤ (F.erase Z).card := by
    rw [Finset.card_erase_of_mem hZ]
    omega
  obtain ⟨J, hIJ, hJF, hJcard⟩ := Finset.exists_subsuperset_card_eq hsub hI hcard
  obtain ⟨hJsub, hZJ⟩ := Finset.subset_erase.mp hJF
  have hJ : m ≤ (Z \ J.biUnion id).card := h Z hZ J hJsub hZJ hJcard
  refine le_trans hJ (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  refine ⟨hx.1, fun hxI ↦ hx.2 ?_⟩
  exact Finset.biUnion_subset_biUnion_of_subset_left id hIJ hxI

/-- When $d < |\mathcal{F}|$, exact-$d$ and at-most-$d$ disjunctness are equivalent. -/
theorem isExactDisjunctDesign_iff_isDisjunctDesign {t d : ℕ}
    {F : Finset (Finset (Fin t))} (hd : d < F.card) :
    IsExactDisjunctDesign F d ↔ IsDisjunctDesign F d :=
  isExactFoldDisjunctDesign_iff_isFoldDisjunctDesign hd

/-- When $d < |\mathcal{F}|$, exact-$d$ and at-most-$d$ double disjunctness are equivalent. -/
theorem isExactDoublyDisjunctDesign_iff_isDoublyDisjunctDesign {t d : ℕ}
    {F : Finset (Finset (Fin t))} (hd : d < F.card) :
    IsExactDoublyDisjunctDesign F d ↔ IsDoublyDisjunctDesign F d :=
  isExactFoldDisjunctDesign_iff_isFoldDisjunctDesign hd

/-- A column-indexed family of blocks $B : \mathrm{Fin}\ n \to \mathrm{Finset}\ (\mathrm{Fin}\ t)$
is $m$-fold $d$-disjunct if for every column index $j \in [n]$ and every index subset
$I \subseteq [n]$ with $j \notin I$ and $|I| \le d$,
$|B_j \setminus \bigcup_{k \in I} B_k| \ge m$. -/
def IsFoldDisjunctBlocks {t n : ℕ} (B : Fin n → Finset (Fin t)) (d m : ℕ) : Prop :=
  ∀ j : Fin n, ∀ I : Finset (Fin n), j ∉ I → I.card ≤ d →
    m ≤ (B j \ I.biUnion B).card

/-- Unfolding lemma for `IsFoldDisjunctBlocks`. -/
theorem isFoldDisjunctBlocks_def {t n : ℕ} (B : Fin n → Finset (Fin t)) (d m : ℕ) :
    IsFoldDisjunctBlocks B d m ↔
      ∀ j : Fin n, ∀ I : Finset (Fin n), j ∉ I → I.card ≤ d →
        m ≤ (B j \ I.biUnion B).card :=
  Iff.rfl

/-- A column-indexed block family $B$ is $d$-disjunct if it is $1$-fold $d$-disjunct. -/
def IsDisjunctBlocks {t n : ℕ} (B : Fin n → Finset (Fin t)) (d : ℕ) : Prop :=
  IsFoldDisjunctBlocks B d 1

/-- Unfolding lemma for `IsDisjunctBlocks`. -/
theorem isDisjunctBlocks_def {t n : ℕ} (B : Fin n → Finset (Fin t)) (d : ℕ) :
    IsDisjunctBlocks B d ↔
      ∀ j : Fin n, ∀ I : Finset (Fin n), j ∉ I → I.card ≤ d →
        1 ≤ (B j \ I.biUnion B).card :=
  Iff.rfl

/-- A column-indexed block family $B$ is $d$-doubly disjunct if it is $2$-fold $d$-disjunct. -/
def IsDoublyDisjunctBlocks {t n : ℕ} (B : Fin n → Finset (Fin t)) (d : ℕ) : Prop :=
  IsFoldDisjunctBlocks B d 2

/-- Unfolding lemma for `IsDoublyDisjunctBlocks`. -/
theorem isDoublyDisjunctBlocks_def {t n : ℕ} (B : Fin n → Finset (Fin t)) (d : ℕ) :
    IsDoublyDisjunctBlocks B d ↔
      ∀ j : Fin n, ∀ I : Finset (Fin n), j ∉ I → I.card ≤ d →
        2 ≤ (B j \ I.biUnion B).card :=
  Iff.rfl

/-- Exact-$d$ distinct-columns formulation of $m$-fold $d$-disjunctness for a column-indexed block
family $B : \mathrm{Fin}\ n \to \mathrm{Finset}\ (\mathrm{Fin}\ t)$. -/
def IsExactFoldDisjunctBlocks {t n : ℕ} (B : Fin n → Finset (Fin t)) (d m : ℕ) : Prop :=
  ∀ j : Fin n, ∀ I : Finset (Fin n), j ∉ I → I.card = d →
    m ≤ (B j \ I.biUnion B).card

/-- Unfolding lemma for `IsExactFoldDisjunctBlocks`. -/
theorem isExactFoldDisjunctBlocks_def {t n : ℕ} (B : Fin n → Finset (Fin t)) (d m : ℕ) :
    IsExactFoldDisjunctBlocks B d m ↔
      ∀ j : Fin n, ∀ I : Finset (Fin n), j ∉ I → I.card = d →
        m ≤ (B j \ I.biUnion B).card :=
  Iff.rfl

/-- Exact-$d$ distinct-columns formulation of a $d$-disjunct block family. -/
def IsExactDisjunctBlocks {t n : ℕ} (B : Fin n → Finset (Fin t)) (d : ℕ) : Prop :=
  IsExactFoldDisjunctBlocks B d 1

/-- Exact-$d$ distinct-columns formulation of a $d$-doubly disjunct block family. -/
def IsExactDoublyDisjunctBlocks {t n : ℕ} (B : Fin n → Finset (Fin t)) (d : ℕ) : Prop :=
  IsExactFoldDisjunctBlocks B d 2

/-- Every $d$-doubly disjunct column family is $d$-disjunct. -/
theorem IsDoublyDisjunctBlocks.isDisjunctBlocks {t n d : ℕ} {B : Fin n → Finset (Fin t)}
    (h : IsDoublyDisjunctBlocks B d) :
    IsDisjunctBlocks B d :=
  fun j I hjI hI ↦ le_trans (by decide : 1 ≤ 2) (h j I hjI hI)

/-- Every exact-$d$ doubly disjunct column family is exact-$d$ disjunct. -/
theorem IsExactDoublyDisjunctBlocks.isExactDisjunctBlocks {t n d : ℕ}
    {B : Fin n → Finset (Fin t)} (h : IsExactDoublyDisjunctBlocks B d) :
    IsExactDisjunctBlocks B d :=
  fun j I hjI hI ↦ le_trans (by decide : 1 ≤ 2) (h j I hjI hI)

/-- At-most-$d$ fold-disjunctness of a column family implies exact-$d$ fold-disjunctness. -/
theorem IsFoldDisjunctBlocks.isExactFoldDisjunctBlocks {t n d m : ℕ}
    {B : Fin n → Finset (Fin t)} (h : IsFoldDisjunctBlocks B d m) :
    IsExactFoldDisjunctBlocks B d m :=
  fun j I hjI hI ↦ h j I hjI (le_of_eq hI)

/-- When $d < n$, exact-$d$ and at-most-$d$ fold-disjunctness of a column family
$B : \mathrm{Fin}\ n \to \mathrm{Finset}\ (\mathrm{Fin}\ t)$ are equivalent. -/
theorem isExactFoldDisjunctBlocks_iff_isFoldDisjunctBlocks {t n d m : ℕ}
    {B : Fin n → Finset (Fin t)} (hd : d < n) :
    IsExactFoldDisjunctBlocks B d m ↔ IsFoldDisjunctBlocks B d m := by
  refine ⟨fun h j I hjI hI ↦ ?_, IsFoldDisjunctBlocks.isExactFoldDisjunctBlocks⟩
  have hsub : I ⊆ Finset.univ.erase j :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ I, hjI⟩
  have hcard : d ≤ (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    omega
  obtain ⟨J, hIJ, hJsub, hJcard⟩ := Finset.exists_subsuperset_card_eq hsub hI hcard
  have hjJ : j ∉ J := (Finset.subset_erase.mp hJsub).2
  have hJ : m ≤ (B j \ J.biUnion B).card := h j J hjJ hJcard
  refine le_trans hJ (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  refine ⟨hx.1, fun hxI ↦ hx.2 ?_⟩
  exact Finset.biUnion_subset_biUnion_of_subset_left B hIJ hxI

/-- For a family of distinct columns (`Function.Injective B`), fold-disjunctness of the column
family `B` is equivalent to fold-disjunctness of the set of blocks `Finset.univ.image B`. -/
theorem isFoldDisjunctDesign_image_iff {t n d m : ℕ} {B : Fin n → Finset (Fin t)}
    (hB : Function.Injective B) :
    IsFoldDisjunctDesign (Finset.univ.image B) d m ↔ IsFoldDisjunctBlocks B d m := by
  constructor
  · intro h j I hjI hI
    have hBj : B j ∈ Finset.univ.image B := Finset.mem_image_of_mem B (Finset.mem_univ j)
    have hIsub : I.image B ⊆ Finset.univ.image B :=
      Finset.image_subset_image (Finset.subset_univ I)
    have hj_not_mem : B j ∉ I.image B := by
      rw [Finset.mem_image]
      rintro ⟨k, hk, hBk⟩
      exact hjI (hB hBk ▸ hk)
    have hIcard : (I.image B).card ≤ d := by
      rwa [Finset.card_image_of_injective I hB]
    have hres := h (B j) hBj (I.image B) hIsub hj_not_mem hIcard
    have hbi : (I.image B).biUnion id = I.biUnion B := by
      ext x
      simp
    rwa [hbi] at hres
  · intro h Z hZ I hIF hZI hI
    rw [Finset.mem_image] at hZ
    obtain ⟨j, _, rfl⟩ := hZ
    let J : Finset (Fin n) := Finset.univ.filter fun k ↦ B k ∈ I
    have hJI : J.image B = I := by
      ext X
      simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hX
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hIF hX)
        exact ⟨k, hX, rfl⟩
    have hjJ : j ∉ J := by
      simp [J, hZI]
    have hJcard : J.card ≤ d := by
      have : J.card = I.card := by
        rw [← hJI, Finset.card_image_of_injective J hB]
      omega
    have hres := h j J hjJ hJcard
    have hbi : J.biUnion B = I.biUnion id := by
      rw [← hJI]
      ext x
      simp
    rwa [hbi] at hres

/-- A binary incidence matrix $M \in \{0, 1\}^{t \times n}$ is $d$-disjunct if its column blocks
are $d$-disjunct. -/
def IsDisjunctMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) : Prop :=
  IsDisjunctBlocks (matrixBlocks M) d

/-- A binary incidence matrix $M \in \{0, 1\}^{t \times n}$ is $d$-doubly disjunct if its column
blocks are $d$-doubly disjunct. -/
def IsDoublyDisjunctMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) : Prop :=
  IsDoublyDisjunctBlocks (matrixBlocks M) d

/-- Exact-$d$ distinct-columns formulation of a $d$-disjunct binary matrix. -/
def IsExactDisjunctMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) : Prop :=
  IsExactDisjunctBlocks (matrixBlocks M) d

/-- Exact-$d$ distinct-columns formulation of a $d$-doubly disjunct binary matrix. -/
def IsExactDoublyDisjunctMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) (d : ℕ) : Prop :=
  IsExactDoublyDisjunctBlocks (matrixBlocks M) d

/-- Every $d$-doubly disjunct binary matrix is $d$-disjunct. -/
theorem IsDoublyDisjunctMatrix.isDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (h : IsDoublyDisjunctMatrix M d) :
    IsDisjunctMatrix M d :=
  IsDoublyDisjunctBlocks.isDisjunctBlocks h

/-- Every exact-$d$ doubly disjunct binary matrix is exact-$d$ disjunct. -/
theorem IsExactDoublyDisjunctMatrix.isExactDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (h : IsExactDoublyDisjunctMatrix M d) :
    IsExactDisjunctMatrix M d :=
  IsExactDoublyDisjunctBlocks.isExactDisjunctBlocks h

/-- When $d < n$, exact-$d$ and at-most-$d$ double disjunctness of a $t \times n$ binary matrix are
equivalent. -/
theorem isExactDoublyDisjunctMatrix_iff_isDoublyDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hd : d < n) :
    IsExactDoublyDisjunctMatrix M d ↔ IsDoublyDisjunctMatrix M d :=
  isExactFoldDisjunctBlocks_iff_isFoldDisjunctBlocks hd

/-! ### Section II: The Fano Plane Block Design -/

/-- The $7$ column blocks of the Fano plane on $7$ vertices (`Fin 7`), ordered as a $0$-indexed
translation of $\{1,2,4\}, \{2,3,5\}, \{3,4,6\}, \{4,5,7\}, \{1,5,6\}, \{2,6,7\}, \{1,3,7\}$. -/
def fanoBlocks : Fin 7 → Finset (Fin 7)
  | 0 => {0, 1, 3}
  | 1 => {1, 2, 4}
  | 2 => {2, 3, 5}
  | 3 => {3, 4, 6}
  | 4 => {0, 4, 5}
  | 5 => {1, 5, 6}
  | 6 => {0, 2, 6}

/-- The Fano plane block design $\mathcal{F} \subseteq 2^{[7]}$ consisting of the $7$ lines of the
Fano plane. -/
def fanoPlane : Finset (Finset (Fin 7)) :=
  Finset.univ.image fanoBlocks

/-- The Fano plane has exactly $7$ blocks. -/
@[simp, grind =]
theorem card_fanoPlane : fanoPlane.card = 7 := by
  decide

/-- The column-block map `fanoBlocks` is injective. -/
theorem fanoBlocks_injective : Function.Injective fanoBlocks := by
  decide

/-- Every block of the Fano plane has size $3$. -/
theorem card_block_of_mem_fanoPlane : ∀ B ∈ fanoPlane, B.card = 3 := by
  simp only [fanoPlane, Finset.forall_mem_image]
  decide

/-- Every vertex in `Fin 7` is contained in exactly $3$ blocks of the Fano plane. -/
theorem card_filter_mem_fanoPlane :
    ∀ v : Fin 7, (fanoPlane.filter fun B ↦ v ∈ B).card = 3 := by
  decide

/-- Any two distinct blocks of the Fano plane intersect in exactly $1$ vertex. -/
theorem card_inter_of_mem_fanoPlane :
    ∀ B₁ ∈ fanoPlane, ∀ B₂ ∈ fanoPlane, B₁ ≠ B₂ → (B₁ ∩ B₂).card = 1 := by
  simp only [fanoPlane, Finset.forall_mem_image]
  have h : ∀ i : Fin 7, ∀ j : Fin 7, i ≠ j → (fanoBlocks i ∩ fanoBlocks j).card = 1 := by
    decide
  intro i _ j _ hij
  exact h i j (fun heq ↦ hij (heq ▸ rfl))

/-- For any block $Z \in \mathrm{fanoPlane}$ and any subset $I \subseteq \mathrm{fanoPlane}$ not
containing $Z$, $|Z \setminus \bigcup_{B \in I} B| \ge 3 - |I|$. -/
theorem sub_card_le_card_sdiff_of_mem_fanoPlane {Z : Finset (Fin 7)}
    {I : Finset (Finset (Fin 7))} (hZ : Z ∈ fanoPlane) (hIF : I ⊆ fanoPlane) (hZI : Z ∉ I) :
    3 - I.card ≤ (Z \ I.biUnion id).card := by
  have hZcard : Z.card = 3 := card_block_of_mem_fanoPlane Z hZ
  have hdecomp : (Z \ I.biUnion id).card + (Z ∩ I.biUnion id).card = Z.card :=
    Finset.card_sdiff_add_card_inter Z (I.biUnion id)
  have hinter_eq : Z ∩ I.biUnion id = I.biUnion (fun B ↦ Z ∩ B) := Finset.inter_biUnion Z I id
  have hinter_le : (Z ∩ I.biUnion id).card ≤ I.card := by
    rw [hinter_eq]
    calc
      (I.biUnion (fun B ↦ Z ∩ B)).card ≤ ∑ B ∈ I, (Z ∩ B).card := Finset.card_biUnion_le
      _ = ∑ _B ∈ I, 1 := by
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hZB : Z ≠ B := fun hEq ↦ hZI (hEq ▸ hB)
        exact card_inter_of_mem_fanoPlane Z hZ B (hIF hB) hZB
      _ = I.card := by simp
  omega

/-- The Fano plane is a $1$-doubly disjunct block design on $7$ vertices. -/
theorem isDoublyDisjunctDesign_fanoPlane_one : IsDoublyDisjunctDesign fanoPlane 1 := by
  intro Z hZ I hIF hZI hI
  have h := sub_card_le_card_sdiff_of_mem_fanoPlane hZ hIF hZI
  omega

/-- The Fano plane is a $2$-disjunct block design on $7$ vertices. -/
theorem isDisjunctDesign_fanoPlane_two : IsDisjunctDesign fanoPlane 2 := by
  intro Z hZ I hIF hZI hI
  have h := sub_card_le_card_sdiff_of_mem_fanoPlane hZ hIF hZI
  omega

/-! ### Section II: The Graham–Sloane Construction of $1$-Doubly Disjunct Block Designs -/

/-- The family $\mathcal{S}^t_w$ of all blocks on $t$ vertices (`Fin t`) of constant weight
(cardinality) $w$. -/
def constantWeightDesign (t w : ℕ) : Finset (Finset (Fin t)) :=
  Finset.powersetCard w Finset.univ

/-- Unfolding lemma for `constantWeightDesign`. -/
theorem constantWeightDesign_def (t w : ℕ) :
    constantWeightDesign t w = Finset.powersetCard w Finset.univ :=
  rfl

/-- A block $B$ belongs to `constantWeightDesign t w` if and only if $B.\mathrm{card} = w$. -/
@[simp, grind =]
theorem mem_constantWeightDesign_iff {t w : ℕ} {B : Finset (Fin t)} :
    B ∈ constantWeightDesign t w ↔ B.card = w := by
  simp [constantWeightDesign]

/-- The cardinality of `constantWeightDesign t w` is $\binom{t}{w}$. -/
@[simp, grind =]
theorem card_constantWeightDesign (t w : ℕ) :
    (constantWeightDesign t w).card = t.choose w := by
  simp [constantWeightDesign]

/-- The Graham–Sloane modular index-sum map $f : 2^{[t]} \to \mathbb{Z}/t\mathbb{Z}$ sending a
block $B \subseteq \mathrm{Fin}\ t$ to $\sum_{i \in B} (i + 1) \pmod{t}$. -/
def grahamSloaneSum {t : ℕ} (B : Finset (Fin t)) : ZMod t :=
  ∑ i ∈ B, ((i.1 + 1 : ℕ) : ZMod t)

/-- Unfolding lemma for `grahamSloaneSum`. -/
theorem grahamSloaneSum_def {t : ℕ} (B : Finset (Fin t)) :
    grahamSloaneSum B = ∑ i ∈ B, ((i.1 + 1 : ℕ) : ZMod t) :=
  rfl

/-- The Graham–Sloane block design on $t$ vertices with block weight $w$ and residue class
$r \in \mathbb{Z}/t\mathbb{Z}$, defined as the fiber
$f^{-1}(r) = \{B \in \mathcal{S}^t_w \mid \sum_{i \in B} (i + 1) \equiv r \pmod{t}\}$. -/
def grahamSloaneDesign (t w : ℕ) (r : ZMod t) : Finset (Finset (Fin t)) :=
  (constantWeightDesign t w).filter fun B ↦ grahamSloaneSum B = r

/-- Unfolding lemma for `grahamSloaneDesign`. -/
theorem grahamSloaneDesign_def (t w : ℕ) (r : ZMod t) :
    grahamSloaneDesign t w r =
      (constantWeightDesign t w).filter fun B ↦ grahamSloaneSum B = r :=
  rfl

/-- A block $B$ belongs to `grahamSloaneDesign t w r` if and only if $|B| = w$ and
`grahamSloaneSum B = r`. -/
@[simp, grind =]
theorem mem_grahamSloaneDesign_iff {t w : ℕ} {r : ZMod t} {B : Finset (Fin t)} :
    B ∈ grahamSloaneDesign t w r ↔ B.card = w ∧ grahamSloaneSum B = r := by
  simp [grahamSloaneDesign]

/-- Any two distinct blocks $Z \ne B$ in `grahamSloaneDesign t w r` satisfy
$|Z \setminus B| \ge 2$. -/
theorem two_le_card_sdiff_of_mem_grahamSloaneDesign {t w : ℕ} {r : ZMod t}
    {Z B : Finset (Fin t)} (hZ : Z ∈ grahamSloaneDesign t w r)
    (hB : B ∈ grahamSloaneDesign t w r) (hZB : Z ≠ B) :
    2 ≤ (Z \ B).card := by
  rw [mem_grahamSloaneDesign_iff] at hZ hB
  have hcard_eq : (Z \ B).card = (B \ Z).card := by
    have h1 := Finset.card_sdiff_add_card_inter Z B
    have h2 := Finset.card_sdiff_add_card_inter B Z
    rw [Finset.inter_comm B Z] at h2
    omega
  have hsum_eq :
      ∑ i ∈ Z \ B, ((i.1 + 1 : ℕ) : ZMod t) = ∑ i ∈ B \ Z, ((i.1 + 1 : ℕ) : ZMod t) := by
    have hZdecomp :
        grahamSloaneSum Z =
          (∑ i ∈ Z \ B, ((i.1 + 1 : ℕ) : ZMod t)) +
            ∑ i ∈ Z ∩ B, ((i.1 + 1 : ℕ) : ZMod t) := by
      unfold grahamSloaneSum
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Z B), Finset.sdiff_union_inter]
    have hBdecomp :
        grahamSloaneSum B =
          (∑ i ∈ B \ Z, ((i.1 + 1 : ℕ) : ZMod t)) +
            ∑ i ∈ Z ∩ B, ((i.1 + 1 : ℕ) : ZMod t) := by
      unfold grahamSloaneSum
      rw [Finset.inter_comm Z B,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter B Z), Finset.sdiff_union_inter]
    have hEq : grahamSloaneSum Z = grahamSloaneSum B := hZ.2.trans hB.2.symm
    rw [hZdecomp, hBdecomp] at hEq
    exact add_right_cancel hEq
  by_contra hlt
  generalize hkZ : (Z \ B).card = k at hlt hcard_eq
  have hkB : (B \ Z).card = k := hcard_eq.symm
  interval_cases k
  · have hZsubB : Z ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hkZ)
    have hBsubZ : B ⊆ Z := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hkB)
    exact hZB (Finset.Subset.antisymm hZsubB hBsubZ)
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hkZ
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hkB
    rw [hz, hb, Finset.sum_singleton, Finset.sum_singleton] at hsum_eq
    push_cast at hsum_eq
    have hval_eq : (z.1 : ZMod t) = (b.1 : ZMod t) := add_right_cancel hsum_eq
    have : NeZero t := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt z.2)⟩
    have hz_val : ((z.1 : ℕ) : ZMod t).val = z.1 := ZMod.val_natCast_of_lt z.2
    have hb_val : ((b.1 : ℕ) : ZMod t).val = b.1 := ZMod.val_natCast_of_lt b.2
    have hzb : z = b := Fin.ext (by rw [← hz_val, ← hb_val, hval_eq])
    have hz_mem : z ∈ Z \ B := by simp [hz]
    have hb_mem : b ∈ B \ Z := by simp [hb]
    rw [← hzb] at hb_mem
    exact (Finset.mem_sdiff.mp hz_mem).2 (Finset.mem_sdiff.mp hb_mem).1

/-- For every number of vertices $t$, block weight $w$, and residue class
$r \in \mathbb{Z}/t\mathbb{Z}$, the Graham–Sloane fiber `grahamSloaneDesign t w r` is $1$-doubly
disjunct in the exact-$1$ distinct-blocks sense. -/
theorem isExactDoublyDisjunctDesign_grahamSloaneDesign (t w : ℕ) (r : ZMod t) :
    IsExactDoublyDisjunctDesign (grahamSloaneDesign t w r) 1 := by
  intro Z hZ I hIF hZI hIcard
  obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hIcard
  have hB : B ∈ grahamSloaneDesign t w r := hIF (Finset.mem_singleton_self B)
  have hZB : Z ≠ B := fun hEq ↦ hZI (by simp [hEq])
  simpa using two_le_card_sdiff_of_mem_grahamSloaneDesign hZ hB hZB

/-- When $2 \le w$, `grahamSloaneDesign t w r` is also $1$-doubly disjunct in the at-most-$1$ sense
(including the empty index set $I = \emptyset$). -/
theorem isDoublyDisjunctDesign_grahamSloaneDesign {t w : ℕ} (hw : 2 ≤ w) (r : ZMod t) :
    IsDoublyDisjunctDesign (grahamSloaneDesign t w r) 1 := by
  intro Z hZ I hIF hZI hIcard
  have hcard : I.card ≤ 1 := hIcard
  interval_cases hI : I.card
  · rw [Finset.card_eq_zero.mp hI]
    simp [(mem_grahamSloaneDesign_iff.mp hZ).1, hw]
  · exact isExactDoublyDisjunctDesign_grahamSloaneDesign t w r Z hZ I hIF hZI hI

/-- The sum of the cardinalities of the Graham–Sloane residue classes over all
$r \in \mathbb{Z}/t\mathbb{Z}$ equals $\binom{t}{w}$. -/
theorem sum_card_grahamSloaneDesign {t : ℕ} [NeZero t] (w : ℕ) :
    ∑ r : ZMod t, (grahamSloaneDesign t w r).card = t.choose w := by
  rw [← card_constantWeightDesign t w]
  exact Finset.card_eq_sum_card_fiberwise
    (f := grahamSloaneSum) (s := constantWeightDesign t w) (t := Finset.univ)
    (fun B _ ↦ Finset.mem_univ (grahamSloaneSum B)) |>.symm

/-- By the pigeonhole principle, for $t > 0$ and any weight $w$, there exists a residue class
$r \in \mathbb{Z}/t\mathbb{Z}$ whose Graham–Sloane $1$-doubly disjunct block design has cardinality
at least $\binom{t}{w} / t$ (stated in $\mathbb{N}$ as
$\binom{t}{w} \le t \cdot |\mathcal{F}_r|$). -/
theorem exists_grahamSloaneDesign_card_ge {t : ℕ} (ht : 0 < t) (w : ℕ) :
    ∃ r : ZMod t, t.choose w ≤ t * (grahamSloaneDesign t w r).card := by
  have : NeZero t := ⟨Nat.ne_of_gt ht⟩
  by_contra! hlt
  have hsum :
      ∑ r : ZMod t, (t * (grahamSloaneDesign t w r).card) <
        ∑ _r : ZMod t, t.choose w := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro r _
    exact hlt r
  rw [← Finset.mul_sum, sum_card_grahamSloaneDesign, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul] at hsum
  exact lt_irrefl (t * t.choose w) hsum

/-- Real-division form of the Graham–Sloane cardinality lower bound: for $t > 0$, some residue class
$r \in \mathbb{Z}/t\mathbb{Z}$ satisfies
$\frac{1}{t} \binom{t}{w} \le |\mathrm{grahamSloaneDesign}\ t\ w\ r|$. -/
theorem exists_grahamSloaneDesign_card_ge_div {t : ℕ} (ht : 0 < t) (w : ℕ) :
    ∃ r : ZMod t,
      (t.choose w : ℝ) / (t : ℝ) ≤ ((grahamSloaneDesign t w r).card : ℝ) := by
  obtain ⟨r, hr⟩ := exists_grahamSloaneDesign_card_ge ht w
  refine ⟨r, ?_⟩
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [div_le_iff₀ htR, mul_comm]
  exact_mod_cast hr

end Papers.arxiv_2305_05112
