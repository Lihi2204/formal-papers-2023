module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, Nurettin Irmak, Steven J.
   Miller, Laszlo Szalay, Sindy Xin Zhang, "Schreier Multisets and the $s$-step Fibonacci
   Sequences", arXiv:2304.05409 (v2), https://arxiv.org/abs/2304.05409. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Definitions for Schreier Multisets and the $s$-step Fibonacci Sequences

This module defines the sequences, generalized Pascal coefficients, Schreier multiset families,
colored Schreier families, restricted integer compositions, and nonlinear Schreier families
studied in Chu–Irmak–Miller–Szalay–Zhang (`arXiv:2304.05409v2`), together with their basic
membership and characterization lemmas.

Throughout the paper, $\mathbb{N}$ denotes the positive integers $\mathbb{Z}_{\ge 1}$, while
$\mathbb{Z}_{\ge 0}$ denotes the nonnegative integers (`ℕ` in Lean). All declarations live in
`namespace Papers.arxiv_2304_05409`.

## Main definitions

- `sStepFib`: the $s$-step Fibonacci sequence $F^{(s)}_n$ (Section 1).
- `delayedFib`: the delayed Fibonacci sequence $K^{(u)}_n$ satisfying
  $K^{(u)}_1 = \dots = K^{(u)}_u = 1$ and $K^{(u)}_n = K^{(u)}_{n-1} + K^{(u)}_{n-u}$ (Section 1).
- `sPascal`: the $s$-Pascal coefficient $\binom{n}{k}_s$ counting distributions of $k$ identical
  objects into $n$ labelled boxes of capacity at most $s$ (Section 2).
- `intChoose`: the binomial coefficient $\binom{u}{v}$ with the paper's convention
  $\binom{u}{v} = 0$ for all $u < v$ in $\mathbb{Z}$ (Proposition 1).
- `baseMultisetA`, `schreierMultisetA`: the ambient multiset and Schreier multiset family
  $\mathcal{A}^{(s-1)}_n$ (Section 1, Theorem 1).
- `baseMultisetB`, `schreierMultisetB`: the ambient multiset and Schreier-type multiset family
  $\mathcal{B}^{\mathbf{s}, u}_n$ (Section 1, Theorem 2).
- `coloredBaseSet`, `coloredSchreierSet`: the colored ground set $H^{(s-1)}_n$ and colored
  Schreier family $\mathcal{C}^{(s-1)}_n$ (Section 1, Theorem 3).
- `restrictedCompositions`, `restrictedCompositionsK`: integer compositions of $n$ (and those
  with $k$ parts) whose smallest part is strictly greater than $k^p$, counting $K_{n, p}$ and
  $K_{n, p, k}$ (Section 1, Section 3).
- `nonlinearSchreierStrict`, `nonlinearSchreierA`, `nonlinearSchreierB`: the nonlinear Schreier
  set families $\mathcal{S}^p_n$, $\mathcal{A}^p_n$, and $\mathcal{B}^p_n$ (Section 1, Section 3).
-/

public section

namespace Papers.arxiv_2304_05409

/-! ### Sequences and binomial coefficients -/

/-- The $s$-step Fibonacci sequence $F^{(s)}_n$ for $n \ge 0$, with $F^{(s)}_0 = 0$,
$F^{(s)}_1 = 1$, and $F^{(s)}_n = \sum_{j=1}^{s} F^{(s)}_{n-j}$ for $n \ge 2$
(where terms with nonpositive index are $0$). -/
def sStepFib (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      ∑ j ∈ (Finset.Icc 1 (min s (n + 1))).attach, sStepFib s (n + 2 - j.1)
termination_by n => n
decreasing_by
  have hj : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
  omega

@[simp]
theorem sStepFib_zero (s : ℕ) : sStepFib s 0 = 0 := by
  rw [sStepFib]

@[simp]
theorem sStepFib_one (s : ℕ) : sStepFib s 1 = 1 := by
  rw [sStepFib]

theorem sStepFib_add_two (s n : ℕ) :
    sStepFib s (n + 2) = ∑ j ∈ Finset.Icc 1 (min s (n + 1)), sStepFib s (n + 2 - j) := by
  rw [sStepFib, Finset.sum_attach (Finset.Icc 1 (min s (n + 1))) (fun j => sStepFib s (n + 2 - j))]

/-- The $s$-step Fibonacci sequence extended to all integers $n \in \mathbb{Z}$, with
$F^{(s)}_n = 0$ for all $n \le 0$. -/
def sStepFibInt (s : ℕ) (n : ℤ) : ℕ :=
  if n ≤ 0 then 0 else sStepFib s n.toNat

@[simp]
theorem sStepFibInt_of_nonpos {s : ℕ} {n : ℤ} (hn : n ≤ 0) : sStepFibInt s n = 0 := by
  simp [sStepFibInt, hn]

@[simp]
theorem sStepFibInt_natCast (s n : ℕ) : sStepFibInt s (n : ℤ) = sStepFib s n := by
  rcases n with _ | n
  · simp [sStepFibInt]
  · simp [sStepFibInt]

/-- For $n \ge 2$, the integer-indexed $s$-step Fibonacci sequence satisfies the full $s$-term
recurrence $F^{(s)}_n = \sum_{j=1}^s F^{(s)}_{n - j}$ with $F^{(s)}_m = 0$ for $m \le 0$. -/
theorem sStepFibInt_recurrence (s : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    sStepFibInt s n = ∑ j ∈ Finset.Icc 1 s, sStepFibInt s ((n : ℤ) - (j : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sStepFibInt_natCast, sStepFib_add_two]
  have hsub : Finset.Icc 1 (min s (m + 1)) ⊆ Finset.Icc 1 s :=
    Finset.Icc_subset_Icc_right (min_le_left _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ m + 1 := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _)
    have hcast : ((m + 2 : ℕ) : ℤ) - (j : ℤ) = ((m + 2 - j : ℕ) : ℤ) := by omega
    rw [hcast, sStepFibInt_natCast]
  · intro j hj hnot
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hgt : m + 1 < j := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hj1, le_min hjs (not_lt.mp hle)⟩)
    exact sStepFibInt_of_nonpos (by omega)

/-- The sequence $K^{(u)}_n$ defined for $u \ge 2$ by $K^{(u)}_1 = \dots = K^{(u)}_u = 1$ and
$K^{(u)}_n = K^{(u)}_{n-1} + K^{(u)}_{n-u}$ for $n \ge u + 1$ (and $K^{(u)}_0 = 0$). -/
def delayedFib (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if u = 0 then 0
      else if n + 1 ≤ u then 1
      else delayedFib u n + delayedFib u (n + 1 - u)
termination_by n => n
decreasing_by
  · omega
  · omega

@[simp]
theorem delayedFib_zero (u : ℕ) : delayedFib u 0 = 0 := by
  rw [delayedFib]

theorem delayedFib_of_le {u n : ℕ} (hu : 1 ≤ u) (hn1 : 1 ≤ n) (hnu : n ≤ u) :
    delayedFib u n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [delayedFib]
  have hu0 : u ≠ 0 := by omega
  simp [hu0, hnu]

theorem delayedFib_rec {u n : ℕ} (hu : 1 ≤ u) (hn : u + 1 ≤ n) :
    delayedFib u n = delayedFib u (n - 1) + delayedFib u (n - u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [delayedFib]
  have hu0 : u ≠ 0 := by omega
  have hnot : ¬ (m + 1 ≤ u) := by omega
  simp [hu0, hnot]

/-- The $s$-Pascal coefficient $\binom{n}{k}_s$: the number of ways to distribute $k$ identical
objects among $n$ labelled boxes, each of capacity at most $s$. -/
def sPascal (s n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin n → Fin (s + 1) => ∑ i, (f i : ℕ) = k)).card

theorem sPascal_def (s n k : ℕ) :
    sPascal s n k =
      (Finset.univ.filter (fun f : Fin n → Fin (s + 1) => ∑ i, (f i : ℕ) = k)).card := by
  rw [sPascal]

/-- Integer-argument binomial coefficient $\binom{u}{v}$ following the convention of
Proposition 1 that $\binom{u}{v} = 0$ whenever $u < v$ (including $u < 0$). -/
def intChoose (u : ℤ) (v : ℕ) : ℕ :=
  if u < (v : ℤ) then 0 else Nat.choose u.toNat v

theorem intChoose_def (u : ℤ) (v : ℕ) :
    intChoose u v = if u < (v : ℤ) then 0 else Nat.choose u.toNat v := by
  rw [intChoose]

@[simp]
theorem intChoose_of_lt {u : ℤ} {v : ℕ} (h : u < (v : ℤ)) : intChoose u v = 0 := by
  simp [intChoose, h]

theorem intChoose_of_le {u : ℤ} {v : ℕ} (h : (v : ℤ) ≤ u) :
    intChoose u v = Nat.choose u.toNat v := by
  simp [intChoose, not_lt.mpr h]

@[simp]
theorem intChoose_natCast (u v : ℕ) : intChoose (u : ℤ) v = Nat.choose u v := by
  by_cases h : u < v
  · rw [intChoose_of_lt (by exact_mod_cast h), Nat.choose_eq_zero_of_lt h]
  · rw [intChoose_of_le (by exact_mod_cast not_lt.mp h)]
    simp

/-! ### Linear Schreier multiset families -/

/-- The ambient multiset $\{1^{s-1}, \dots, (n-1)^{s-1}, n\}$ for Theorem 1. -/
def baseMultisetA (s n : ℕ) : Multiset ℕ :=
  (∑ i ∈ Finset.Icc 1 (n - 1), Multiset.replicate (s - 1) i) + {n}

theorem baseMultisetA_def (s n : ℕ) :
    baseMultisetA s n = (∑ i ∈ Finset.Icc 1 (n - 1), Multiset.replicate (s - 1) i) + {n} := by
  rw [baseMultisetA]

@[simp]
theorem count_baseMultisetA {s n x : ℕ} (hn : 1 ≤ n) :
    Multiset.count x (baseMultisetA s n) =
      if 1 ≤ x ∧ x ≤ n - 1 then s - 1 else if x = n then 1 else 0 := by
  unfold baseMultisetA
  rw [Multiset.count_add, Multiset.count_sum', Multiset.count_singleton]
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  by_cases hx : 1 ≤ x ∧ x ≤ n - 1
  · have hmem : x ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr hx
    have hne' : x ≠ n := by omega
    simp [hx, hmem, hne']
  · have hnot : x ∉ Finset.Icc 1 (n - 1) := fun h => hx (Finset.mem_Icc.mp h)
    by_cases hxn : x = n
    · subst hxn
      simp [hx, hnot]
    · simp [hx, hnot, hxn]

/-- The Schreier multiset family
$\mathcal{A}^{(s-1)}_n = \{A \subseteq \{1^{s-1}, \dots, (n-1)^{s-1}, n\} :
n \in A \text{ and } \min A \ge |A|\}$ (Theorem 1). -/
def schreierMultisetA (s n : ℕ) : Finset (Multiset ℕ) :=
  (baseMultisetA s n).powerset.toFinset.filter (fun A => n ∈ A ∧ ∀ x ∈ A, A.card ≤ x)

@[simp]
theorem mem_schreierMultisetA {s n : ℕ} {A : Multiset ℕ} :
    A ∈ schreierMultisetA s n ↔ A ≤ baseMultisetA s n ∧ n ∈ A ∧ ∀ x ∈ A, A.card ≤ x := by
  simp [schreierMultisetA]

/-- The ambient multiset $\{1^{s_1}, 2^{s_2}, \dots, n^{s_n}\}$ for Theorem 2. -/
def baseMultisetB (s : ℕ → ℕ) (n : ℕ) : Multiset ℕ :=
  ∑ i ∈ Finset.Icc 1 n, Multiset.replicate (s i) i

theorem baseMultisetB_def (s : ℕ → ℕ) (n : ℕ) :
    baseMultisetB s n = ∑ i ∈ Finset.Icc 1 n, Multiset.replicate (s i) i := by
  rw [baseMultisetB]

@[simp]
theorem count_baseMultisetB (s : ℕ → ℕ) (n x : ℕ) :
    Multiset.count x (baseMultisetB s n) = if 1 ≤ x ∧ x ≤ n then s x else 0 := by
  unfold baseMultisetB
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  by_cases hx : 1 ≤ x ∧ x ≤ n
  · simp [hx, Finset.mem_Icc.mpr hx]
  · simp [hx, Finset.mem_Icc]

/-- The Schreier-type multiset family
$\mathcal{B}^{\mathbf{s}, u}_n = \{B \subseteq \{1^{s_1}, \dots, n^{s_n}\} :
B = \emptyset \text{ or } \min B \ge u |B| + 1\}$ (Theorem 2). -/
def schreierMultisetB (s : ℕ → ℕ) (u n : ℕ) : Finset (Multiset ℕ) :=
  (baseMultisetB s n).powerset.toFinset.filter (fun B => ∀ x ∈ B, u * B.card + 1 ≤ x)

@[simp]
theorem mem_schreierMultisetB {s : ℕ → ℕ} {u n : ℕ} {B : Multiset ℕ} :
    B ∈ schreierMultisetB s u n ↔ B ≤ baseMultisetB s n ∧ ∀ x ∈ B, u * B.card + 1 ≤ x := by
  simp [schreierMultisetB]

/-- The colored ground set
$H^{(s-1)}_n = \{1_1, \dots, 1_{s-1}, \dots, (n-1)_1, \dots, (n-1)_{s-1}, n\}$,
encoded in `ℕ × ℕ` with `(i, j)` representing $i_j$ ($1 \le i \le n - 1$, $1 \le j \le s - 1$)
and `(n, 0)` representing the uncolored element $n$ (Theorem 3). -/
def coloredBaseSet (s n : ℕ) : Finset (ℕ × ℕ) :=
  insert (n, 0) ((Finset.Icc 1 (n - 1)) ×ˢ (Finset.Icc 1 (s - 1)))

@[simp]
theorem mem_coloredBaseSet {s n : ℕ} {x : ℕ × ℕ} :
    x ∈ coloredBaseSet s n ↔
      x = (n, 0) ∨ ((1 ≤ x.1 ∧ x.1 ≤ n - 1) ∧ (1 ≤ x.2 ∧ x.2 ≤ s - 1)) := by
  simp [coloredBaseSet]

/-- The colored Schreier family
$\mathcal{C}^{(s-1)}_n = \{C \subseteq H^{(s-1)}_n : n \in C \text{ and } \min C \ge |C|\}$,
where the minimum is taken over the underlying integer values `x.1` (Theorem 3). -/
def coloredSchreierSet (s n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (coloredBaseSet s n).powerset.filter (fun C => (n, 0) ∈ C ∧ ∀ x ∈ C, C.card ≤ x.1)

@[simp]
theorem mem_coloredSchreierSet {s n : ℕ} {C : Finset (ℕ × ℕ)} :
    C ∈ coloredSchreierSet s n ↔
      C ⊆ coloredBaseSet s n ∧ (n, 0) ∈ C ∧ ∀ x ∈ C, C.card ≤ x.1 := by
  simp [coloredSchreierSet]

/-! ### Restricted compositions and nonlinear Schreier families -/

/-- The finite set of compositions $(x_1, \dots, x_k)$ of $n$ satisfying
$\min_i x_i > k^p$, whose cardinality is $K_{n, p}$ (Sections 1 and 3). -/
def restrictedCompositions (n p : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (fun c : Composition n => ∀ x ∈ c.blocks, c.length ^ p < x)

@[simp]
theorem mem_restrictedCompositions {n p : ℕ} {c : Composition n} :
    c ∈ restrictedCompositions n p ↔ ∀ x ∈ c.blocks, c.length ^ p < x := by
  simp [restrictedCompositions]

/-- The finite set of compositions of $n$ into $k$ parts whose smallest part is strictly greater
than $k^p$, whose cardinality is $K_{n, p, k}$ (Proposition 1). -/
def restrictedCompositionsK (n p k : ℕ) : Finset (Composition n) :=
  (restrictedCompositions n p).filter (fun c => c.length = k)

@[simp]
theorem mem_restrictedCompositionsK {n p k : ℕ} {c : Composition n} :
    c ∈ restrictedCompositionsK n p k ↔ (∀ x ∈ c.blocks, c.length ^ p < x) ∧ c.length = k := by
  simp [restrictedCompositionsK]

/-- The nonlinear strict Schreier family
$\mathcal{S}^p_n = \{S \subseteq \{1, \dots, n\} : \min S > |S|^p \text{ and } n \in S\}$
(Theorem 4). -/
def nonlinearSchreierStrict (p n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun S => n ∈ S ∧ ∀ x ∈ S, S.card ^ p < x)

@[simp]
theorem mem_nonlinearSchreierStrict {p n : ℕ} {S : Finset ℕ} :
    S ∈ nonlinearSchreierStrict p n ↔
      S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∀ x ∈ S, S.card ^ p < x := by
  simp [nonlinearSchreierStrict]

/-- The nonlinear weak Schreier family
$\mathcal{A}^p_n = \{S \subseteq \{1, \dots, n\} : \min S \ge |S|^p \text{ and } n \in S\}$
(Theorem 4, Theorem 5). -/
def nonlinearSchreierA (p n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun S => n ∈ S ∧ ∀ x ∈ S, S.card ^ p ≤ x)

@[simp]
theorem mem_nonlinearSchreierA {p n : ℕ} {S : Finset ℕ} :
    S ∈ nonlinearSchreierA p n ↔
      S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∀ x ∈ S, S.card ^ p ≤ x := by
  simp [nonlinearSchreierA]

/-- The unfixed-maximum nonlinear Schreier family
$\mathcal{B}^p_n = \{S \subseteq \{1, \dots, n\} :
S = \emptyset \text{ or } (\max S - 1 \in S \text{ and } \min S \ge |S|^p)\}$
(Section 3, Theorem 5). -/
def nonlinearSchreierB (p n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun S =>
    S = ∅ ∨ ∃ hne : S.Nonempty, (S.max' hne - 1) ∈ S ∧ ∀ x ∈ S, S.card ^ p ≤ x)

@[simp]
theorem mem_nonlinearSchreierB {p n : ℕ} {S : Finset ℕ} :
    S ∈ nonlinearSchreierB p n ↔
      S ⊆ Finset.Icc 1 n ∧
        (S = ∅ ∨ ∃ hne : S.Nonempty, (S.max' hne - 1) ∈ S ∧ ∀ x ∈ S, S.card ^ p ≤ x) := by
  simp [nonlinearSchreierB]

end Papers.arxiv_2304_05409
