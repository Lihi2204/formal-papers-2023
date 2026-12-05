module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.ParityAnalytic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Wright's Bijection $\xi_{6,1}$ and Combinatorial Proof of the Watson-Type Identity for $Q_2(n)$

This module constructs, in Lean with standard axioms, Wright's explicit shifted-Durfee bijection
$\xi_{6,1} : \mathcal{Q}_{6,1}(n) \simeq \mathcal{W}_{6,1}(n)$ together with the resulting
combinatorial bijection and proof of the Watson-type partition identity
$Q_2(n) = \sum_{j = -\infty}^{\infty} p((n - j(3j - 2)) / 3)$ in Cristina Ballantine and Mircea
Merca, "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities"
(`arXiv:2302.01253v1`).

## Main declarations

- **Partition families $\mathcal{Q}_{6,1}(n)$ and $\mathcal{W}_{6,1}(n)$**: `IsQ61Part`,
  `isQ61Part_iff`, `q61Partitions`, `q61Count`, `sixMultiplePartitions`, `betaArg_nonneg`,
  `BetaArgLe`, `W61Index`, `W61Pair`, `w61IndexEquivPair`.
- **Wright's explicit bijection $\xi_{6,1}$**: `xi61Equiv`, `xi61PairEquiv`,
  `card_q61Partitions_eq_card_W61Index`, `xi61Equiv_six_witness`.
- **Combinatorial proof of the Watson-type identity for $Q_2(n)$**: `q2ToPDivThreeEquiv`,
  `q2_eq_sum_Icc_pDivThree_combinatorial`, `q2_eq_tsum_pDivThree_combinatorial`,
  `q2ToPDivThreeEquiv_six_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 448–455 (`\label{Th:8}` (ii)): `q2_eq_sum_Icc_pDivThree_combinatorial`,
  `q2_eq_tsum_pDivThree_combinatorial`.
- Lines 831–847 (Section 7.2 combinatorial proof): `IsQ61Part`, `isQ61Part_def`,
  `instDecidablePredIsQ61Part`, `isQ61Part_iff`, `q61Partitions`, `q61Partitions_def`,
  `mem_q61Partitions`, `q61Count`, `q61Count_def`, `sixMultiplePartitions`,
  `sixMultiplePartitions_def`, `mem_sixMultiplePartitions`, `betaArg_nonneg`,
  `mem_Icc_of_betaArg_le`, `BetaArgLe`, `W61Index`, `instFintypeBetaArgLe`, `W61Pair`,
  `w61IndexEquivPair`, `xi61Equiv`, `xi61PairEquiv`, `card_q61Partitions_eq_card_W61Index`,
  `xi61Equiv_six_witness`, `q2ToPDivThreeEquiv`, `q2ToPDivThreeEquiv_six_witness`.

## Formalization notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2302_01253

/-! ### 1. Partition Sets $\mathcal{Q}_{6,1}(n)$ and $\mathcal{W}_{6,1}(n)$ -/

/-- Predicate `m % 6 = 1 ∨ m % 6 = 5` characterizing parts congruent to $\pm 1 \pmod{6}$. -/
def IsQ61Part (m : ℕ) : Prop := m % 6 = 1 ∨ m % 6 = 5

/-- Definitional unfolding of `IsQ61Part`. -/
theorem isQ61Part_def (m : ℕ) : IsQ61Part m ↔ m % 6 = 1 ∨ m % 6 = 5 := by rfl

/-- Decidability of `IsQ61Part`. -/
instance instDecidablePredIsQ61Part : DecidablePred IsQ61Part :=
  fun m ↦ inferInstanceAs (Decidable (m % 6 = 1 ∨ m % 6 = 5))

/-- A natural number is congruent to $\pm 1 \pmod{6}$ if and only if it avoids $\pm 2 \pmod{6}$ and
is not divisible by $3$. -/
theorem isQ61Part_iff (m : ℕ) : IsQ61Part m ↔ IsQ2Part m ∧ ¬ 3 ∣ m := by
  rw [isQ61Part_def, isQ2Part_def, Nat.dvd_iff_mod_eq_zero]; omega

/-- The finite set $\mathcal{Q}_{6,1}(n)$ of partitions of $n$ into distinct parts congruent to
$\pm 1 \pmod{6}$. -/
def q61Partitions (n : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun p ↦ ∀ m ∈ p.parts, IsQ61Part m

/-- Definitional unfolding of `q61Partitions`. -/
theorem q61Partitions_def (n : ℕ) :
    q61Partitions n = (Nat.Partition.distincts n).filter fun p ↦ ∀ m ∈ p.parts, IsQ61Part m := by
  rfl

/-- Membership characterization for `q61Partitions n`. -/
@[simp, grind =] theorem mem_q61Partitions {n : ℕ} {p : n.Partition} :
    p ∈ q61Partitions n ↔ p.parts.Nodup ∧ ∀ m ∈ p.parts, IsQ61Part m := by
  simp [q61Partitions_def, mem_distincts_iff]

/-- Cardinality $|\mathcal{Q}_{6,1}(n)|$ of `q61Partitions n`. -/
def q61Count (n : ℕ) : ℕ := #(q61Partitions n)

/-- Definitional unfolding of `q61Count`. -/
theorem q61Count_def (n : ℕ) : q61Count n = #(q61Partitions n) := by rfl

/-- The finite set of partitions of $m$ into parts divisible by $6$. -/
def sixMultiplePartitions (m : ℕ) : Finset m.Partition := Nat.Partition.restricted m (6 ∣ ·)

/-- Definitional unfolding of `sixMultiplePartitions`. -/
theorem sixMultiplePartitions_def (m : ℕ) :
    sixMultiplePartitions m = Nat.Partition.restricted m (6 ∣ ·) := by rfl

/-- Membership characterization for `sixMultiplePartitions m`. -/
@[simp, grind =] theorem mem_sixMultiplePartitions {m : ℕ} {p : m.Partition} :
    p ∈ sixMultiplePartitions m ↔ ∀ a ∈ p.parts, 6 ∣ a := by
  simp [sixMultiplePartitions_def, Nat.Partition.restricted]

/-- Generalized octagonal values $k(3k - 2)$ are nonnegative for all $k \in \mathbb{Z}$. -/
theorem betaArg_nonneg (k : ℤ) : 0 ≤ k * (3 * k - 2) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : k ≤ -1 := by omega
    have h2 : 3 * k - 2 < 0 := by omega
    nlinarith
  · simp
  · have h1 : 1 ≤ k := by omega
    have h2 : 0 < 3 * k - 2 := by omega
    nlinarith

/-- Whenever $k(3k - 2) \le n$ for $n \in \mathbb{N}$, $k$ lies in $[-n, n]$. -/
theorem mem_Icc_of_betaArg_le {n : ℕ} {k : ℤ} (hk : k * (3 * k - 2) ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-(n : ℤ)) n := by
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra! hlt; nlinarith
  · by_contra! hgt; nlinarith

/-- Bounded octagonal index $k \in \mathbb{Z}$ satisfying $k(3k - 2) \le n$. -/
@[ext] structure BetaArgLe (n : ℕ) where
  /-- Integer index $k$. -/
  k : ℤ
  /-- Upper bound $k(3k - 2) \le n$. -/
  hk : k * (3 * k - 2) ≤ (n : ℤ)

/-- Dependent carrier for $\mathcal{W}_{6,1}(n)$: pairs $(k, \mu)$ with $k \in \mathbb{Z}$,
$k(3k - 2) \le n$, and $\mu$ a partition of $n - k(3k - 2)$ into multiples of $6$. -/
abbrev W61Index (n : ℕ) : Type :=
  (x : BetaArgLe n) ×
    {μ : ((n : ℤ) - x.k * (3 * x.k - 2)).toNat.Partition //
      μ ∈ sixMultiplePartitions ((n : ℤ) - x.k * (3 * x.k - 2)).toNat}

/-- `Fintype` instance for `BetaArgLe n`. -/
instance instFintypeBetaArgLe (n : ℕ) : Fintype (BetaArgLe n) :=
  Fintype.ofEquiv
    {k : ℤ // k ∈ (Finset.Icc (-(n : ℤ)) n).filter fun k ↦ k * (3 * k - 2) ≤ (n : ℤ)}
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
      invFun := fun k ↦ ⟨k.k, Finset.mem_filter.mpr ⟨mem_Icc_of_betaArg_le k.hk, k.hk⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Value-indexed carrier for $\mathcal{W}_{6,1}(n)$: pairs $(\mu, w)$ where $\mu$ is a partition
with parts divisible by $6$, $w = k(3k - 2)$ for some $k \in \mathbb{Z}$, and $|\mu| + w = n$. -/
abbrev W61Pair (n : ℕ) : Type :=
  {w : (Σ m : ℕ, m.Partition) × ℤ //
    (∀ a ∈ w.1.2.parts, 6 ∣ a) ∧ (∃ k : ℤ, w.2 = k * (3 * k - 2)) ∧ (w.1.1 : ℤ) + w.2 = (n : ℤ)}

private def copyPartition {m₁ m₂ : ℕ} (p : m₁.Partition) (h : m₁ = m₂) : m₂.Partition :=
  ⟨p.parts, p.parts_pos, p.parts_sum.trans h⟩

@[simp] private lemma copyPartition_parts {m₁ m₂ : ℕ} (p : m₁.Partition) (h : m₁ = m₂) :
    (copyPartition p h).parts = p.parts := rfl

@[irreducible] private def findBetaRoot (z : ℤ) : ℤ :=
  let s := Nat.sqrt (3 * z.toNat + 1)
  if s % 3 = 2 then ((s : ℤ) + 1) / 3 else (1 - (s : ℤ)) / 3

private lemma findBetaRoot_eq {k : ℤ} : findBetaRoot (k * (3 * k - 2)) = k := by
  unfold findBetaRoot
  have hz : 0 ≤ k * (3 * k - 2) := betaArg_nonneg k
  have hsq : 3 * (k * (3 * k - 2)).toNat + 1 = (3 * k - 1).natAbs * (3 * k - 1).natAbs := by
    have hcast : (((k * (3 * k - 2)).toNat : ℕ) : ℤ) = k * (3 * k - 2) := Int.toNat_of_nonneg hz
    have h1 : ((3 * (k * (3 * k - 2)).toNat + 1 : ℕ) : ℤ) =
        (((3 * k - 1).natAbs * (3 * k - 1).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hcast,
        Nat.cast_mul, Int.natAbs_mul_self']
      ring
    exact Nat.cast_injective h1
  dsimp only
  rw [hsq, Nat.sqrt_eq]
  rcases le_or_gt 1 k with hk | hk
  · have habs : ((3 * k - 1).natAbs : ℤ) = 3 * k - 1 := Int.natAbs_of_nonneg (by omega)
    have hmod : (3 * k - 1).natAbs % 3 = 2 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]; omega
  · have habs : ((3 * k - 1).natAbs : ℤ) = 1 - 3 * k := by omega
    have hmod : (3 * k - 1).natAbs % 3 ≠ 2 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]; omega

private lemma sigma_beta_ext {n : ℕ}
    {x y : W61Index n} (hk : x.1.k = y.1.k) (hp : x.2.1.parts = y.2.1.parts) : x = y := by
  rcases x with ⟨⟨kx, hkx⟩, ⟨μx, hμx⟩⟩
  rcases y with ⟨⟨ky, hky⟩, ⟨μy, hμy⟩⟩
  dsimp at hk hp
  subst hk
  have hμ : μx = μy := Nat.Partition.ext hp
  subst hμ
  rfl

private lemma sigma_partition_ext {p₁ p₂ : Σ m : ℕ, m.Partition}
    (hm : p₁.1 = p₂.1) (hp : p₁.2.parts = p₂.2.parts) : p₁ = p₂ := by
  rcases p₁ with ⟨m₁, μ₁⟩
  rcases p₂ with ⟨m₂, μ₂⟩
  dsimp at hm hp
  subst hm
  exact congrArg (Sigma.mk m₁) (Nat.Partition.ext hp)

/-- Constructive equivalence between the $k$-indexed carrier `W61Index n` and the
$k(3k - 2)$-indexed carrier `W61Pair n` for $\mathcal{W}_{6,1}(n)$. -/
def w61IndexEquivPair (n : ℕ) : W61Index n ≃ W61Pair n where
  toFun x :=
    ⟨(⟨((n : ℤ) - x.1.k * (3 * x.1.k - 2)).toNat, x.2.1⟩, x.1.k * (3 * x.1.k - 2)),
      ⟨mem_sixMultiplePartitions.mp x.2.2, ⟨x.1.k, rfl⟩, by
        have hnn : 0 ≤ (n : ℤ) - x.1.k * (3 * x.1.k - 2) := sub_nonneg.mpr x.1.hk
        rw [Int.toNat_of_nonneg hnn]; ring⟩⟩
  invFun w :=
    let k₀ := findBetaRoot w.1.2
    have hval : k₀ * (3 * k₀ - 2) = w.1.2 := by
      obtain ⟨k', hk'⟩ := w.2.2.1
      have hk0 : k₀ = k' := by change findBetaRoot w.1.2 = k'; rw [hk', findBetaRoot_eq]
      rw [hk0, hk']
    have hle : k₀ * (3 * k₀ - 2) ≤ (n : ℤ) := by
      have hsum := w.2.2.2; omega
    have hm : w.1.1.1 = ((n : ℤ) - k₀ * (3 * k₀ - 2)).toNat := by
      have hsum := w.2.2.2; omega
    ⟨⟨k₀, hle⟩, ⟨copyPartition w.1.1.2 hm, mem_sixMultiplePartitions.mpr w.2.1⟩⟩
  left_inv x := sigma_beta_ext findBetaRoot_eq rfl
  right_inv w := by
    rcases w with ⟨⟨⟨m, μ⟩, b⟩, hdvd, ⟨k, hk⟩, hsum⟩
    dsimp only at hdvd hk hsum
    apply Subtype.ext
    have hk0 : findBetaRoot b = k := by rw [hk, findBetaRoot_eq]
    have hfst : ((n : ℤ) - findBetaRoot b * (3 * findBetaRoot b - 2)).toNat = m := by
      rw [hk0, ← hk]; omega
    have hsnd : findBetaRoot b * (3 * findBetaRoot b - 2) = b := by rw [hk0, hk]
    exact Prod.ext (sigma_partition_ext hfst rfl) hsnd

/-! ### 2. Staircase Bijection and Shifted Rectangular Durfee Decomposition -/

private def stairList : List ℕ → List ℕ
  | [] => []
  | w :: ws => (w + ws.length) :: stairList ws

private def unstairList : List ℕ → List ℕ
  | [] => []
  | a :: l => (a - l.length) :: unstairList l

private lemma length_stairList (ws : List ℕ) : (stairList ws).length = ws.length := by
  induction ws <;> simp [stairList, *]

private lemma length_unstairList (l : List ℕ) : (unstairList l).length = l.length := by
  induction l <;> simp [unstairList, *]

private lemma unstairList_stairList (ws : List ℕ) : unstairList (stairList ws) = ws := by
  induction ws <;> simp [stairList, unstairList, length_stairList, *]

private lemma stairList_pairwise_gt {ws : List ℕ} (hws : ws.SortedGE) :
    (stairList ws).Pairwise (· > ·) := by
  induction ws with
  | nil => simp [stairList]
  | cons w ws ih =>
    have htail : ws.SortedGE := hws.pairwise.tail.sortedGE
    rw [stairList, List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, ih htail⟩
    cases ws with
    | nil => simp [stairList] at hx
    | cons w₂ ws₂ =>
      have hw : w₂ ≤ w := hws.pairwise.rel_head_tail List.mem_cons_self
      rw [stairList, List.mem_cons] at hx
      rcases hx with rfl | hx₂
      · simp; omega
      · have hgt : x < w₂ + ws₂.length := (List.pairwise_cons.mp (ih htail)).1 x hx₂; simp; omega

private lemma head_ge_length_of_pairwise_gt :
    ∀ {a : ℕ} {l : List ℕ}, (a :: l).Pairwise (· > ·) → l.length ≤ a
  | _, [], _ => Nat.zero_le _
  | _, b :: l, h => by
    have hab : b < _ := (List.pairwise_cons.mp h).1 b List.mem_cons_self
    have hbl : l.length ≤ b := head_ge_length_of_pairwise_gt (List.pairwise_cons.mp h).2
    simp; omega

private lemma stairList_unstairList {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    stairList (unstairList l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hle : l.length ≤ a := head_ge_length_of_pairwise_gt hl
    simp only [unstairList, stairList, length_unstairList, ih (List.pairwise_cons.mp hl).2,
      List.cons.injEq, and_true]; omega

private lemma unstairList_sortedGE {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    (unstairList l).SortedGE := by
  refine List.Pairwise.sortedGE ?_
  induction l with
  | nil => simp [unstairList]
  | cons a l ih =>
    have ih_tail := ih (List.pairwise_cons.mp hl).2
    rw [unstairList, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, ih_tail⟩
    cases l with
    | nil => simp [unstairList] at hy
    | cons b l₂ =>
      have hab : b < a := (List.pairwise_cons.mp hl).1 b List.mem_cons_self
      rw [unstairList] at ih_tail hy; rw [List.pairwise_cons] at ih_tail
      rcases List.mem_cons.mp hy with rfl | hy₂
      · simp; omega
      · have hyb : y ≤ b - l₂.length := ih_tail.1 y hy₂; simp; omega

private lemma two_mul_choose_two (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k =>
      have hsub : (k + 1 + (k + 1) - 1) = 2 * k + 1 := by omega
      rw [hsub]; exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  · simp only [Nat.add_sub_cancel]; exact ⟨(2 * k + 1) * k, by ring⟩

private lemma sum_stairList (ws : List ℕ) :
    (stairList ws).sum = ws.sum + ws.length * (ws.length - 1) / 2 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [stairList, List.sum_cons, List.length_cons, ih, Nat.add_sub_cancel]
    set m := ws.length
    have h1 := two_mul_choose_two m
    have h2 := two_mul_choose_two (m + 1); simp only [Nat.add_sub_cancel] at h2
    have hmul : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
    omega

private def padRows (d : ℕ) (Y : YoungDiagram) : List ℕ := (List.range d).map Y.rowLen

private lemma length_padRows (d : ℕ) (Y : YoungDiagram) : (padRows d Y).length = d := by
  simp [padRows]

private lemma sortedGE_padRows (d : ℕ) (Y : YoungDiagram) : (padRows d Y).SortedGE :=
  (List.pairwise_le_range.map _ Y.rowLen_anti).sortedGE

private lemma sum_list_range_eq_finset (f : ℕ → ℕ) (d : ℕ) :
    ((List.range d).map f).sum = ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma sum_padRows {d : ℕ} {Y : YoungDiagram} (hY : Y.colLen 0 ≤ d) :
    (padRows d Y).sum = Y.card := by
  rw [padRows, sum_list_range_eq_finset, ← Y.card_eq_sum_range_rowLen hY]

private lemma colLen_ofRowLens_le (ws : List ℕ) (hw : ws.SortedGE) :
    (YoungDiagram.ofRowLens ws hw).colLen 0 ≤ ws.length := by
  by_contra! hlt
  have hmem := (YoungDiagram.mem_ofRowLens).mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
  exact lt_irrefl ws.length hmem.1

private lemma padRows_ofRowLens (ws : List ℕ) (hw : ws.SortedGE) :
    padRows ws.length (YoungDiagram.ofRowLens ws hw) = ws := by
  refine List.ext_get (by simp [padRows]) fun i h₁ h₂ ↦ ?_
  simp only [padRows, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  exact YoungDiagram.rowLen_ofRowLens ⟨i, h₂⟩

private lemma ofRowLens_padRows {d : ℕ} {Y : YoungDiagram} (hY : Y.colLen 0 ≤ d) :
    YoungDiagram.ofRowLens (padRows d Y) (sortedGE_padRows d Y) = Y := by
  apply YoungDiagram.rowLen_injective; ext i
  by_cases hi : i < d
  · have hi' : i < (padRows d Y).length := by simpa [padRows] using hi
    simpa [padRows] using YoungDiagram.rowLen_ofRowLens (w := padRows d Y)
      (hw := sortedGE_padRows d Y) ⟨i, hi'⟩
  · have hge : d ≤ i := Nat.le_of_not_lt hi
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
        ((colLen_ofRowLens_le _ _).trans (by simp [padRows, hge])),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hY.trans hge)]

private lemma pairwise_gt_of_ge_and_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → l.Nodup → l.Pairwise (· > ·)
  | [], _, _ => List.Pairwise.nil
  | a :: l, hge, hnd => by
    rw [List.pairwise_cons] at hge ⊢; rw [List.nodup_cons] at hnd
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hge.1 b hb) fun (h : b = a) ↦ hnd.1 (h ▸ hb),
      pairwise_gt_of_ge_and_nodup hge.2 hnd.2⟩

private def staircaseEquiv (d : ℕ) :
    {A : Finset ℕ // #A = d} ≃ {Y : YoungDiagram // Y.colLen 0 ≤ d} where
  toFun A :=
    let l := A.1.val.sort (· ≥ ·)
    have hgt : l.Pairwise (· > ·) :=
      pairwise_gt_of_ge_and_nodup (Multiset.pairwise_sort A.1.val (· ≥ ·))
        (Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact A.1.nodup))
    ⟨YoungDiagram.ofRowLens (unstairList l) (unstairList_sortedGE hgt),
      (colLen_ofRowLens_le _ _).trans_eq
        ((length_unstairList l).trans ((Multiset.length_sort (· ≥ ·)).trans A.2))⟩
  invFun Y :=
    let l := stairList (padRows d Y.1)
    have hgt : l.Pairwise (· > ·) := stairList_pairwise_gt (sortedGE_padRows d Y.1)
    ⟨⟨l, hgt.imp fun h ↦ h.ne'⟩, by change l.length = d; rw [length_stairList, length_padRows]⟩
  left_inv A := by
    apply Subtype.ext; ext x
    set l := A.1.val.sort (· ≥ ·)
    have hgt : l.Pairwise (· > ·) :=
      pairwise_gt_of_ge_and_nodup (Multiset.pairwise_sort A.1.val (· ≥ ·))
        (Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact A.1.nodup))
    have hlen : (unstairList l).length = d :=
      (length_unstairList l).trans ((Multiset.length_sort (· ≥ ·)).trans A.2)
    change x ∈
        (stairList (padRows d (YoungDiagram.ofRowLens (unstairList l) (unstairList_sortedGE hgt))) :
          Multiset ℕ) ↔ x ∈ A.1.val
    have hpad : padRows d (YoungDiagram.ofRowLens (unstairList l) (unstairList_sortedGE hgt)) =
        unstairList l := by
      have h1 := padRows_ofRowLens (unstairList l) (unstairList_sortedGE hgt); rwa [hlen] at h1
    rw [hpad, stairList_unstairList hgt, Multiset.sort_eq]
  right_inv Y := by
    apply Subtype.ext
    set l := stairList (padRows d Y.1)
    have hgt : l.Pairwise (· > ·) := stairList_pairwise_gt (sortedGE_padRows d Y.1)
    have hsort : (l : Multiset ℕ).sort (· ≥ ·) = l := by
      rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (hgt.imp fun h ↦ h.le)
    dsimp only
    have heq_list : unstairList ((l : Multiset ℕ).sort (· ≥ ·)) = padRows d Y.1 := by
      rw [hsort, unstairList_stairList]
    have hY_eq : ∀ (u : List ℕ) (hu : u.SortedGE), u = padRows d Y.1 →
        YoungDiagram.ofRowLens u hu = Y.1 := by rintro _ hu rfl; exact ofRowLens_padRows Y.2
    exact hY_eq _ _ heq_list

private lemma sum_eq_card_staircaseEquiv {d : ℕ} (A : {A : Finset ℕ // #A = d}) :
    ∑ x ∈ A.1, x = (staircaseEquiv d A).1.card + d * (d - 1) / 2 := by
  let Y := staircaseEquiv d A
  have hA : A = (staircaseEquiv d).symm Y := ((staircaseEquiv d).symm_apply_apply A).symm
  have hsum : ∑ x ∈ A.1, x = (stairList (padRows d Y.1)).sum := by
    rw [hA, Finset.sum_eq_multiset_sum]
    change (Multiset.map id (stairList (padRows d Y.1) : Multiset ℕ)).sum = _
    rw [Multiset.map_id, Multiset.sum_coe]
  rw [hsum, sum_stairList, sum_padRows Y.2, length_padRows]

private lemma fst_lt_of_colLen_zero_le {Y : YoungDiagram} {r : ℕ}
    (hY : Y.colLen 0 ≤ r) {c : ℕ × ℕ} (hc : c ∈ Y) : c.1 < r :=
  (Y.lt_colLen_zero_of_mem hc).trans_le hY

private lemma snd_lt_of_rowLen_zero_le' {Y : YoungDiagram} {s : ℕ}
    (hY : Y.rowLen 0 ≤ s) {c : ℕ × ℕ} (hc : c ∈ Y) : c.2 < s :=
  (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le ((Y.rowLen_anti 0 c.1 (Nat.zero_le _)).trans hY)

private def ofRectDecomp (r s : ℕ) (Y₁ Y₂ : YoungDiagram)
    (h₁ : Y₁.colLen 0 ≤ r) (h₂ : Y₂.rowLen 0 ≤ s) : YoungDiagram where
  cells :=
    Finset.range r ×ˢ Finset.range s ∪
      Y₁.cells.map ⟨fun c ↦ (c.1, s + c.2), fun _ _ h ↦
        Prod.ext (Prod.mk.inj h).1 (Nat.add_left_cancel (Prod.mk.inj h).2)⟩ ∪
      Y₂.cells.map ⟨fun c ↦ (r + c.1, c.2), fun _ _ h ↦
        Prod.ext (Nat.add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  isLowerSet := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr : r₂ ≤ r₁, hc : c₂ ≤ c₁⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_map, YoungDiagram.mem_cells] at hmem ⊢
    rcases hmem with ((⟨hr₁, hc₁⟩ | ⟨⟨i, j⟩, hij, hrc⟩) | ⟨⟨i, j⟩, hij, hrc⟩)
    · left; left; exact ⟨by omega, by omega⟩
    · change (i, s + j) = (r₁, c₁) at hrc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      have hi : i < r := fst_lt_of_colLen_zero_le h₁ hij
      rcases lt_or_ge c₂ s with hc₂ | hc₂
      · left; left; exact ⟨by omega, hc₂⟩
      · left; right; refine ⟨(r₂, c₂ - s), Y₁.up_left_mem hr (by omega) hij, ?_⟩
        change (r₂, s + (c₂ - s)) = (r₂, c₂); exact Prod.ext rfl (by dsimp; omega)
    · change (r + i, j) = (r₁, c₁) at hrc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      have hj : j < s := snd_lt_of_rowLen_zero_le' h₂ hij
      rcases lt_or_ge r₂ r with hr₂ | hr₂
      · left; left; exact ⟨hr₂, by omega⟩
      · right; refine ⟨(r₂ - r, c₂), Y₂.up_left_mem (by omega) hc hij, ?_⟩
        change (r + (r₂ - r), c₂) = (r₂, c₂); exact Prod.ext (by dsimp; omega) rfl

private lemma ofRectDecomp_cells (r s : ℕ) (Y₁ Y₂ : YoungDiagram)
    (h₁ : Y₁.colLen 0 ≤ r) (h₂ : Y₂.rowLen 0 ≤ s) :
    (ofRectDecomp r s Y₁ Y₂ h₁ h₂).cells =
      Finset.range r ×ˢ Finset.range s ∪
        Y₁.cells.map ⟨fun c ↦ (c.1, s + c.2), fun _ _ h ↦
          Prod.ext (Prod.mk.inj h).1 (Nat.add_left_cancel (Prod.mk.inj h).2)⟩ ∪
        Y₂.cells.map ⟨fun c ↦ (r + c.1, c.2), fun _ _ h ↦
          Prod.ext (Nat.add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩ := rfl

private lemma mem_ofRectDecomp {r s : ℕ} {Y₁ Y₂ : YoungDiagram}
    {h₁ : Y₁.colLen 0 ≤ r} {h₂ : Y₂.rowLen 0 ≤ s} {c : ℕ × ℕ} :
    c ∈ ofRectDecomp r s Y₁ Y₂ h₁ h₂ ↔
      (c.1 < r ∧ c.2 < s) ∨ (s ≤ c.2 ∧ (c.1, c.2 - s) ∈ Y₁) ∨ (r ≤ c.1 ∧ (c.1 - r, c.2) ∈ Y₂) := by
  rw [← YoungDiagram.mem_cells, ofRectDecomp_cells]
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map,
    YoungDiagram.mem_cells]
  constructor
  · rintro ((h | ⟨⟨i, j⟩, hij, hrc⟩) | ⟨⟨i, j⟩, hij, hrc⟩)
    · exact Or.inl h
    · change (i, s + j) = c at hrc; subst hrc; exact Or.inr (Or.inl ⟨by omega, by simpa using hij⟩)
    · change (r + i, j) = c at hrc; subst hrc; exact Or.inr (Or.inr ⟨by omega, by simpa using hij⟩)
  · rintro (h | ⟨hc₂, hY₁⟩ | ⟨hc₁, hY₂⟩)
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ⟨(c.1, c.2 - s), hY₁, ?_⟩)
      change (c.1, s + (c.2 - s)) = c; exact Prod.ext rfl (by dsimp; omega)
    · refine Or.inr ⟨(c.1 - r, c.2), hY₂, ?_⟩
      change (r + (c.1 - r), c.2) = c; exact Prod.ext (by dsimp; omega) rfl

private lemma card_ofRectDecomp (r s : ℕ) (Y₁ Y₂ : YoungDiagram)
    (h₁ : Y₁.colLen 0 ≤ r) (h₂ : Y₂.rowLen 0 ≤ s) :
    (ofRectDecomp r s Y₁ Y₂ h₁ h₂).card = r * s + Y₁.card + Y₂.card := by
  let embR : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun c ↦ (c.1, s + c.2), fun _ _ h ↦
      Prod.ext (Prod.mk.inj h).1 (Nat.add_left_cancel (Prod.mk.inj h).2)⟩
  let embB : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun c ↦ (r + c.1, c.2), fun _ _ h ↦
      Prod.ext (Nat.add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  change #(Finset.range r ×ˢ Finset.range s ∪ Y₁.cells.map embR ∪ Y₂.cells.map embB) =
    r * s + Y₁.card + Y₂.card
  have hdisj1 : Disjoint (Finset.range r ×ˢ Finset.range s) (Y₁.cells.map embR) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ hab hmap
    simp only [Finset.mem_product, Finset.mem_range] at hab
    obtain ⟨⟨i, j⟩, _, hrc⟩ := Finset.mem_map.mp hmap
    change (i, s + j) = (a, b) at hrc; have hb := (Prod.mk.inj hrc).2; omega
  have hdisj2 : Disjoint (Finset.range r ×ˢ Finset.range s ∪ Y₁.cells.map embR)
      (Y₂.cells.map embB) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    obtain ⟨⟨i, j⟩, _, hrc⟩ := Finset.mem_map.mp h2
    change (r + i, j) = (a, b) at hrc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      YoungDiagram.mem_cells, embR] at h1
    rcases h1 with ⟨hr, _⟩ | ⟨⟨i', j'⟩, hij', hrc'⟩
    · omega
    · change (i', s + j') = (r + i, j) at hrc'
      have hi' := fst_lt_of_colLen_zero_le h₁ hij'; have heq := (Prod.mk.inj hrc').1; omega
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_map, Finset.card_map]

private lemma notMem_corner_ofRectDecomp (r s : ℕ) (Y₁ Y₂ : YoungDiagram)
    (h₁ : Y₁.colLen 0 ≤ r) (h₂ : Y₂.rowLen 0 ≤ s) :
    (r, s) ∉ ofRectDecomp r s Y₁ Y₂ h₁ h₂ := by
  rw [mem_ofRectDecomp]
  rintro (⟨hr, _⟩ | ⟨_, hY₁⟩ | ⟨_, hY₂⟩)
  · exact lt_irrefl r hr
  · exact lt_irrefl r (fst_lt_of_colLen_zero_le h₁ hY₁)
  · exact lt_irrefl s (snd_lt_of_rowLen_zero_le' h₂ hY₂)

private def shiftedDurfee (k : ℤ) (μ : YoungDiagram) : ℕ :=
  #((Finset.range (μ.card + 1)).filter fun m ↦ (m + k.toNat, m + (-k).toNat) ∈ μ)

private lemma lt_card_succ_of_shifted_mem {k : ℤ} {μ : YoungDiagram} {m : ℕ}
    (hm : (m + k.toNat, m + (-k).toNat) ∈ μ) : m < μ.card + 1 := by
  have hsub : (Finset.range (m + 1)).map
      ⟨fun j ↦ (j + k.toNat, j + (-k).toNat), fun _ _ h ↦ Nat.add_right_cancel (Prod.mk.inj h).1⟩ ⊆
      μ.cells := fun c hc ↦ by
    simp only [Finset.mem_map, Finset.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc; exact μ.up_left_mem (by omega) (by omega) hm
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_map, Finset.card_range] at hcard
  change m < #μ.cells + 1; omega

private lemma lt_shiftedDurfee_iff {k : ℤ} {μ : YoungDiagram} {m : ℕ} :
    m < shiftedDurfee k μ ↔ (m + k.toNat, m + (-k).toNat) ∈ μ := by
  set S := (Finset.range (μ.card + 1)).filter fun j ↦ (j + k.toNat, j + (-k).toNat) ∈ μ
  have hdown : ∀ i ∈ S, ∀ j < i, j ∈ S := fun i hi j hji ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, μ.up_left_mem (by omega) (by omega) hi.2⟩
  have hS_eq : S = Finset.range #S := by
    by_cases hsub : Finset.range #S ⊆ S
    · exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
    · exfalso; rw [Finset.subset_iff] at hsub; push Not at hsub
      obtain ⟨j, hj_lt, hj_not⟩ := hsub; rw [Finset.mem_range] at hj_lt
      have hS_sub : S ⊆ Finset.range j := fun i hi ↦ Finset.mem_range.mpr (by
        by_contra! hji
        exact hj_not ((eq_or_lt_of_le hji).elim (fun h ↦ h ▸ hi) (hdown i hi j)))
      have hcard := Finset.card_le_card hS_sub; rw [Finset.card_range] at hcard; omega
  change m < #S ↔ _; rw [← Finset.mem_range, ← hS_eq, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_range.mpr (lt_card_succ_of_shifted_mem h), h⟩⟩

private lemma shiftedDurfee_rect_props (k : ℤ) (μ : YoungDiagram) :
    let r := shiftedDurfee k μ + k.toNat
    let s := shiftedDurfee k μ + (-k).toNat
    (r : ℤ) - (s : ℤ) = k ∧ (∀ i < r, ∀ j < s, (i, j) ∈ μ) ∧ (r, s) ∉ μ := by
  set t := shiftedDurfee k μ
  refine ⟨by omega, fun i hi j hj ↦ ?_, fun hmem ↦ lt_irrefl t (lt_shiftedDurfee_iff.mpr hmem)⟩
  rcases (by omega : k.toNat = 0 ∨ (-k).toNat = 0) with hp0 | hq0
  · have hmem : (t - 1 + k.toNat, t - 1 + (-k).toNat) ∈ μ := lt_shiftedDurfee_iff.mp (by omega)
    exact μ.up_left_mem (by omega) (by omega) hmem
  · have hmem : (t - 1 + k.toNat, t - 1 + (-k).toNat) ∈ μ := lt_shiftedDurfee_iff.mp (by omega)
    exact μ.up_left_mem (by omega) (by omega) hmem

private lemma shiftedDurfee_eq_min_of_rect {k : ℤ} {μ : YoungDiagram} {r s : ℕ}
    (hdiff : (r : ℤ) - (s : ℤ) = k) (hsub : ∀ i < r, ∀ j < s, (i, j) ∈ μ)
    (hnot : (r, s) ∉ μ) :
    shiftedDurfee k μ = min r s ∧
      shiftedDurfee k μ + k.toNat = r ∧ shiftedDurfee k μ + (-k).toNat = s := by
  have hr : min r s + k.toNat = r := by omega
  have hs : min r s + (-k).toNat = s := by omega
  have ht : shiftedDurfee k μ = min r s := by
    refine le_antisymm ?_ ?_
    · rw [← not_lt, lt_shiftedDurfee_iff, hr, hs]; exact hnot
    · by_contra! hlt
      have hmem : (shiftedDurfee k μ + k.toNat, shiftedDurfee k μ + (-k).toNat) ∈ μ :=
        hsub _ (by omega) _ (by omega)
      exact lt_irrefl _ (lt_shiftedDurfee_iff.mpr hmem)
  exact ⟨ht, ht ▸ hr, ht ▸ hs⟩

private def rectRightArm (r s : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range r ×ˢ Finset.range μ.card).filter fun c ↦ (c.1, s + c.2) ∈ μ
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem hi (by omega) hc.2⟩

private lemma mem_rectRightArm_of_notMem {r s : ℕ} {μ : YoungDiagram} (hnot : (r, s) ∉ μ)
    {c : ℕ × ℕ} : c ∈ rectRightArm r s μ ↔ (c.1, s + c.2) ∈ μ := by
  rw [← YoungDiagram.mem_cells]
  simp only [rectRightArm, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra! hge; exact hnot (μ.up_left_mem hge (by omega) h)
  · have hrow : #(μ.row c.1) ≤ μ.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [← μ.rowLen_eq_card] at hrow
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp h; omega

private lemma colLen_rectRightArm_le (r s : ℕ) (μ : YoungDiagram) :
    (rectRightArm r s μ).colLen 0 ≤ r := by
  by_contra! hlt
  have hmem : (r, 0) ∈ rectRightArm r s μ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  rw [← YoungDiagram.mem_cells] at hmem; simp [rectRightArm] at hmem

private def rectBottomLeg (r s : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range μ.card ×ˢ Finset.range s).filter fun c ↦ (r + c.1, c.2) ∈ μ
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem (by omega) hj hc.2⟩

private lemma mem_rectBottomLeg_of_notMem {r s : ℕ} {μ : YoungDiagram} (hnot : (r, s) ∉ μ)
    {c : ℕ × ℕ} : c ∈ rectBottomLeg r s μ ↔ (r + c.1, c.2) ∈ μ := by
  rw [← YoungDiagram.mem_cells]
  simp only [rectBottomLeg, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have hcol : #(μ.col c.2) ≤ μ.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [← μ.colLen_eq_card] at hcol
    have hi := YoungDiagram.mem_iff_lt_colLen.mp h; omega
  · by_contra! hge; exact hnot (μ.up_left_mem (by omega) hge h)

private lemma rowLen_rectBottomLeg_le (r s : ℕ) (μ : YoungDiagram) :
    (rectBottomLeg r s μ).rowLen 0 ≤ s := by
  by_contra! hlt
  have hmem : (0, s) ∈ rectBottomLeg r s μ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
  rw [← YoungDiagram.mem_cells] at hmem; simp [rectBottomLeg] at hmem

private lemma rectRightArm_ofRectDecomp (r s : ℕ) (Y₁ Y₂ : YoungDiagram)
    (h₁ : Y₁.colLen 0 ≤ r) (h₂ : Y₂.rowLen 0 ≤ s) :
    rectRightArm r s (ofRectDecomp r s Y₁ Y₂ h₁ h₂) = Y₁ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    mem_rectRightArm_of_notMem (notMem_corner_ofRectDecomp r s Y₁ Y₂ h₁ h₂), mem_ofRectDecomp]
  dsimp only
  refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨by omega, by simpa using h⟩)⟩
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · simpa using h
  · exfalso; have hlt := snd_lt_of_rowLen_zero_le' h₂ h; dsimp at hlt; omega

private lemma rectBottomLeg_ofRectDecomp (r s : ℕ) (Y₁ Y₂ : YoungDiagram)
    (h₁ : Y₁.colLen 0 ≤ r) (h₂ : Y₂.rowLen 0 ≤ s) :
    rectBottomLeg r s (ofRectDecomp r s Y₁ Y₂ h₁ h₂) = Y₂ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    mem_rectBottomLeg_of_notMem (notMem_corner_ofRectDecomp r s Y₁ Y₂ h₁ h₂), mem_ofRectDecomp]
  dsimp only
  refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨by omega, by simpa using h⟩)⟩
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · exfalso; have hlt := fst_lt_of_colLen_zero_le h₁ h; dsimp at hlt; omega
  · simpa using h

private lemma ofRectDecomp_rect {r s : ℕ} {μ : YoungDiagram}
    (hsub : ∀ i < r, ∀ j < s, (i, j) ∈ μ) (hnot : (r, s) ∉ μ) :
    ofRectDecomp r s (rectRightArm r s μ) (rectBottomLeg r s μ)
      (colLen_rectRightArm_le r s μ) (rowLen_rectBottomLeg_le r s μ) = μ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_ofRectDecomp,
    mem_rectRightArm_of_notMem hnot, mem_rectBottomLeg_of_notMem hnot]
  dsimp only
  constructor
  · rintro (⟨hi, hj⟩ | ⟨hj, hmem⟩ | ⟨hi, hmem⟩)
    · exact hsub i hi j hj
    · simpa [Nat.add_sub_of_le hj] using hmem
    · simpa [Nat.add_sub_of_le hi] using hmem
  · intro hij
    rcases lt_or_ge i r with hi | hi
    · rcases lt_or_ge j s with hj | hj
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr (Or.inl ⟨hj, by simpa [Nat.add_sub_of_le hj] using hij⟩)
    · rcases lt_or_ge j s with hj | hj
      · exact Or.inr (Or.inr ⟨hi, by simpa [Nat.add_sub_of_le hi] using hij⟩)
      · exact absurd (μ.up_left_mem hi hj hij) hnot

/-! ### 3. Wright Bijection $\xi_{6,1} : \mathcal{Q}_{6,1}(n) \simeq \mathcal{W}_{6,1}(n)$ -/

private def embMod1 : ℕ ↪ ℕ := ⟨fun a ↦ 6 * a + 1, fun _ _ h ↦ by dsimp at h; omega⟩

private def embMod5 : ℕ ↪ ℕ := ⟨fun b ↦ 6 * b + 5, fun _ _ h ↦ by dsimp at h; omega⟩

@[simp] private lemma embMod1_apply (a : ℕ) : embMod1 a = 6 * a + 1 := rfl

@[simp] private lemma embMod5_apply (b : ℕ) : embMod5 b = 6 * b + 5 := rfl

private def buildQ61Finset (A B : Finset ℕ) : Finset ℕ := A.map embMod1 ∪ B.map embMod5

private def quotSet (rem : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.filter (· % 6 = rem)).image (· / 6)

private lemma disjoint_map_mod1_mod5 (A B : Finset ℕ) :
    Disjoint (A.map embMod1) (B.map embMod5) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx5
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1
  obtain ⟨b, _, hxb⟩ := Finset.mem_map.mp hx5
  simp only [embMod1_apply, embMod5_apply] at hxb; omega

private lemma sum_buildQ61Finset (A B : Finset ℕ) :
    (buildQ61Finset A B).val.sum = 6 * ((∑ a ∈ A, a) + ∑ b ∈ B, b) + #A + 5 * #B := by
  have hval : ∀ t : Finset ℕ, t.val.sum = ∑ x ∈ t, x := fun t ↦ by
    rw [Finset.sum_eq_multiset_sum]; change t.val.sum = (t.val.map id).sum; rw [Multiset.map_id]
  rw [hval, buildQ61Finset, Finset.sum_union (disjoint_map_mod1_mod5 A B), Finset.sum_map,
    Finset.sum_map]
  simp only [embMod1_apply, embMod5_apply, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma quotSet_one_buildQ61Finset (A B : Finset ℕ) :
    quotSet 1 (buildQ61Finset A B) = A := by
  ext a
  simp only [quotSet, buildQ61Finset, Finset.mem_image, Finset.mem_filter, Finset.mem_union,
    Finset.mem_map, embMod1_apply, embMod5_apply]
  constructor
  · rintro ⟨x, ⟨⟨a', ha', rfl⟩ | ⟨b', _, rfl⟩, hx1⟩, rfl⟩
    · convert ha' using 1; omega
    · omega
  · intro ha; exact ⟨6 * a + 1, ⟨Or.inl ⟨a, ha, rfl⟩, by omega⟩, by omega⟩

private lemma quotSet_five_buildQ61Finset (A B : Finset ℕ) :
    quotSet 5 (buildQ61Finset A B) = B := by
  ext b
  simp only [quotSet, buildQ61Finset, Finset.mem_image, Finset.mem_filter, Finset.mem_union,
    Finset.mem_map, embMod1_apply, embMod5_apply]
  constructor
  · rintro ⟨x, ⟨⟨a', _, rfl⟩ | ⟨b', hb', rfl⟩, hx5⟩, rfl⟩
    · omega
    · convert hb' using 1; omega
  · intro hb; exact ⟨6 * b + 5, ⟨Or.inr ⟨b, hb, rfl⟩, by omega⟩, by omega⟩

private lemma buildQ61Finset_quotSet {S : Finset ℕ} (hS : ∀ x ∈ S, IsQ61Part x) :
    buildQ61Finset (quotSet 1 S) (quotSet 5 S) = S := by
  ext x
  simp only [buildQ61Finset, quotSet, Finset.mem_union, Finset.mem_map, Finset.mem_image,
    Finset.mem_filter, embMod1_apply, embMod5_apply]
  constructor
  · rintro (⟨a, ⟨y, ⟨hyS, hy1⟩, rfl⟩, rfl⟩ | ⟨b, ⟨y, ⟨hyS, hy5⟩, rfl⟩, rfl⟩) <;>
      convert hyS <;> omega
  · intro hxS
    rcases (isQ61Part_def x).mp (hS x hxS) with h1 | h5
    · exact Or.inl ⟨x / 6, ⟨x, ⟨hxS, h1⟩, rfl⟩, by omega⟩
    · exact Or.inr ⟨x / 6, ⟨x, ⟨hxS, h5⟩, rfl⟩, by omega⟩

private lemma wright_weight_identity (r s u v : ℕ) :
    ((6 * ((u + r * (r - 1) / 2) + (v + s * (s - 1) / 2)) + r + 5 * s : ℕ) : ℤ) -
      ((r : ℤ) - (s : ℤ)) * (3 * ((r : ℤ) - (s : ℤ)) - 2) =
      6 * ((r * s + u + v : ℕ) : ℤ) := by
  set cR : ℤ := ((r * (r - 1) / 2 : ℕ) : ℤ)
  set cS : ℤ := ((s * (s - 1) / 2 : ℕ) : ℤ)
  have hr : 2 * cR = (r : ℤ) * ((r : ℤ) - 1) := by
    have hm : 2 * cR = ((r * (r - 1) : ℕ) : ℤ) := by
      have hnat : 2 * (r * (r - 1) / 2) = r * (r - 1) := two_mul_choose_two r
      simpa [cR] using congrArg (Int.ofNat ·) hnat
    rw [hm]
    cases r with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  have hs : 2 * cS = (s : ℤ) * ((s : ℤ) - 1) := by
    have hm : 2 * cS = ((s * (s - 1) : ℕ) : ℤ) := by
      have hnat : 2 * (s * (s - 1) / 2) = s * (s - 1) := two_mul_choose_two s
      simpa [cS] using congrArg (Int.ofNat ·) hnat
    rw [hm]
    cases s with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  have hlhs : ((6 * ((u + r * (r - 1) / 2) + (v + s * (s - 1) / 2)) + r + 5 * s : ℕ) : ℤ) =
      6 * ((u : ℤ) + cR + ((v : ℤ) + cS)) + (r : ℤ) + 5 * (s : ℤ) := by
    simp [cR, cS]
  have hrhs : 6 * ((r * s + u + v : ℕ) : ℤ) = 6 * ((r : ℤ) * (s : ℤ) + (u : ℤ) + (v : ℤ)) := by
    push_cast; rfl
  rw [hlhs, hrhs]
  have hid : 3 * ((r : ℤ) * ((r : ℤ) - 1)) + 3 * ((s : ℤ) * ((s : ℤ) - 1)) + (r : ℤ) +
      5 * (s : ℤ) - ((r : ℤ) - (s : ℤ)) * (3 * ((r : ℤ) - (s : ℤ)) - 2) =
      6 * ((r : ℤ) * (s : ℤ)) := by ring
  linarith

private lemma ofPartition_eq_of_parts_eq {m₁ m₂ : ℕ} (p₁ : m₁.Partition) (p₂ : m₂.Partition)
    (h : p₁.parts = p₂.parts) : YoungDiagram.ofPartition p₁ = YoungDiagram.ofPartition p₂ := by
  apply YoungDiagram.rowLen_injective
  ext i
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, h]

private def xi61ForwardDiag (S : Finset ℕ) : YoungDiagram :=
  let A := quotSet 1 S
  let B := quotSet 5 S
  let Y₁ := staircaseEquiv #A ⟨A, rfl⟩
  let Y₂' := staircaseEquiv #B ⟨B, rfl⟩
  ofRectDecomp #A #B Y₁.1 Y₂'.1.transpose Y₁.2 (by simpa using Y₂'.2)

private lemma xi61ForwardDiag_eq (S : Finset ℕ) :
    xi61ForwardDiag S =
      ofRectDecomp #(quotSet 1 S) #(quotSet 5 S)
        (staircaseEquiv #(quotSet 1 S) ⟨quotSet 1 S, rfl⟩).1
        (staircaseEquiv #(quotSet 5 S) ⟨quotSet 5 S, rfl⟩).1.transpose
        (staircaseEquiv #(quotSet 1 S) ⟨quotSet 1 S, rfl⟩).2
        (by simpa using (staircaseEquiv #(quotSet 5 S) ⟨quotSet 5 S, rfl⟩).2) := rfl

private def xi61Forward {n : ℕ} (α : {p : n.Partition // p ∈ q61Partitions n}) : W61Index n :=
  let S := α.1.parts.toFinset
  let A := quotSet 1 S
  let B := quotSet 5 S
  let k : ℤ := (#A : ℤ) - (#B : ℤ)
  let μ₀ := xi61ForwardDiag S
  have hdiff : (n : ℤ) - k * (3 * k - 2) = 6 * (μ₀.card : ℤ) := by
    obtain ⟨hnodup, hq61⟩ := mem_q61Partitions.mp α.2
    let Y₁ := staircaseEquiv #A ⟨A, rfl⟩
    let Y₂' := staircaseEquiv #B ⟨B, rfl⟩
    have hS_eq : buildQ61Finset A B = S :=
      buildQ61Finset_quotSet fun x hx ↦ hq61 x (Multiset.mem_toFinset.mp hx)
    have hn_eq : n = 6 * ((Y₁.1.card + #A * (#A - 1) / 2) + (Y₂'.1.card + #B * (#B - 1) / 2)) +
        #A + 5 * #B := by
      calc
        n = α.1.parts.sum := α.1.parts_sum.symm
        _ = S.val.sum := by rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
        _ = (buildQ61Finset A B).val.sum := by rw [hS_eq]
        _ = 6 * ((∑ a ∈ A, a) + ∑ b ∈ B, b) + #A + 5 * #B := sum_buildQ61Finset A B
        _ = _ := by rw [sum_eq_card_staircaseEquiv ⟨A, rfl⟩, sum_eq_card_staircaseEquiv ⟨B, rfl⟩]
    have hcard : μ₀.card = #A * #B + Y₁.1.card + Y₂'.1.card := by
      rw [show μ₀ = xi61ForwardDiag S from rfl, xi61ForwardDiag_eq, card_ofRectDecomp,
        YoungDiagram.card_transpose]
    rw [hn_eq, hcard]
    exact wright_weight_identity #A #B Y₁.1.card Y₂'.1.card
  have hk : k * (3 * k - 2) ≤ (n : ℤ) := by omega
  have hm : 6 * μ₀.card = ((n : ℤ) - k * (3 * k - 2)).toNat := by omega
  ⟨⟨k, hk⟩, ⟨copyPartition (scalePartition 6 (by decide) (μ₀.toPartition rfl)) hm,
    mem_sixMultiplePartitions.mpr fun _ ha ↦ dvd_of_mem_scalePartition_parts (by decide) ha⟩⟩

private def xi61InverseFinsetAux (k : ℤ) (μ₀ : YoungDiagram) : Finset ℕ :=
  let t := shiftedDurfee k μ₀
  let r := t + k.toNat
  let s := t + (-k).toNat
  let A := (staircaseEquiv r).symm ⟨rectRightArm r s μ₀, colLen_rectRightArm_le r s μ₀⟩
  let B := (staircaseEquiv s).symm
    ⟨(rectBottomLeg r s μ₀).transpose, by simpa using rowLen_rectBottomLeg_le r s μ₀⟩
  buildQ61Finset A.1 B.1

private def xi61InverseFinset {n : ℕ} (w : W61Index n) : Finset ℕ :=
  xi61InverseFinsetAux w.1.k
    (YoungDiagram.ofPartition (divPartition 6 (by decide) w.2.1
      (mem_sixMultiplePartitions.mp w.2.2)))

private def xi61Inverse {n : ℕ} (w : W61Index n) : {p : n.Partition // p ∈ q61Partitions n} :=
  let S := xi61InverseFinset w
  have hS_sum : S.val.sum = n := by
    let k := w.1.k
    let hk := w.1.hk
    let m := ((n : ℤ) - k * (3 * k - 2)).toNat
    let μ := w.2.1
    have hμ := mem_sixMultiplePartitions.mp w.2.2
    have hm_mul : 6 * (m / 6) = m :=
      Nat.mul_div_cancel' ⟨_, ((mul_multiset_sum_map_div μ.parts hμ).trans μ.parts_sum).symm⟩
    let p₀ := divPartition 6 (by decide) μ hμ
    let μ₀ := YoungDiagram.ofPartition p₀
    let t := shiftedDurfee k μ₀
    let r := t + k.toNat
    let s := t + (-k).toNat
    obtain ⟨hrsk, hsub, hnot⟩ := shiftedDurfee_rect_props k μ₀
    let Y₁ := rectRightArm r s μ₀
    let Y₂ := rectBottomLeg r s μ₀
    let A := (staircaseEquiv r).symm ⟨Y₁, colLen_rectRightArm_le r s μ₀⟩
    let B := (staircaseEquiv s).symm ⟨Y₂.transpose, by simpa using rowLen_rectBottomLeg_le r s μ₀⟩
    have hμ₀_eq : ofRectDecomp r s Y₁ Y₂ (colLen_rectRightArm_le r s μ₀)
        (rowLen_rectBottomLeg_le r s μ₀) = μ₀ := ofRectDecomp_rect hsub hnot
    have hcard : μ₀.card = r * s + Y₁.card + Y₂.transpose.card := by
      rw [← hμ₀_eq, card_ofRectDecomp, YoungDiagram.card_transpose]
    have hsum_AB : S.val.sum =
        6 * ((Y₁.card + r * (r - 1) / 2) + (Y₂.transpose.card + s * (s - 1) / 2)) + r + 5 * s := by
      change (buildQ61Finset A.1 B.1).val.sum = _
      rw [sum_buildQ61Finset, A.2, B.2, sum_eq_card_staircaseEquiv A, sum_eq_card_staircaseEquiv B,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hw_id := wright_weight_identity r s Y₁.card Y₂.transpose.card
    rw [← hsum_AB, ← hcard, hrsk] at hw_id
    have hc : μ₀.card = m / 6 := YoungDiagram.card_ofPartition p₀
    have hnn : 0 ≤ (n : ℤ) - k * (3 * k - 2) := sub_nonneg.mpr hk
    omega
  have hS_pos : ∀ x ∈ S.val, 0 < x := fun x hx ↦ by
    have hx' : x ∈ xi61InverseFinset w := hx
    dsimp only [xi61InverseFinset, xi61InverseFinsetAux] at hx'
    rw [buildQ61Finset, Finset.mem_union] at hx'
    rcases hx' with hx1 | hx5
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1; simp
    · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx5; simp
  have hS_q61 : ∀ x ∈ S.val, IsQ61Part x := fun x hx ↦ by
    have hx' : x ∈ xi61InverseFinset w := hx
    dsimp only [xi61InverseFinset, xi61InverseFinsetAux] at hx'
    rw [buildQ61Finset, Finset.mem_union] at hx'
    rw [isQ61Part_def]
    rcases hx' with hx1 | hx5
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1; simp
    · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx5; simp
  ⟨⟨S.val, fun hx ↦ hS_pos _ hx, hS_sum⟩, mem_q61Partitions.mpr ⟨S.nodup, hS_q61⟩⟩

private lemma xi61InverseFinsetAux_ofRectDecomp (r s : ℕ)
    (A : {X : Finset ℕ // #X = r}) (B : {X : Finset ℕ // #X = s}) :
    xi61InverseFinsetAux ((r : ℤ) - (s : ℤ))
      (ofRectDecomp r s (staircaseEquiv r A).1 (staircaseEquiv s B).1.transpose
        (staircaseEquiv r A).2 (by simpa using (staircaseEquiv s B).2)) =
      buildQ61Finset A.1 B.1 := by
  set Y₁ := staircaseEquiv r A
  set Y₂' := staircaseEquiv s B
  set μ₀ := ofRectDecomp r s Y₁.1 Y₂'.1.transpose Y₁.2 (by simpa using Y₂'.2)
  have hsub₀ : ∀ i < r, ∀ j < s, (i, j) ∈ μ₀ := fun i hi j hj ↦
    mem_ofRectDecomp.mpr (Or.inl ⟨hi, hj⟩)
  have hnot₀ : (r, s) ∉ μ₀ :=
    notMem_corner_ofRectDecomp r s Y₁.1 Y₂'.1.transpose Y₁.2 (by simpa using Y₂'.2)
  obtain ⟨_, hr_eq, hs_eq⟩ :=
    shiftedDurfee_eq_min_of_rect (k := (r : ℤ) - (s : ℤ)) (μ := μ₀) (r := r) (s := s) rfl
      hsub₀ hnot₀
  dsimp only [xi61InverseFinsetAux]
  have hgen : ∀ (r' s' : ℕ), r = r' → s = s' →
      buildQ61Finset
        ((staircaseEquiv r').symm ⟨rectRightArm r' s' μ₀, colLen_rectRightArm_le r' s' μ₀⟩).1
        ((staircaseEquiv s').symm ⟨(rectBottomLeg r' s' μ₀).transpose,
          by simpa using rowLen_rectBottomLeg_le r' s' μ₀⟩).1 =
        buildQ61Finset A.1 B.1 := by
    rintro _ _ rfl rfl
    have hY1 : ⟨rectRightArm r s μ₀, colLen_rectRightArm_le r s μ₀⟩ = Y₁ :=
      Subtype.ext (rectRightArm_ofRectDecomp r s Y₁.1 Y₂'.1.transpose Y₁.2 (by simpa using Y₂'.2))
    have hY2 : ⟨(rectBottomLeg r s μ₀).transpose,
        by simpa using rowLen_rectBottomLeg_le r s μ₀⟩ = Y₂' := by
      apply Subtype.ext; dsimp only
      rw [rectBottomLeg_ofRectDecomp r s Y₁.1 Y₂'.1.transpose Y₁.2 (by simpa using Y₂'.2),
        YoungDiagram.transpose_transpose]
    rw [hY1, hY2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hgen _ _ hr_eq.symm hs_eq.symm

/-- Wright's explicit shifted-Durfee bijection $\xi_{6,1} : \mathcal{Q}_{6,1}(n) \simeq
\mathcal{W}_{6,1}(n)$, mapping partitions of $n$ into distinct parts $\equiv \pm 1 \pmod{6}$ onto
pairs $(k, \mu)$ where $\mu$ is a partition of $n - k(3k - 2)$ into multiples of $6$. -/
def xi61Equiv (n : ℕ) : {p : n.Partition // p ∈ q61Partitions n} ≃ W61Index n where
  toFun := xi61Forward
  invFun := xi61Inverse
  left_inv α := by
    apply Subtype.ext; apply Nat.Partition.ext
    obtain ⟨hnodup, hq61⟩ := mem_q61Partitions.mp α.2
    let S := α.1.parts.toFinset
    let μ₀ := xi61ForwardDiag S
    set w := xi61Forward α
    have hdiv_parts : (divPartition 6 (by decide) w.2.1
        (mem_sixMultiplePartitions.mp w.2.2)).parts = (μ₀.toPartition rfl).parts := by
      calc
        (divPartition 6 (by decide) w.2.1 (mem_sixMultiplePartitions.mp w.2.2)).parts
          = w.2.1.parts.map (· / 6) := divPartition_parts 6 (by decide) _ _
        _ = (scalePartition 6 (by decide) (μ₀.toPartition rfl)).parts.map (· / 6) := rfl
        _ = (divPartition 6 (by decide) (scalePartition 6 (by decide) (μ₀.toPartition rfl))
              (fun _ ha ↦ dvd_of_mem_scalePartition_parts (by decide) ha)).parts :=
            (divPartition_parts 6 (by decide) _ _).symm
        _ = (μ₀.toPartition rfl).parts :=
            divPartition_scalePartition_parts 6 (by decide) (μ₀.toPartition rfl)
    have hμ₀_eq : YoungDiagram.ofPartition
        (divPartition 6 (by decide) w.2.1 (mem_sixMultiplePartitions.mp w.2.2)) = μ₀ :=
      (ofPartition_eq_of_parts_eq _ (μ₀.toPartition rfl) hdiv_parts).trans
        (YoungDiagram.ofPartition_toPartition rfl)
    change (xi61InverseFinsetAux w.1.k _).val = α.1.parts
    rw [hμ₀_eq, show w.1.k = (#(quotSet 1 S) : ℤ) - (#(quotSet 5 S) : ℤ) from rfl,
      show μ₀ = xi61ForwardDiag S from rfl, xi61ForwardDiag_eq,
      xi61InverseFinsetAux_ofRectDecomp #(quotSet 1 S) #(quotSet 5 S)
        ⟨quotSet 1 S, rfl⟩ ⟨quotSet 5 S, rfl⟩,
      buildQ61Finset_quotSet (fun x hx ↦ hq61 x (Multiset.mem_toFinset.mp hx)),
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  right_inv w := by
    let k := w.1.k
    let μ := w.2.1
    have hμ := mem_sixMultiplePartitions.mp w.2.2
    let p₀ := divPartition 6 (by decide) μ hμ
    let μ₀ := YoungDiagram.ofPartition p₀
    let t := shiftedDurfee k μ₀
    let r := t + k.toNat
    let s := t + (-k).toNat
    obtain ⟨hrsk, hsub, hnot⟩ := shiftedDurfee_rect_props k μ₀
    let Y₁ := rectRightArm r s μ₀
    let Y₂ := rectBottomLeg r s μ₀
    let A := (staircaseEquiv r).symm ⟨Y₁, colLen_rectRightArm_le r s μ₀⟩
    let B := (staircaseEquiv s).symm ⟨Y₂.transpose, by simpa using rowLen_rectBottomLeg_le r s μ₀⟩
    set α := xi61Inverse w
    have htoFin : α.1.parts.toFinset = buildQ61Finset A.1 B.1 := Finset.val_toFinset _
    have hA_eq : quotSet 1 α.1.parts.toFinset = A.1 := by rw [htoFin, quotSet_one_buildQ61Finset]
    have hB_eq : quotSet 5 α.1.parts.toFinset = B.1 := by rw [htoFin, quotSet_five_buildQ61Finset]
    have hr_eq : #(quotSet 1 α.1.parts.toFinset) = r := by rw [hA_eq, A.2]
    have hs_eq : #(quotSet 5 α.1.parts.toFinset) = s := by rw [hB_eq, B.2]
    have hk_eq : (xi61Forward α).1.k = k := by
      change (#(quotSet 1 α.1.parts.toFinset) : ℤ) - (#(quotSet 5 α.1.parts.toFinset) : ℤ) = k
      rw [hr_eq, hs_eq, hrsk]
    refine sigma_beta_ext hk_eq ?_
    have hdiag_eq : xi61ForwardDiag α.1.parts.toFinset = μ₀ := by
      rw [xi61ForwardDiag_eq]
      have hgen : ∀ (A' B' : Finset ℕ) (r' s' : ℕ) (hA' : A' = A.1) (hB' : B' = B.1)
          (hr' : r' = r) (hs' : s' = s) (hcA : #A' = r') (hcB : #B' = s'),
          ofRectDecomp r' s' (staircaseEquiv r' ⟨A', hcA⟩).1
            (staircaseEquiv s' ⟨B', hcB⟩).1.transpose
            (staircaseEquiv r' ⟨A', hcA⟩).2
            (by simpa using (staircaseEquiv s' ⟨B', hcB⟩).2) = μ₀ := by
        rintro _ _ _ _ rfl rfl rfl rfl hcA hcB
        have hsubA : (⟨A.1, hcA⟩ : {X : Finset ℕ // #X = r}) = A := Subtype.ext rfl
        have hsubB : (⟨B.1, hcB⟩ : {X : Finset ℕ // #X = s}) = B := Subtype.ext rfl
        have hY1_val : (staircaseEquiv r ⟨A.1, hcA⟩).1 = Y₁ := by
          rw [hsubA]; exact congrArg Subtype.val (Equiv.apply_symm_apply (staircaseEquiv r) _)
        have hY2_val : (staircaseEquiv s ⟨B.1, hcB⟩).1.transpose = Y₂ := by
          rw [hsubB, congrArg Subtype.val (Equiv.apply_symm_apply (staircaseEquiv s) _),
            YoungDiagram.transpose_transpose]
        ext c
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_ofRectDecomp]
        simp only [hY1_val, hY2_val]
        rw [← mem_ofRectDecomp (h₁ := colLen_rectRightArm_le r s μ₀)
            (h₂ := rowLen_rectBottomLeg_le r s μ₀),
          ofRectDecomp_rect hsub hnot]
      exact hgen _ _ _ _ hA_eq hB_eq hr_eq hs_eq rfl rfl
    have hμ_fwd : (xi61Forward α).2.1.parts =
        (scalePartition 6 (by decide) (μ₀.toPartition rfl)).parts := by
      change (scalePartition 6 (by decide)
        ((xi61ForwardDiag α.1.parts.toFinset).toPartition rfl)).parts = _
      rw [scalePartition_parts, scalePartition_parts, YoungDiagram.toPartition_parts,
        YoungDiagram.toPartition_parts, hdiag_eq]
    have hp₀_parts : (μ₀.toPartition rfl).parts = p₀.parts := by
      rw [YoungDiagram.toPartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
        Multiset.sort_eq]
    rw [hμ_fwd, scalePartition_parts, hp₀_parts, ← scalePartition_parts (hk := by decide),
      scalePartition_divPartition_parts 6 (by decide) μ hμ]

private lemma xi61Equiv_congr {n₁ n₂ : ℕ}
    (α₁ : {p : n₁.Partition // p ∈ q61Partitions n₁})
    (α₂ : {p : n₂.Partition // p ∈ q61Partitions n₂})
    (h : α₁.1.parts = α₂.1.parts) :
    (xi61Equiv n₁ α₁).1.k = (xi61Equiv n₂ α₂).1.k ∧
      (xi61Equiv n₁ α₁).2.1.parts = (xi61Equiv n₂ α₂).2.1.parts := by
  refine ⟨?_, ?_⟩
  · change (#(quotSet 1 α₁.1.parts.toFinset) : ℤ) - (#(quotSet 5 α₁.1.parts.toFinset) : ℤ) =
      (#(quotSet 1 α₂.1.parts.toFinset) : ℤ) - (#(quotSet 5 α₂.1.parts.toFinset) : ℤ)
    rw [h]
  · change (scalePartition 6 (by decide)
      ((xi61ForwardDiag α₁.1.parts.toFinset).toPartition rfl)).parts =
      (scalePartition 6 (by decide)
        ((xi61ForwardDiag α₂.1.parts.toFinset).toPartition rfl)).parts
    rw [scalePartition_parts, scalePartition_parts, YoungDiagram.toPartition_parts,
      YoungDiagram.toPartition_parts, h]

private lemma xi61Equiv_symm_parts_congr {n₁ n₂ : ℕ} (w₁ : W61Index n₁) (w₂ : W61Index n₂)
    (hk : w₁.1.k = w₂.1.k) (hp : w₁.2.1.parts = w₂.2.1.parts) :
    ((xi61Equiv n₁).symm w₁).1.parts = ((xi61Equiv n₂).symm w₂).1.parts := by
  have hdiv : (divPartition 6 (by decide) w₁.2.1 (mem_sixMultiplePartitions.mp w₁.2.2)).parts =
      (divPartition 6 (by decide) w₂.2.1 (mem_sixMultiplePartitions.mp w₂.2.2)).parts := by
    rw [divPartition_parts, divPartition_parts, hp]
  exact congrArg Finset.val
    (congrArg₂ xi61InverseFinsetAux hk (ofPartition_eq_of_parts_eq _ _ hdiv))

/-- Value-indexed form of Wright's explicit bijection $\xi_{6,1} : \mathcal{Q}_{6,1}(n) \simeq
\mathcal{W}_{6,1}(n)$. -/
def xi61PairEquiv (n : ℕ) : {p : n.Partition // p ∈ q61Partitions n} ≃ W61Pair n :=
  (xi61Equiv n).trans (w61IndexEquivPair n)

/-- Cardinality identity $|\mathcal{Q}_{6,1}(n)| = |\mathcal{W}_{6,1}(n)|$ induced by `xi61Equiv`.
-/
theorem card_q61Partitions_eq_card_W61Index (n : ℕ) :
    q61Count n = Fintype.card (W61Index n) := by
  rw [q61Count_def, ← Fintype.card_coe]
  exact Fintype.card_congr (xi61Equiv n)

/-- Concrete non-vacuity witness for $\xi_{6,1}$: on $n = 6$, $(5, 1) \in \mathcal{Q}_{6,1}(6)$ has
$r = 1$, $s = 1$, $k = 0$ and maps under `xi61Equiv 6` to $k = 0$ and $\mu = (6)$. -/
theorem xi61Equiv_six_witness :
    let α : Nat.Partition 6 := Nat.Partition.ofSums 6 {5, 1} (by decide)
    let μ : Nat.Partition 6 := Nat.Partition.indiscrete 6
    ∃ hα : α ∈ q61Partitions 6,
      (xi61Equiv 6 ⟨α, hα⟩).1.k = 0 ∧ (xi61Equiv 6 ⟨α, hα⟩).2.1.parts = μ.parts := by
  let α : Nat.Partition 6 := Nat.Partition.ofSums 6 {5, 1} (by decide)
  let μ : Nat.Partition 6 := Nat.Partition.indiscrete 6
  have hα_parts : α.parts = {5, 1} := by simp [α, Multiset.filter_eq_self]
  have hμ_parts : μ.parts = {6} := Nat.Partition.indiscrete_parts (by decide)
  have hα : α ∈ q61Partitions 6 := by
    rw [mem_q61Partitions, hα_parts]
    refine ⟨by decide, fun m hm ↦ ?_⟩
    rcases (by simpa using hm : m = 5 ∨ m = 1) with rfl | rfl <;> rw [isQ61Part_def] <;> decide
  have hμ_mem : μ ∈ sixMultiplePartitions 6 := by
    rw [mem_sixMultiplePartitions, hμ_parts]
    intro a ha; rw [Multiset.mem_singleton.mp ha]
  let w : W61Index 6 := ⟨⟨0, by decide⟩, ⟨μ, hμ_mem⟩⟩
  suffices hinv : (xi61Equiv 6).symm w = ⟨α, hα⟩ by
    have hfwd : xi61Equiv 6 ⟨α, hα⟩ = w := (xi61Equiv 6).eq_symm_apply.mp hinv.symm
    exact ⟨hα, congrArg (fun x : W61Index 6 ↦ x.1.k) hfwd,
      congrArg (fun x : W61Index 6 ↦ x.2.1.parts) hfwd⟩
  apply Subtype.ext; apply Nat.Partition.ext
  rw [hα_parts]
  have hc0 : #({0} : Finset ℕ) = 1 := rfl
  have hA0 : staircaseEquiv 1 ⟨{0}, hc0⟩ = ⟨⊥, by simp⟩ := by
    rw [← (staircaseEquiv 1).eq_symm_apply]; apply Subtype.ext; ext x
    change x ∈ ({0} : Finset ℕ) ↔ x ∈ (stairList (padRows 1 ⊥) : Multiset ℕ)
    simp [padRows, stairList]
  have hp₀ : YoungDiagram.ofPartition
      (divPartition 6 (by decide) μ (mem_sixMultiplePartitions.mp hμ_mem)) =
      ofRectDecomp 1 1 (staircaseEquiv 1 ⟨{0}, hc0⟩).1 (staircaseEquiv 1 ⟨{0}, hc0⟩).1.transpose
        (staircaseEquiv 1 ⟨{0}, hc0⟩).2 (by simpa using (staircaseEquiv 1 ⟨{0}, hc0⟩).2) := by
    have hp₀_parts : (divPartition 6 (by decide) μ (mem_sixMultiplePartitions.mp hμ_mem)).parts =
        {1} := by rw [divPartition_parts, hμ_parts]; decide
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.rowLen_ofPartition, hp₀_parts, mem_ofRectDecomp, congrArg Subtype.val hA0]
    have hbt : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
    rw [hbt]; simp only [YoungDiagram.notMem_bot, and_false, or_false]; rcases i with _ | i <;> simp
  change (xi61InverseFinsetAux 0 _).val = {5, 1}
  rw [hp₀, show (0 : ℤ) = ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) from rfl,
    xi61InverseFinsetAux_ofRectDecomp 1 1 ⟨{0}, hc0⟩ ⟨{0}, hc0⟩]
  have hbld : buildQ61Finset {0} {0} = {1, 5} := by ext x; simp [buildQ61Finset]
  rw [hbld]; decide

/-! ### 4. Combinatorial Proof of the Watson-Type Identity for $Q_2(n)$ -/

private lemma isQ2Part_of_dvd_three {m : ℕ} (h : 3 ∣ m) : IsQ2Part m := by
  rw [isQ2Part_def]; rw [Nat.dvd_iff_mod_eq_zero] at h; omega

private lemma sigma_watson_ext {n : ℕ}
    {x y : (k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)}) ×
      (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3).Partition}
    (hk : x.1.1 = y.1.1) (hp : x.2.parts = y.2.parts) : x = y := by
  rcases x with ⟨⟨kx, hkx⟩, ηx⟩; rcases y with ⟨⟨ky, hky⟩, ηy⟩
  dsimp at hk hp; subst hk
  exact congrArg (Sigma.mk _) (Nat.Partition.ext hp)

private def q2WatsonAlpha {n : ℕ} (p : {p : n.Partition // p ∈ q2Partitions n}) :
    {α : (p.1.parts.filter (fun m ↦ ¬ 3 ∣ m)).sum.Partition //
      α ∈ q61Partitions (p.1.parts.filter (fun m ↦ ¬ 3 ∣ m)).sum} :=
  let αs := p.1.parts.filter (fun m ↦ ¬ 3 ∣ m)
  ⟨⟨αs, fun hm ↦ p.1.parts_pos (Multiset.mem_of_mem_filter hm), rfl⟩,
    mem_q61Partitions.mpr ⟨Multiset.Nodup.filter _ (mem_q2Partitions.mp p.2).1, fun m hm ↦ by
      obtain ⟨hmp, hnd3⟩ := Multiset.mem_filter.mp hm
      exact (isQ61Part_iff m).mpr ⟨(mem_q2Partitions.mp p.2).2 m hmp, hnd3⟩⟩⟩

private def q2WatsonBetaDiv {n : ℕ} (p : {p : n.Partition // p ∈ q2Partitions n}) :
    {β₃ : ((p.1.parts.filter (3 ∣ ·)).sum / 3).Partition //
      β₃ ∈ Nat.Partition.distincts ((p.1.parts.filter (3 ∣ ·)).sum / 3)} :=
  let βs := p.1.parts.filter (3 ∣ ·)
  let β : βs.sum.Partition := ⟨βs, fun hm ↦ p.1.parts_pos (Multiset.mem_of_mem_filter hm), rfl⟩
  ⟨divPartition 3 (by decide) β (fun _ hm ↦ (Multiset.mem_filter.mp hm).2),
    mem_distincts_iff.mpr ((nodup_divPartition_parts 3 (by decide) β _).mpr
      (Multiset.Nodup.filter _ (mem_q2Partitions.mp p.2).1))⟩

private def q2WatsonForward {n : ℕ} (p : {p : n.Partition // p ∈ q2Partitions n}) :
    (k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)}) ×
      (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3).Partition :=
  let α := q2WatsonAlpha p
  let w := xi61Equiv _ α
  let π := scalePartition 3 (by decide) ((glaisherBinaryEquiv _).symm (q2WatsonBetaDiv p)).1
  let θs := w.2.1.parts + π.parts
  have hsplit : (p.1.parts.filter (fun m ↦ ¬ 3 ∣ m)).sum + (p.1.parts.filter (3 ∣ ·)).sum = n := by
    rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not, p.1.parts_sum]
  have hβ_sum : 3 * ((p.1.parts.filter (3 ∣ ·)).sum / 3) = (p.1.parts.filter (3 ∣ ·)).sum :=
    Nat.mul_div_cancel' ⟨_, (mul_multiset_sum_map_div (p.1.parts.filter (3 ∣ ·))
      fun _ hm ↦ (Multiset.mem_filter.mp hm).2).symm⟩
  have hθ_sum_nat : θs.sum = ((n : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat := by
    have hμs := w.2.1.parts_sum
    have hπs : π.parts.sum = (p.1.parts.filter (3 ∣ ·)).sum := π.parts_sum.trans hβ_sum
    have hkα := w.1.hk
    rw [Multiset.sum_add, hμs, hπs]; omega
  have hθ_dvd3 : ∀ a ∈ θs, 3 ∣ a := fun a ha ↦
    (Multiset.mem_add.mp ha).elim
      (fun haμ ↦ dvd_trans ⟨2, rfl⟩ ((mem_sixMultiplePartitions.mp w.2.2) a haμ))
      (fun haπ ↦ dvd_of_mem_scalePartition_parts (by decide) haπ)
  have hk_le : w.1.k * (3 * w.1.k - 2) ≤ (n : ℤ) := by have := w.1.hk; omega
  have hk_dvd3 : 3 ∣ (n : ℤ) - w.1.k * (3 * w.1.k - 2) := by
    obtain ⟨q, hq⟩ : 3 ∣ θs.sum := ⟨_, (mul_multiset_sum_map_div θs hθ_dvd3).symm⟩
    exact ⟨q, by omega⟩
  let θ : ((n : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat.Partition :=
    ⟨θs, fun ha ↦ (Multiset.mem_add.mp ha).elim
      (fun h ↦ w.2.1.parts_pos h) (fun h ↦ π.parts_pos h), hθ_sum_nat⟩
  ⟨⟨w.1.k, hk_le, hk_dvd3⟩, divPartition 3 (by decide) θ hθ_dvd3⟩

private def q2WatsonInvW61 {n : ℕ}
    (x : (k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)}) ×
      (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3).Partition) :
    (Σ n₁ : ℕ, W61Index n₁) :=
  let μs := (scalePartition 3 (by decide) x.2).parts.filter (6 ∣ ·)
  let n₁ := μs.sum + (x.1.1 * (3 * x.1.1 - 2)).toNat
  have hk₁ : x.1.1 * (3 * x.1.1 - 2) ≤ (n₁ : ℤ) := by have := betaArg_nonneg x.1.1; omega
  have hm₁ : μs.sum = ((n₁ : ℤ) - x.1.1 * (3 * x.1.1 - 2)).toNat := by
    have := betaArg_nonneg x.1.1; omega
  let μ : ((n₁ : ℤ) - x.1.1 * (3 * x.1.1 - 2)).toNat.Partition :=
    ⟨μs, fun ha ↦ (scalePartition 3 (by decide) x.2).parts_pos (Multiset.mem_of_mem_filter ha), hm₁⟩
  ⟨n₁, ⟨⟨x.1.1, hk₁⟩, ⟨μ, mem_sixMultiplePartitions.mpr fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩⟩⟩

private def q2WatsonInvAlpha {n : ℕ}
    (x : (k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)}) ×
      (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3).Partition) :
    (Σ n₁ : ℕ, {α : n₁.Partition // α ∈ q61Partitions n₁}) :=
  ⟨(q2WatsonInvW61 x).1, (xi61Equiv _).symm (q2WatsonInvW61 x).2⟩

private def q2WatsonInvPiDiv {n : ℕ}
    (x : (k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)}) ×
      (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3).Partition) :
    {π₃ : (((scalePartition 3 (Nat.zero_lt_succ 2) x.2).parts.filter
        (fun m ↦ ¬ 6 ∣ m)).sum / 3).Partition //
      π₃ ∈ Nat.Partition.odds
        (((scalePartition 3 (Nat.zero_lt_succ 2) x.2).parts.filter (fun m ↦ ¬ 6 ∣ m)).sum / 3)} :=
  let πs := (scalePartition 3 (Nat.zero_lt_succ 2) x.2).parts.filter (fun m ↦ ¬ 6 ∣ m)
  have hπ_dvd3 : ∀ a ∈ πs, 3 ∣ a := fun _ ha ↦
    dvd_of_mem_scalePartition_parts (Nat.zero_lt_succ 2) (Multiset.mem_of_mem_filter ha)
  let π : πs.sum.Partition :=
    ⟨πs, fun ha ↦ (scalePartition 3 (Nat.zero_lt_succ 2) x.2).parts_pos
      (Multiset.mem_of_mem_filter ha), rfl⟩
  ⟨divPartition 3 (by decide) π hπ_dvd3, mem_odds_iff.mpr fun u hu ↦ by
    obtain ⟨_, haπ⟩ := (mem_divPartition_parts (by decide) hπ_dvd3).mp hu
    have hnd6 := (Multiset.mem_filter.mp haπ).2
    rw [Nat.odd_iff]; by_contra h; exact hnd6 ⟨u / 2, by omega⟩⟩

private def q2WatsonInverse {n : ℕ}
    (x : (k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)}) ×
      (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3).Partition) :
    {p : n.Partition // p ∈ q2Partitions n} :=
  let αp := q2WatsonInvAlpha x
  let π₃ := q2WatsonInvPiDiv x
  let δ := glaisherBinaryEquiv _ π₃
  let β := scalePartition 3 (by decide) δ.1
  let ps := αp.2.1.parts + β.parts
  have hsum : ps.sum = n := by
    let θ := scalePartition 3 (by decide) x.2
    have hM3 : 3 * (((n : ℤ) - x.1.1 * (3 * x.1.1 - 2)).toNat / 3) =
        ((n : ℤ) - x.1.1 * (3 * x.1.1 - 2)).toNat := by
      obtain ⟨q, hq⟩ := x.1.2.2
      have hnn := sub_nonneg.mpr x.1.2.1
      have htn : ((n : ℤ) - x.1.1 * (3 * x.1.1 - 2)).toNat = 3 * q.toNat := by omega
      rw [htn]; omega
    have hθ_sum : θ.parts.sum = ((n : ℤ) - x.1.1 * (3 * x.1.1 - 2)).toNat := θ.parts_sum.trans hM3
    have hsplit : (θ.parts.filter (6 ∣ ·)).sum + (θ.parts.filter (fun m ↦ ¬ 6 ∣ m)).sum =
        ((n : ℤ) - x.1.1 * (3 * x.1.1 - 2)).toNat := by
      rw [← Multiset.sum_add, Multiset.filter_add_not, hθ_sum]
    have hπ_sum : β.parts.sum = (θ.parts.filter (fun m ↦ ¬ 6 ∣ m)).sum :=
      β.parts_sum.trans (Nat.mul_div_cancel' ⟨_, (mul_multiset_sum_map_div _ fun _ ha ↦
        dvd_of_mem_scalePartition_parts (by decide) (Multiset.mem_of_mem_filter ha)).symm⟩)
    have hα_sum : αp.2.1.parts.sum =
        (θ.parts.filter (6 ∣ ·)).sum + (x.1.1 * (3 * x.1.1 - 2)).toNat := αp.2.1.parts_sum
    have hk_nn := betaArg_nonneg x.1.1
    have hk_le := x.1.2.1
    rw [Multiset.sum_add, hα_sum, hπ_sum]; omega
  have hpos : ∀ m ∈ ps, 0 < m := fun m hm ↦
    (Multiset.mem_add.mp hm).elim (fun h ↦ αp.2.1.parts_pos h) (fun h ↦ β.parts_pos h)
  have hα_q61 := mem_q61Partitions.mp αp.2.2
  ⟨⟨ps, fun hm ↦ hpos _ hm, hsum⟩, mem_q2Partitions.mpr ⟨by
    change (αp.2.1.parts + β.parts).Nodup
    rw [Multiset.nodup_add]
    refine ⟨hα_q61.1, (nodup_scalePartition_parts 3 (by decide) δ.1).mpr (mem_distincts_iff.mp δ.2),
      Multiset.disjoint_left.mpr fun {m} hmα hmβ ↦ ?_⟩
    exact ((isQ61Part_iff m).mp (hα_q61.2 m hmα)).2
      (dvd_of_mem_scalePartition_parts (by decide) hmβ),
    fun m hm ↦ (Multiset.mem_add.mp hm).elim
      (fun hmα ↦ ((isQ61Part_iff m).mp (hα_q61.2 m hmα)).1)
      (fun hmβ ↦ isQ2Part_of_dvd_three (dvd_of_mem_scalePartition_parts (by decide) hmβ))⟩⟩

/-- Explicit bijection between $\mathcal{Q}_2(n)$ and pairs $(k, \eta)$ with
$k(3k - 2) \le n$, $3 \mid (n - k(3k - 2))$, and $\eta$ an unrestricted partition of
$(n - k(3k - 2)) / 3$, constructed by combining Wright's bijection $\xi_{6,1}$ and Glaisher's
binary bijection $\varphi_{\mathrm{Gl}}$. -/
def q2ToPDivThreeEquiv (n : ℕ) :
    {p : n.Partition // p ∈ q2Partitions n} ≃
      (k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)}) ×
        (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3).Partition where
  toFun := q2WatsonForward
  invFun := q2WatsonInverse
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    set x := q2WatsonForward p
    let α := q2WatsonAlpha p
    let w := xi61Equiv _ α
    let β₃ := q2WatsonBetaDiv p
    let γ := (glaisherBinaryEquiv _).symm β₃
    let π := scalePartition 3 (by decide) γ.1
    have hπ_not6 : ∀ a ∈ π.parts, ¬ 6 ∣ a := fun a ha ↦ by
      obtain ⟨u, hu, rfl⟩ := (mem_scalePartition_parts (by decide)).mp ha
      have hodd := (mem_odds_iff.mp γ.2) u hu
      rw [Nat.odd_iff] at hodd; rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hθ_parts : (scalePartition 3 (by decide) x.2).parts = w.2.1.parts + π.parts :=
      scalePartition_divPartition_parts 3 (by decide) _ _
    have hμs_eq : (scalePartition 3 (by decide) x.2).parts.filter (6 ∣ ·) = w.2.1.parts := by
      rw [hθ_parts, Multiset.filter_add,
        Multiset.filter_eq_self.mpr (mem_sixMultiplePartitions.mp w.2.2),
        Multiset.filter_eq_nil.mpr (fun a ha h6 ↦ hπ_not6 a ha h6), add_zero]
    have hπs_eq : (scalePartition 3 (by decide) x.2).parts.filter (fun m ↦ ¬ 6 ∣ m) = π.parts := by
      rw [hθ_parts, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun a ha hnd6 ↦ hnd6 (mem_sixMultiplePartitions.mp w.2.2 a ha)),
        zero_add, Multiset.filter_eq_self.mpr hπ_not6]
    have hα_rec : (q2WatsonInvAlpha x).2.1.parts = α.1.parts := by
      refine (xi61Equiv_symm_parts_congr (q2WatsonInvW61 x).2 w rfl hμs_eq).trans ?_
      rw [Equiv.symm_apply_apply]
    have hπ₃_parts : (q2WatsonInvPiDiv x).1.parts = γ.1.parts := by
      calc
        (q2WatsonInvPiDiv x).1.parts =
            ((scalePartition 3 (by decide) x.2).parts.filter (fun m ↦ ¬ 6 ∣ m)).map (· / 3) :=
          divPartition_parts 3 (by decide) _ _
        _ = π.parts.map (· / 3) := by rw [hπs_eq]
        _ = (divPartition 3 (by decide) π
              (fun _ ha ↦ dvd_of_mem_scalePartition_parts (by decide) ha)).parts :=
          (divPartition_parts 3 (by decide) π _).symm
        _ = γ.1.parts := divPartition_scalePartition_parts 3 (by decide) γ.1
    have hgl_parts : (glaisherBinaryEquiv _ (q2WatsonInvPiDiv x)).1.parts = β₃.1.parts :=
      (glaisherBinaryEquiv_parts_congr (q2WatsonInvPiDiv x) γ hπ₃_parts).trans
        (by rw [Equiv.apply_symm_apply])
    have hβ_rec : (scalePartition 3 (by decide)
        (glaisherBinaryEquiv _ (q2WatsonInvPiDiv x)).1).parts = p.1.parts.filter (3 ∣ ·) := by
      rw [scalePartition_parts, hgl_parts, ← scalePartition_parts (hk := by decide)]
      exact scalePartition_divPartition_parts 3 (by decide) _ _
    change (q2WatsonInvAlpha x).2.1.parts +
      (scalePartition 3 (by decide) (glaisherBinaryEquiv _ (q2WatsonInvPiDiv x)).1).parts =
      p.1.parts
    rw [hα_rec, hβ_rec]
    change p.1.parts.filter (fun m ↦ ¬ 3 ∣ m) + p.1.parts.filter (3 ∣ ·) = p.1.parts
    rw [add_comm, Multiset.filter_add_not]
  right_inv x := by
    set p := q2WatsonInverse x
    let αp := q2WatsonInvAlpha x
    let π₃ := q2WatsonInvPiDiv x
    let δ := glaisherBinaryEquiv _ π₃
    let β := scalePartition 3 (by decide) δ.1
    have hα_nd3 : ∀ m ∈ αp.2.1.parts, ¬ 3 ∣ m := fun m hm ↦
      ((isQ61Part_iff m).mp ((mem_q61Partitions.mp αp.2.2).2 m hm)).2
    have hβ_dvd3 : ∀ m ∈ β.parts, 3 ∣ m := fun _ hm ↦
      dvd_of_mem_scalePartition_parts (by decide) hm
    have hp_parts : p.1.parts = αp.2.1.parts + β.parts := rfl
    have hflt_nd3 : p.1.parts.filter (fun m ↦ ¬ 3 ∣ m) = αp.2.1.parts := by
      rw [hp_parts, Multiset.filter_add, Multiset.filter_eq_self.mpr hα_nd3,
        Multiset.filter_eq_nil.mpr (fun m hm hnd ↦ hnd (hβ_dvd3 m hm)), add_zero]
    have hflt_d3 : p.1.parts.filter (3 ∣ ·) = β.parts := by
      rw [hp_parts, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun m hm hd ↦ hα_nd3 m hm hd), zero_add,
        Multiset.filter_eq_self.mpr hβ_dvd3]
    have hα_cgr := xi61Equiv_congr (q2WatsonAlpha p) αp.2 hflt_nd3
    have hα_apply : xi61Equiv αp.1 αp.2 =
        ⟨⟨x.1.1, _⟩, ⟨_, _⟩⟩ := Equiv.apply_symm_apply (xi61Equiv αp.1) _
    have hk_eq : (q2WatsonForward p).1.1 = x.1.1 :=
      hα_cgr.1.trans (congrArg (fun z : W61Index αp.1 ↦ z.1.k) hα_apply)
    refine sigma_watson_ext hk_eq ?_
    have hμ_eq : (xi61Equiv _ (q2WatsonAlpha p)).2.1.parts =
        (scalePartition 3 (by decide) x.2).parts.filter (6 ∣ ·) :=
      hα_cgr.2.trans (congrArg (fun z : W61Index αp.1 ↦ z.2.1.parts) hα_apply)
    have hβ₃_parts : (q2WatsonBetaDiv p).1.parts = δ.1.parts := by
      calc
        (q2WatsonBetaDiv p).1.parts = (p.1.parts.filter (3 ∣ ·)).map (· / 3) :=
          divPartition_parts 3 (by decide) _ _
        _ = β.parts.map (· / 3) := by rw [hflt_d3]
        _ = (divPartition 3 (by decide) β
              (fun _ hm ↦ dvd_of_mem_scalePartition_parts (by decide) hm)).parts :=
          (divPartition_parts 3 (by decide) β _).symm
        _ = δ.1.parts := divPartition_scalePartition_parts 3 (by decide) δ.1
    have hγ_parts : ((glaisherBinaryEquiv _).symm (q2WatsonBetaDiv p)).1.parts = π₃.1.parts :=
      (glaisherBinaryEquiv_symm_parts_congr (q2WatsonBetaDiv p) δ hβ₃_parts).trans
        (by rw [Equiv.symm_apply_apply])
    have hπ_eq : (scalePartition 3 (by decide)
        ((glaisherBinaryEquiv _).symm (q2WatsonBetaDiv p)).1).parts =
        (scalePartition 3 (by decide) x.2).parts.filter (fun m ↦ ¬ 6 ∣ m) := by
      rw [scalePartition_parts, hγ_parts, ← scalePartition_parts (hk := by decide)]
      exact scalePartition_divPartition_parts 3 (by decide) _ _
    change (divPartition 3 (by decide) _ _).parts = x.2.parts
    rw [divPartition_parts]
    change ((xi61Equiv _ (q2WatsonAlpha p)).2.1.parts +
      (scalePartition 3 (by decide)
        ((glaisherBinaryEquiv _).symm (q2WatsonBetaDiv p)).1).parts).map (· / 3) = x.2.parts
    rw [hμ_eq, hπ_eq, Multiset.filter_add_not, ← divPartition_parts 3 (by decide)
      (scalePartition 3 (by decide) x.2)
      (fun _ ha ↦ dvd_of_mem_scalePartition_parts (by decide) ha),
      divPartition_scalePartition_parts 3 (by decide) x.2]

private lemma pDivThree_eq_zero_of_neg {z : ℤ} (hz : z < 0) : pDivThree z = 0 := by
  by_cases hd : 3 ∣ z
  · rw [pDivThree_of_dvd hd, pInt_of_neg (by omega)]
  · exact pDivThree_of_not_dvd hd

/-- Combinatorial finite-interval form of the Watson-type identity
$Q_2(n) = \sum_{j = -n}^n p((n - j(3j - 2)) / 3)$, deduced directly from `q2ToPDivThreeEquiv`. -/
theorem q2_eq_sum_Icc_pDivThree_combinatorial (n : ℕ) :
    q2 n = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, pDivThree ((n : ℤ) - j * (3 * j - 2)) := by
  let S := (Finset.Icc (-(n : ℤ)) n).filter
    fun j ↦ j * (3 * j - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - j * (3 * j - 2)
  let _ : Fintype {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)} :=
    Fintype.ofEquiv S
      { toFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
        invFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨mem_Icc_of_betaArg_le k.2.1, k.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard : q2 n =
      ∑ k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)},
        partitionCount (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3) := by
    rw [q2_def, ← Fintype.card_coe, Fintype.card_congr (q2ToPDivThreeEquiv n), Fintype.card_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [partitionCount_def]
  have hsub_sum :
      (∑ k : {k : ℤ // k * (3 * k - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - k * (3 * k - 2)},
        partitionCount (((n : ℤ) - k.1 * (3 * k.1 - 2)).toNat / 3)) =
      ∑ j ∈ S, partitionCount (((n : ℤ) - j * (3 * j - 2)).toNat / 3) := by
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨mem_Icc_of_betaArg_le k.2.1, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hcard, hsub_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(n : ℤ)) n)
    (fun j ↦ j * (3 * j - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - j * (3 * j - 2))]
  have h1 : ∑ j ∈ S, partitionCount (((n : ℤ) - j * (3 * j - 2)).toNat / 3) =
      ∑ j ∈ S, pDivThree ((n : ℤ) - j * (3 * j - 2)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨_, hle, hdvd⟩ := Finset.mem_filter.mp hj
    have hnn : 0 ≤ ((n : ℤ) - j * (3 * j - 2)) / 3 := by omega
    have htoNat : (((n : ℤ) - j * (3 * j - 2)) / 3).toNat =
        ((n : ℤ) - j * (3 * j - 2)).toNat / 3 := by omega
    rw [pDivThree_of_dvd hdvd, pInt_of_nonneg hnn, htoNat]
  have h2 : ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter
      (fun j ↦ ¬ (j * (3 * j - 2) ≤ (n : ℤ) ∧ 3 ∣ (n : ℤ) - j * (3 * j - 2))),
      pDivThree ((n : ℤ) - j * (3 * j - 2)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot := (Finset.mem_filter.mp hj).2
    by_cases hd : 3 ∣ (n : ℤ) - j * (3 * j - 2)
    · have hgt : (n : ℤ) < j * (3 * j - 2) := by omega
      exact pDivThree_eq_zero_of_neg (by omega)
    · exact pDivThree_of_not_dvd hd
  rw [h1, h2, add_zero]

/-- Combinatorial infinite-series form of the Watson-type identity
$Q_2(n) = \sum_{j = -\infty}^{\infty} p((n - j(3j - 2)) / 3)$. -/
theorem q2_eq_tsum_pDivThree_combinatorial (n : ℕ) :
    q2 n = ∑' j : ℤ, pDivThree ((n : ℤ) - j * (3 * j - 2)) := by
  rw [q2_eq_sum_Icc_pDivThree_combinatorial n,
    tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n)]
  intro j hj
  have hgt : (n : ℤ) < j * (3 * j - 2) := by
    by_contra! hle
    exact hj (mem_Icc_of_betaArg_le hle)
  exact pDivThree_eq_zero_of_neg (by omega)

/-- Concrete non-vacuity witness for `q2ToPDivThreeEquiv`: on $n = 6$, $(5, 1) \in \mathcal{Q}_2(6)$
maps to $k = 0$ and the partition $(2)$ of $(6 - 0) / 3 = 2$. -/
theorem q2ToPDivThreeEquiv_six_witness :
    let p : Nat.Partition 6 := Nat.Partition.ofSums 6 {5, 1} (by decide)
    ∃ hp : p ∈ q2Partitions 6,
      (q2ToPDivThreeEquiv 6 ⟨p, hp⟩).1.1 = 0 ∧
        (q2ToPDivThreeEquiv 6 ⟨p, hp⟩).2.parts = (Nat.Partition.indiscrete 2).parts := by
  let p : Nat.Partition 6 := Nat.Partition.ofSums 6 {5, 1} (by decide)
  have hp_parts : p.parts = {5, 1} := by simp [p, Multiset.filter_eq_self]
  have hp : p ∈ q2Partitions 6 := by
    rw [mem_q2Partitions, hp_parts]
    refine ⟨by decide, fun m hm ↦ ?_⟩
    rcases (by simpa using hm : m = 5 ∨ m = 1) with rfl | rfl <;> rw [isQ2Part_def] <;> decide
  obtain ⟨hα, hk0, hμ_parts⟩ := xi61Equiv_six_witness
  have hflt_nd3 : p.parts.filter (fun m ↦ ¬ 3 ∣ m) = {5, 1} := by rw [hp_parts]; decide
  have hflt_d3 : p.parts.filter (3 ∣ ·) = 0 := by rw [hp_parts]; decide
  have hα_eq : (q2WatsonAlpha ⟨p, hp⟩).1.parts = p.parts := by
    change p.parts.filter (fun m ↦ ¬ 3 ∣ m) = p.parts
    rw [hflt_nd3, hp_parts]
  have hcgr := xi61Equiv_congr (q2WatsonAlpha ⟨p, hp⟩) ⟨p, hα⟩ hα_eq
  refine ⟨hp, hcgr.1.trans hk0, ?_⟩
  have hβ₃_zero : (q2WatsonBetaDiv ⟨p, hp⟩).1.parts = 0 := by
    rw [q2WatsonBetaDiv, divPartition_parts]
    change (p.parts.filter (3 ∣ ·)).map (· / 3) = 0
    rw [hflt_d3]; rfl
  have hγ_zero : ((glaisherBinaryEquiv _).symm (q2WatsonBetaDiv ⟨p, hp⟩)).1.parts = 0 := by
    have h0 : ((glaisherBinaryEquiv 0).symm ⟨default, by simp [Nat.Partition.distincts]⟩).1.parts =
        0 := by
      have hp0 : ((glaisherBinaryEquiv 0).symm ⟨default, by simp [Nat.Partition.distincts]⟩).1 =
          default := Subsingleton.elim _ _
      rw [hp0]; rfl
    refine (glaisherBinaryEquiv_symm_parts_congr (q2WatsonBetaDiv ⟨p, hp⟩)
      ⟨default, by simp [Nat.Partition.distincts]⟩ ?_).trans h0
    rw [hβ₃_zero]; rfl
  have hπ_zero : (scalePartition 3 (by decide)
      ((glaisherBinaryEquiv _).symm (q2WatsonBetaDiv ⟨p, hp⟩)).1).parts = 0 := by
    rw [scalePartition_parts, hγ_zero]; rfl
  rw [Nat.Partition.indiscrete_parts (by decide)]
  change (divPartition 3 (by decide) _ _).parts = {2}
  rw [divPartition_parts]
  change ((xi61Equiv _ (q2WatsonAlpha ⟨p, hp⟩)).2.1.parts +
    (scalePartition 3 (by decide)
      ((glaisherBinaryEquiv _).symm (q2WatsonBetaDiv ⟨p, hp⟩)).1).parts).map (· / 3) = {2}
  rw [hcgr.2, hμ_parts, Nat.Partition.indiscrete_parts (by decide), hπ_zero, add_zero]; decide

end Papers.arxiv_2302_01253
