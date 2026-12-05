module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import Papers.arxiv_2301_07580.PartitionBoxes

import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Hook Partitions, Hook Littlewood–Richardson Rules, and Hook Boxes

This module formalizes under standard Lean axioms the hook partition set $\mathcal{H}(n)$,
the hook Littlewood–Richardson lemmas (**Lemma 4.1**, **Lemma 4.2**, and **Example 4.3**), the
hook partition boxes $\bar{\mathcal{B}}_n(t)$ and $\Diamond$ product (**Lemma 5.7**), and the
Murnaghan–Nakayama $n$-cycle evaluation on Specht characters from Sections 3–5 of
`arXiv:2301.07580v1`:

## Main declarations

- **Hook partitions $\mathcal{H}(n)$**:
  `IsHookPartition`, `hookPartitions`, `hookPartition_mem_hookPartitions`,
  `mem_hookPartitions_iff_exists_hookPartition`, `hookPartition_injective`,
  `natCard_hookPartitions`, `conj_mem_hookPartitions_iff`, `cast_mem_hookPartitions_iff`.
- **Integer-indexed binomial coefficients $\binom{t}{y}$**:
  `intBinom`, `intBinom_natCast`, `intBinom_of_neg`, `intBinom_of_gt`, `intBinom_zero`,
  `intBinom_one`, `intBinom_succ`.
- **Hook Littlewood–Richardson rules (Lemma 4.1, Lemma 4.2, Example 4.3)**:
  `mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero`,
  `mem_hookPartitions_of_multiLR_ne_zero`, `littlewoodRichardsonCoeff_hookPartition`,
  `multiLR_hookPartition_eq_intBinom`, `hookRestrictionSet`,
  `littlewoodRichardsonCoeff_hookPartition_twoPow`,
  `littlewoodRichardsonCoeff_hookPartition_zero`.
- **Hook boxes $\bar{\mathcal{B}}_n(t)$, $\Diamond$ product, and Lemma 5.7**:
  `hookBox`, `hookPartition_mem_hookBox_iff`, `conj_mem_hookBox_iff`, `hookBox_mono`,
  `hookBox_self`, `natCard_hookBox`, `hookBox_subset_hookBox_iff`, `hookBox_eq_hookBox_iff`,
  `hookDiamond`, `multiHookDiamond`, `hookBox_hookDiamond_eq_nat`, `hookBox_hookDiamond_eq`,
  `multiHookDiamond_hookBox_eq`.
- **Murnaghan–Nakayama $n$-cycle evaluation**:
  `spechtChar_of_cycleType_singleton`, `spechtChar_hookPartition_of_cycleType_singleton`,
  `character_spechtModuleℂ_of_cycleType_singleton`,
  `character_spechtModuleℂ_hookPartition_of_cycleType_singleton`.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07580v1`):

- §3 (lines 225, 246): $\mathcal{H}(n)$, $(n - x, 1^x)$, and Murnaghan–Nakayama $n$-cycle
  evaluation \cite[2.4.7]{JK}.
- §4 (lines 257–302): $\binom{t}{y}$, Lemma 4.1,
  Lemma 4.2, and Example 4.3.
- §5 (lines 351–354, 506–523): $\bar{\mathcal{B}}_n(t)$, $A \Diamond B$,
  and Lemma 5.7.

## Formalization Notes

In Example 4.3 (`main.tex:283`), the range $x \in [1, 2^n]$ includes $x = 2^n$, for which
$2^n - x = 0$ is not a positive part; in `littlewoodRichardsonCoeff_hookPartition_twoPow` we take
$1 \le x$ and $x < 2^n$, and separately record $x = 0$ in
`littlewoodRichardsonCoeff_hookPartition_zero` (`main.tex:301`).
-/

public section

open Finset YoungDiagram
open scoped BigOperators

namespace Nat.Partition
export PaperLib.Nat.Partition (hookPartition hookPartition_def hookPartition_parts
  hookPartition_zero hookPartition_one hookPartition_sub_one sort_parts_hookPartition
  rowLen_ofPartition_hookPartition_zero rowLen_ofPartition_hookPartition_of_pos
  colLen_zero_ofPartition_hookPartition conjugate_hookPartition)
end Nat.Partition

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Hook Partitions and Integer-Indexed Binomial Coefficients -/

/-- A partition $\lambda \vdash n$ is a **hook partition** if the second row of its Young diagram
has length at most $1$ (equivalently, $(1, 1) \notin \mathrm{ofPartition}\,\lambda$). -/
def IsHookPartition {n : ℕ} (lam : n.Partition) : Prop :=
  (ofPartition lam).rowLen 1 ≤ 1

/-- Defining equivalence for `IsHookPartition`. -/
theorem isHookPartition_def {n : ℕ} (lam : n.Partition) :
    IsHookPartition lam ↔ (ofPartition lam).rowLen 1 ≤ 1 := by
  rfl

/-- Decidability of `IsHookPartition`. -/
instance instDecidableIsHookPartition {n : ℕ} (lam : n.Partition) :
    Decidable (IsHookPartition lam) :=
  inferInstanceAs (Decidable ((ofPartition lam).rowLen 1 ≤ 1))

/-- Characterization of `IsHookPartition` by exclusion of the cell $(1, 1)$. -/
theorem isHookPartition_iff_notMem {n : ℕ} {lam : n.Partition} :
    IsHookPartition lam ↔ (1, 1) ∉ ofPartition lam := by
  rw [isHookPartition_def, mem_iff_lt_rowLen, not_lt]

/-- Row lengths of a hook partition beyond row $0$ are at most $1$. -/
theorem IsHookPartition.rowLen_le_one {n : ℕ} {lam : n.Partition} (h : IsHookPartition lam)
    {r : ℕ} (hr : 1 ≤ r) : (ofPartition lam).rowLen r ≤ 1 :=
  ((ofPartition lam).rowLen_anti 1 r hr).trans ((isHookPartition_def lam).mp h)

/-- The set $\mathcal{H}(n)$ of hook partitions of $n$. -/
def hookPartitions (n : ℕ) : Set n.Partition :=
  {lam | IsHookPartition lam}

/-- Defining equation for `hookPartitions`. -/
theorem hookPartitions_def (n : ℕ) :
    hookPartitions n = {lam | IsHookPartition lam} := by
  rfl

/-- Membership in `hookPartitions n` unfolds to `IsHookPartition`. -/
@[simp, grind =]
theorem mem_hookPartitions_iff {n : ℕ} {lam : n.Partition} :
    lam ∈ hookPartitions n ↔ IsHookPartition lam := by
  rfl

/-- Decidability of membership in `hookPartitions n`. -/
instance instDecidableMemHookPartitions {n : ℕ} (lam : n.Partition) :
    Decidable (lam ∈ hookPartitions n) :=
  inferInstanceAs (Decidable (IsHookPartition lam))

/-- For every $x < n$, `Nat.Partition.hookPartition n x` satisfies `IsHookPartition`. -/
@[simp]
theorem isHookPartition_hookPartition {n x : ℕ} (hx : x < n) :
    IsHookPartition (Nat.Partition.hookPartition n x) := by
  rw [isHookPartition_def, Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx le_rfl]
  split_ifs <;> omega

/-- For every $x < n$, `Nat.Partition.hookPartition n x` belongs to `hookPartitions n`. -/
theorem hookPartition_mem_hookPartitions {n x : ℕ} (hx : x < n) :
    Nat.Partition.hookPartition n x ∈ hookPartitions n :=
  isHookPartition_hookPartition hx

/-- Every partition of $0$ is a hook partition. -/
@[simp]
theorem hookPartitions_zero : hookPartitions 0 = Set.univ := by
  ext lam
  simp only [Set.mem_univ, iff_true, mem_hookPartitions_iff, isHookPartition_iff_notMem]
  intro hmem
  have hpos : 0 < (ofPartition lam).card := Finset.card_pos.mpr ⟨(1, 1), hmem⟩
  rw [card_ofPartition] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- For any nonempty hook partition $\lambda \vdash n$, row $0$ and column $0$ satisfy
$\lambda_1 + l(\lambda) = n + 1$. -/
theorem IsHookPartition.rowLen_zero_add_colLen_zero {n : ℕ} (hn : 1 ≤ n)
    {lam : n.Partition} (h : IsHookPartition lam) :
    (ofPartition lam).rowLen 0 + (ofPartition lam).colLen 0 = n + 1 := by
  have hcard : (ofPartition lam).card = n := card_ofPartition lam
  have hcol_pos : 1 ≤ (ofPartition lam).colLen 0 := by
    by_contra h0
    have := card_eq_sum_range_rowLen (ofPartition lam) (Nat.eq_zero_of_not_pos h0).le
    simp [hcard] at this
    omega
  obtain ⟨x, hx⟩ : ∃ x, (ofPartition lam).colLen 0 = x + 1 :=
    ⟨(ofPartition lam).colLen 0 - 1, by omega⟩
  have hsum := card_eq_sum_range_rowLen (ofPartition lam) le_rfl
  rw [hcard, hx, sum_range_succ'] at hsum
  have hones : ∑ i ∈ range x, (ofPartition lam).rowLen (i + 1) = x := by
    calc ∑ i ∈ range x, (ofPartition lam).rowLen (i + 1)
        = ∑ _i ∈ range x, 1 := sum_congr rfl fun i hi ↦ le_antisymm
            (h.rowLen_le_one (Nat.le_add_left 1 i))
            (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by
              have := mem_range.mp hi; omega)))
      _ = x := by simp
  omega

/-- Every hook partition $\lambda \in \mathcal{H}(n)$ for $1 \le n$ equals
`Nat.Partition.hookPartition n ((ofPartition lam).colLen 0 - 1)`. -/
theorem IsHookPartition.eq_hookPartition {n : ℕ} (hn : 1 ≤ n) {lam : n.Partition}
    (h : IsHookPartition lam) :
    lam = Nat.Partition.hookPartition n ((ofPartition lam).colLen 0 - 1) := by
  have hrc := h.rowLen_zero_add_colLen_zero hn
  have hr0_pos : 1 ≤ (ofPartition lam).rowLen 0 := by
    by_contra h0
    have hcol0 : (ofPartition lam).colLen 0 = 0 := by
      by_contra hc
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hc))
      omega
    omega
  have hc0_pos : 1 ≤ (ofPartition lam).colLen 0 :=
    lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr hr0_pos)
  set x := (ofPartition lam).colLen 0 - 1
  have hcol : (ofPartition lam).colLen 0 = x + 1 := (Nat.sub_add_cancel hc0_pos).symm
  have hx : x < n := by omega
  apply ofPartition_injective
  apply rowLen_injective
  ext r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hx]
    omega
  · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx hr]
    split_ifs with hrx
    · exact le_antisymm (h.rowLen_le_one hr)
        (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega)))
    · exact rowLen_eq_zero_of_colLen_le (by omega)

/-- For $1 \le n$, $\lambda \in \mathcal{H}(n)$ if and only if $\lambda = (n - x, 1^x)$ for some
$x < n$. -/
theorem mem_hookPartitions_iff_exists_hookPartition {n : ℕ} (hn : 1 ≤ n) {lam : n.Partition} :
    lam ∈ hookPartitions n ↔ ∃ x < n, lam = Nat.Partition.hookPartition n x := by
  constructor
  · intro h
    have hrc := h.rowLen_zero_add_colLen_zero hn
    have hr0_pos : 1 ≤ (ofPartition lam).rowLen 0 := by
      by_contra h0
      have hcol0 : (ofPartition lam).colLen 0 = 0 := by
        by_contra hc
        have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hc))
        omega
      omega
    exact ⟨(ofPartition lam).colLen 0 - 1, by omega, h.eq_hookPartition hn⟩
  · rintro ⟨x, hx, rfl⟩
    exact hookPartition_mem_hookPartitions hx

/-- Injectivity of `Nat.Partition.hookPartition n` on $\{0, \dots, n - 1\}$. -/
theorem hookPartition_injective {n x y : ℕ} (hx : x < n) (hy : y < n)
    (h : Nat.Partition.hookPartition n x = Nat.Partition.hookPartition n y) : x = y := by
  have hc := congrArg (fun p ↦ (ofPartition p).colLen 0) h
  rw [Nat.Partition.colLen_zero_ofPartition_hookPartition hx,
    Nat.Partition.colLen_zero_ofPartition_hookPartition hy] at hc
  omega

/-- For $1 \le n$, $|\mathcal{H}(n)| = n$. -/
theorem natCard_hookPartitions {n : ℕ} (hn : 1 ≤ n) : Nat.card (hookPartitions n) = n := by
  let e : Fin n ≃ hookPartitions n := Equiv.ofBijective
    (fun i ↦ ⟨Nat.Partition.hookPartition n i.1, hookPartition_mem_hookPartitions i.2⟩)
    ⟨fun i j h ↦ Fin.ext (hookPartition_injective i.2 j.2 (Subtype.mk.inj h)),
      fun ⟨lam, hlam⟩ ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition hn).mp hlam
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  simpa using (Nat.card_congr e).symm

/-- Conjugation preserves `IsHookPartition`. -/
@[simp]
theorem isHookPartition_conjugate_iff {n : ℕ} {lam : n.Partition} :
    IsHookPartition lam.conjugate ↔ IsHookPartition lam := by
  simp only [isHookPartition_iff_notMem, ofPartition_conjugate, mem_transpose, Prod.swap_prod_mk]

/-- Conjugation preserves `hookPartitions n`. -/
theorem conj_mem_hookPartitions_iff {n : ℕ} {lam : n.Partition} :
    lam.conjugate ∈ hookPartitions n ↔ lam ∈ hookPartitions n :=
  isHookPartition_conjugate_iff

/-- Casting along $m = n$ preserves `hookPartitions`. -/
theorem cast_mem_hookPartitions_iff {m n : ℕ} (h : m = n) {lam : m.Partition} :
    Equiv.cast (congrArg Nat.Partition h) lam ∈ hookPartitions n ↔ lam ∈ hookPartitions m := by
  subst h; rfl

/-- Integer-indexed binomial coefficient $\binom{t}{y}$ (`main.tex:257`), equal to $0$ whenever
$y < 0$ or $y > t$. -/
def intBinom (t : ℕ) (y : ℤ) : ℕ :=
  if 0 ≤ y then Nat.choose t y.toNat else 0

/-- Defining equation for `intBinom`. -/
theorem intBinom_def (t : ℕ) (y : ℤ) :
    intBinom t y = if 0 ≤ y then Nat.choose t y.toNat else 0 := by
  rfl

/-- `intBinom` on natural-number casts agrees with `Nat.choose`. -/
@[simp, grind =]
theorem intBinom_natCast (t k : ℕ) : intBinom t (k : ℤ) = Nat.choose t k := by
  simp [intBinom_def]

/-- `intBinom t y = 0` for $y < 0$. -/
theorem intBinom_of_neg {t : ℕ} {y : ℤ} (hy : y < 0) : intBinom t y = 0 := by
  rw [intBinom_def, ite_eq_right (not_le.mpr hy)]

/-- `intBinom t y = 0` for $y > t$. -/
theorem intBinom_of_gt {t : ℕ} {y : ℤ} (hy : (t : ℤ) < y) : intBinom t y = 0 := by
  rw [intBinom_def]
  split_ifs with h0
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- At $t = 0$, `intBinom 0 y` is the Kronecker indicator of $y = 0$. -/
@[simp]
theorem intBinom_zero (y : ℤ) : intBinom 0 y = if y = 0 then 1 else 0 := by
  rw [intBinom_def]
  split_ifs with h1 h2
  · subst h2; simp
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · omega
  · rfl

/-- At $t = 1$, `intBinom 1 y` equals $1$ for $y \in \{0, 1\}$ and $0$ otherwise. -/
theorem intBinom_one (y : ℤ) : intBinom 1 y = if y = 0 ∨ y = 1 then 1 else 0 := by
  rw [intBinom_def]
  split_ifs with h0 hor
  · rcases hor with rfl | rfl <;> simp
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · omega
  · rfl

/-- Pascal's identity for `intBinom`: $\binom{t+1}{y} = \binom{t}{y} + \binom{t}{y-1}$ for all
$t \in \mathbb{N}$ and $y \in \mathbb{Z}$. -/
theorem intBinom_succ (t : ℕ) (y : ℤ) :
    intBinom (t + 1) y = intBinom t y + intBinom t (y - 1) := by
  by_cases hy0 : y < 0
  · rw [intBinom_of_neg hy0, intBinom_of_neg hy0, intBinom_of_neg (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, by omega⟩
    cases k with
    | zero =>
      change intBinom (t + 1) ((0 : ℕ) : ℤ) = intBinom t ((0 : ℕ) : ℤ) + intBinom t (-1)
      rw [intBinom_natCast, intBinom_natCast, intBinom_of_neg (by omega : (-1 : ℤ) < 0)]
      simp
    | succ k =>
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [intBinom_natCast, intBinom_natCast, hsub, intBinom_natCast, Nat.choose_succ_succ,
        add_comm]

/-! ### Section 2: Hook Littlewood–Richardson Rules (Lemmas 4.1 & 4.2, Example 4.3) -/

/-- Binary **Lemma 4.1**: if $\lambda \in \mathcal{H}(a + b)$ and $c^\lambda_{\mu \nu} \neq 0$,
then $\mu \in \mathcal{H}(a)$ and $\nu \in \mathcal{H}(b)$. -/
theorem mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero {a b : ℕ}
    {μ : a.Partition} {ν : b.Partition} {lam : (a + b).Partition}
    (hlam : lam ∈ hookPartitions (a + b))
    (hne : TauCeti.littlewoodRichardsonCoeff μ ν lam ≠ 0) :
    μ ∈ hookPartitions a ∧ ν ∈ hookPartitions b := by
  have left_mem : ∀ {a' b' : ℕ} {μ' : a'.Partition} {ν' : b'.Partition}
      {lam' : (a' + b').Partition},
      lam' ∈ hookPartitions (a' + b') → TauCeti.littlewoodRichardsonCoeff μ' ν' lam' ≠ 0 →
      μ' ∈ hookPartitions a' := by
    intro a' b' μ' ν' lam' hlam' hne'
    rw [TauCeti.littlewoodRichardsonCoeff_def] at hne'
    obtain ⟨T⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne')).1
    rw [mem_hookPartitions_iff, isHookPartition_iff_notMem] at hlam' ⊢
    exact fun hm ↦ hlam' (T.1.le hm)
  refine ⟨left_mem hlam hne, left_mem (ν' := μ)
    ((cast_mem_hookPartitions_iff (add_comm a b)).mpr hlam) ?_⟩
  rwa [← littlewoodRichardsonCoeff_comm]

/-- **Lemma 4.1** (`lem: hook-hooks`, `main.tex:259–265`): for any composition $\alpha$ of $n$ and
hook partition $h \in \mathcal{H}(n)$, if $\mathcal{LR}(h; \mu_1, \dots, \mu_k) \neq 0$, then
$\mu_i \in \mathcal{H}(\alpha_i)$ for every $i$. -/
theorem mem_hookPartitions_of_multiLR_ne_zero {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    {h : n.Partition} (hh : h ∈ hookPartitions n) {mu : ∀ i : Fin k, (α i).Partition}
    (hne : multiLR α hα h mu ≠ 0) (i : Fin k) :
    mu i ∈ hookPartitions (α i) := by
  induction k generalizing n with
  | zero => exact i.elim0
  | succ k ih =>
    rw [multiLR_cons] at hne
    obtain ⟨θ, _, hθ⟩ := exists_ne_zero_of_sum_ne_zero hne
    set hab := ((Fin.sum_univ_succ α).symm.trans hα).symm
    have hh' : Equiv.cast (congrArg Nat.Partition hab) h ∈
        hookPartitions (α 0 + ∑ j : Fin k, α j.succ) :=
      (cast_mem_hookPartitions_iff hab).mpr hh
    obtain ⟨h0, hθ_hook⟩ := mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero hh'
      (left_ne_zero_of_mul hθ)
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact ih (fun s ↦ α s.succ) rfl hθ_hook (right_ne_zero_of_mul hθ) j

private theorem rowCount_hookLRTableau_unique {a b x x₁ x₂ : ℕ}
    (hx : x < a + b) (hx₁ : x₁ < a) (hx₂ : x₂ < b)
    (T : TauCeti.LRTableau
      (ofPartition (Nat.Partition.hookPartition a x₁))
      (ofPartition (Nat.Partition.hookPartition (a + b) x))
      (ofPartition (Nat.Partition.hookPartition b x₂))) :
    (x₁ + x₂ = x ∧ ∀ i l, T.1.rowCount i l =
      if i = 0 ∧ l = 0 then b - x₂
      else if x₁ + 1 ≤ i ∧ i ≤ x ∧ l = i - x₁ then 1 else 0) ∨
    (x₁ + x₂ + 1 = x ∧ ∀ i l, T.1.rowCount i l =
      if i = 0 ∧ l = 0 then b - x₂ - 1
      else if x₁ + 1 ≤ i ∧ i ≤ x ∧ l = i - (x₁ + 1) then 1 else 0) := by
  let inner := ofPartition (Nat.Partition.hookPartition a x₁)
  let outer := ofPartition (Nat.Partition.hookPartition (a + b) x)
  let ν := ofPartition (Nat.Partition.hookPartition b x₂)
  have hin0 : inner.rowLen 0 = a - x₁ := Nat.Partition.rowLen_ofPartition_hookPartition_zero hx₁
  have hout0 : outer.rowLen 0 = a + b - x := Nat.Partition.rowLen_ofPartition_hookPartition_zero hx
  have hν0 : ν.rowLen 0 = b - x₂ := Nat.Partition.rowLen_ofPartition_hookPartition_zero hx₂
  have hout_col : outer.colLen 0 = x + 1 := Nat.Partition.colLen_zero_ofPartition_hookPartition hx
  have hν_pos : ∀ l ≥ 1, ν.rowLen l = if l ≤ x₂ then 1 else 0 := fun l hl ↦
    Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx₂ hl
  have hle0 : a - x₁ ≤ a + b - x := by
    have := rowLen_le_of_le T.1.le 0; change inner.rowLen 0 ≤ outer.rowLen 0 at this; omega
  have hle_pos : x₁ ≤ x := by
    by_contra hgt
    have h1 := rowLen_le_of_le T.1.le x₁
    by_cases hx₁0 : x₁ = 0
    · omega
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx₁ (by omega),
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx (by omega),
        ite_eq_left le_rfl, ite_eq_right (by omega)] at h1
      omega
  have hrc0 : ∀ l, T.1.rowCount 0 l = if l = 0 then (a + b - x) - (a - x₁) else 0 := fun l ↦ by
    cases l with
    | zero =>
      rw [ite_eq_left rfl, TauCeti.SkewSemistandardYoungTableau.rowCount_def,
        filter_true_of_mem fun j _ ↦ Nat.le_zero.mp (T.entry_le 0 j),
        Nat.card_Ico, hout0, hin0]
    | succ l =>
      rw [ite_eq_right (Nat.succ_ne_zero l), TauCeti.SkewSemistandardYoungTableau.rowCount_def,
        card_eq_zero, filter_eq_empty_iff]
      intro j _ hTj; have := T.entry_le 0 j; omega
  have hrc_empty : ∀ i, (1 ≤ i ∧ i ≤ x₁) ∨ x < i → ∀ l, T.1.rowCount i l = 0 := by
    intro i hi l
    rcases hi with ⟨h1, h2⟩ | hgt
    · rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def,
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx₁ h1,
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx h1,
        ite_eq_left h2, ite_eq_left (h2.trans hle_pos)]
      simp
    · exact TauCeti.SkewSemistandardYoungTableau.rowCount_eq_zero_of_colLen_le T.1
        (by change outer.colLen 0 ≤ i; omega) l
  have hrow_single : ∀ i, x₁ + 1 ≤ i → i ≤ x → ∀ l,
      T.1.rowCount i l = if T.1 i 0 = l then 1 else 0 := fun i hi1 hi2 l ↦ by
    rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def,
      Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx₁ (by omega),
      Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx (by omega),
      ite_eq_right (by omega), ite_eq_left hi2]
    have h01 : Ico 0 1 = {0} := rfl
    rw [h01, filter_singleton]
    split_ifs <;> simp
  have hcol_strict : ∀ i₁ i₂, x₁ + 1 ≤ i₁ → i₁ < i₂ → i₂ ≤ x → T.1 i₁ 0 < T.1 i₂ 0 := by
    intro i₁ i₂ h1 hlt h2
    refine T.1.col_strict hlt ?_ ?_
    · rw [mem_iff_lt_rowLen, Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx₁ (by omega),
        ite_eq_right (by omega)]; omega
    · rw [mem_iff_lt_rowLen, Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx (by omega),
        ite_eq_left h2]; omega
  have hcont_sum : ∀ l, T.1.content l =
      T.1.rowCount 0 l + ∑ i ∈ Icc (x₁ + 1) x, T.1.rowCount i l := fun l ↦ by
    rw [← TauCeti.SkewSemistandardYoungTableau.sum_range_rowCount_eq_content T.1 l
      (show (ofPartition (Nat.Partition.hookPartition (a + b) x)).colLen 0 ≤ x + 1 from
        le_of_eq hout_col)]
    have hsplit0 : range (x + 1) = insert 0 (Icc 1 x) := by
      ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit0, sum_insert (by simp)]
    congr 1
    have hsplit1 : Icc 1 x = Icc 1 x₁ ∪ Icc (x₁ + 1) x := by
      ext r; simp only [mem_Icc, mem_union]; omega
    rw [hsplit1, sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      rw [mem_Icc] at hr1 hr2; omega)]
    have hz : ∑ r ∈ Icc 1 x₁, T.1.rowCount r l = 0 :=
      sum_eq_zero fun r hr ↦ hrc_empty r (Or.inl (mem_Icc.mp hr)) l
    rw [hz, zero_add]
  have hentry_le_x₂ : ∀ i, x₁ + 1 ≤ i → i ≤ x → T.1 i 0 ≤ x₂ := fun i hi1 hi2 ↦ by
    by_contra hgt
    have hl_ge1 : 1 ≤ T.1 i 0 := by omega
    have hpos : 0 < T.1.content (T.1 i 0) := by
      rw [hcont_sum]
      have hle_s := single_le_sum (f := fun r ↦ T.1.rowCount r (T.1 i 0))
        (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨hi1, hi2⟩)
      rw [hrow_single i hi1 hi2, ite_eq_left rfl] at hle_s
      omega
    rw [T.2.1, hν_pos _ hl_ge1, ite_eq_right (by omega)] at hpos
    omega
  have h0_sum : T.1.content 0 = (a + b - x - (a - x₁)) +
      (if x₁ + 1 ≤ x ∧ T.1 (x₁ + 1) 0 = 0 then 1 else 0) := by
    rw [hcont_sum 0, hrc0 0, ite_eq_left rfl]
    congr 1
    by_cases hP : x₁ + 1 ≤ x ∧ T.1 (x₁ + 1) 0 = 0
    · rw [ite_eq_left hP, sum_eq_single (x₁ + 1)]
      · rw [hrow_single (x₁ + 1) le_rfl hP.1, ite_eq_left hP.2]
      · intro i hi hne
        rw [mem_Icc] at hi
        have hgt0 : 0 < T.1 i 0 := by
          have hlt := hcol_strict (x₁ + 1) i le_rfl (by omega) hi.2
          omega
        rw [hrow_single i hi.1 hi.2, ite_eq_right (by omega)]
      · intro hm; exact absurd (mem_Icc.mpr ⟨le_rfl, hP.1⟩) hm
    · rw [ite_eq_right hP]
      refine sum_eq_zero fun i hi ↦ ?_
      rw [mem_Icc] at hi
      rw [hrow_single i hi.1 hi.2, ite_eq_right]
      intro hi0
      apply hP
      refine ⟨(by omega), ?_⟩
      rcases eq_or_lt_of_le hi.1 with rfl | hlt
      · exact hi0
      · have := hcol_strict (x₁ + 1) i le_rfl hlt hi.2; omega
  have hc0_eq : T.1.content 0 = b - x₂ := by rw [T.2.1]; exact hν0
  rw [hc0_eq] at h0_sum
  by_cases hcase : x₁ + 1 ≤ x ∧ T.1 (x₁ + 1) 0 = 0
  · right
    rw [ite_eq_left hcase] at h0_sum
    have hx_eq : x₁ + x₂ + 1 = x := by omega
    refine ⟨hx_eq, fun i l ↦ ?_⟩
    have hval : ∀ r, x₁ + 1 ≤ r → r ≤ x → T.1 r 0 = r - (x₁ + 1) := fun r hr1 hr2 ↦ by
      have hlo : r - (x₁ + 1) ≤ T.1 r 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr1
        induction d with
        | zero => simp [hcase.2]
        | succ d ih =>
          have hlt := hcol_strict (x₁ + 1 + d) (x₁ + 1 + (d + 1)) (by omega) (by omega) hr2
          have := ih (by omega); omega
      have hhi : T.1 r 0 + (x - r) ≤ x₂ := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr2
        have hstep : ∀ s ≤ d, T.1 r 0 + s ≤ T.1 (r + s) 0 := by
          intro s hs
          induction s with
          | zero => simp
          | succ s ih =>
            have hlt := hcol_strict (r + s) (r + (s + 1)) (by omega) (by omega) (by omega)
            have := ih (by omega); omega
        have := (hstep d le_rfl).trans (hentry_le_x₂ (r + d) (by omega) (by omega))
        omega
      omega
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hrc0 l]; split_ifs <;> omega
    · by_cases hi_mid : x₁ + 1 ≤ i ∧ i ≤ x
      · rw [hrow_single i hi_mid.1 hi_mid.2 l, hval i hi_mid.1 hi_mid.2]
        split_ifs <;> omega
      · rw [hrc_empty i (by omega) l]; split_ifs <;> omega
  · left
    rw [ite_eq_right hcase] at h0_sum
    have hx_eq : x₁ + x₂ = x := by omega
    refine ⟨hx_eq, fun i l ↦ ?_⟩
    have hval : ∀ r, x₁ + 1 ≤ r → r ≤ x → T.1 r 0 = r - x₁ := fun r hr1 hr2 ↦ by
      have h1_ge : 1 ≤ T.1 (x₁ + 1) 0 := by
        have hx1x : x₁ + 1 ≤ x := hr1.trans hr2
        by_contra h0
        exact hcase ⟨hx1x, by omega⟩
      have hlo : r - x₁ ≤ T.1 r 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr1
        induction d with
        | zero => simp [h1_ge]
        | succ d ih =>
          have hlt := hcol_strict (x₁ + 1 + d) (x₁ + 1 + (d + 1)) (by omega) (by omega) hr2
          have := ih (by omega); omega
      have hhi : T.1 r 0 + (x - r) ≤ x₂ := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr2
        have hstep : ∀ s ≤ d, T.1 r 0 + s ≤ T.1 (r + s) 0 := by
          intro s hs
          induction s with
          | zero => simp
          | succ s ih =>
            have hlt := hcol_strict (r + s) (r + (s + 1)) (by omega) (by omega) (by omega)
            have := ih (by omega); omega
        have := (hstep d le_rfl).trans (hentry_le_x₂ (r + d) (by omega) (by omega))
        omega
      omega
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hrc0 l]; split_ifs <;> omega
    · by_cases hi_mid : x₁ + 1 ≤ i ∧ i ≤ x
      · rw [hrow_single i hi_mid.1 hi_mid.2 l, hval i hi_mid.1 hi_mid.2]
        split_ifs <;> omega
      · rw [hrc_empty i (by omega) l]; split_ifs <;> omega

private theorem nonempty_hookLRTableau_shift {a b x x₁ x₂ shift : ℕ}
    (hx : x < a + b) (hx₁ : x₁ < a) (hx₂ : x₂ < b)
    (hs_le : shift ≤ 1) (hx_eq : x = x₁ + x₂ + shift) :
    Nonempty (TauCeti.LRTableau
      (ofPartition (Nat.Partition.hookPartition a x₁))
      (ofPartition (Nat.Partition.hookPartition (a + b) x))
      (ofPartition (Nat.Partition.hookPartition b x₂))) := by
  let inner := ofPartition (Nat.Partition.hookPartition a x₁)
  let outer := ofPartition (Nat.Partition.hookPartition (a + b) x)
  let ν := ofPartition (Nat.Partition.hookPartition b x₂)
  have hin_row : ∀ r, inner.rowLen r = if r = 0 then a - x₁ else if r ≤ x₁ then 1 else 0 := by
    intro r; rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [ite_eq_left rfl]; exact Nat.Partition.rowLen_ofPartition_hookPartition_zero hx₁
    · rw [ite_eq_right hr.ne']; exact Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx₁ hr
  have hout_row : ∀ r, outer.rowLen r = if r = 0 then a + b - x else if r ≤ x then 1 else 0 := by
    intro r; rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [ite_eq_left rfl]; exact Nat.Partition.rowLen_ofPartition_hookPartition_zero hx
    · rw [ite_eq_right hr.ne']; exact Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx hr
  have hν_row : ∀ l, ν.rowLen l = if l = 0 then b - x₂ else if l ≤ x₂ then 1 else 0 := by
    intro l; rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [ite_eq_left rfl]; exact Nat.Partition.rowLen_ofPartition_hookPartition_zero hx₂
    · rw [ite_eq_right hl.ne']; exact Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hx₂ hl
  have hle : inner ≤ outer := le_iff_forall_rowLen_le.mpr fun r ↦ by
    rw [hin_row, hout_row]; split_ifs <;> omega
  let K := x₂ + 1
  let m : ℕ → ℕ → ℕ := fun i l ↦
    if i = 0 ∧ l = 0 then b - x₂ - shift
    else if x₁ + 1 ≤ i ∧ i ≤ x ∧ l + shift = i - x₁ then 1 else 0
  have hsum : ∀ i, ∑ l ∈ range K, m i l = outer.rowLen i - inner.rowLen i := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hout_row 0, hin_row 0, ite_eq_left rfl, ite_eq_left rfl, sum_eq_single 0]
      · dsimp only [m]; rw [ite_eq_left ⟨rfl, rfl⟩]; omega
      · intro l _ hl0; simp [m, hl0]
      · intro hm0; exact absurd (mem_range.mpr (Nat.succ_pos x₂)) hm0
    · rw [hout_row i, hin_row i, ite_eq_right hi.ne', ite_eq_right hi.ne']
      by_cases him : x₁ + 1 ≤ i ∧ i ≤ x
      · set l₀ := i - x₁ - shift
        have hl₀K : l₀ < K := by dsimp [l₀, K]; omega
        have hl₀_eq : l₀ + shift = i - x₁ := by dsimp [l₀]; omega
        rw [sum_eq_single l₀]
        · rw [ite_eq_left him.2, ite_eq_right (by omega : ¬ i ≤ x₁)]
          dsimp only [m]
          rw [ite_eq_right (fun h ↦ hi.ne' h.1), ite_eq_left ⟨him.1, him.2, hl₀_eq⟩]
        · intro l _ hne
          dsimp only [m]
          rw [ite_eq_right (fun h ↦ hi.ne' h.1), ite_eq_right]
          rintro ⟨_, _, heq⟩; apply hne; omega
        · intro hmem; exact absurd (mem_range.mpr hl₀K) hmem
      · rw [sum_eq_zero]
        · split_ifs <;> omega
        · intro l _
          dsimp only [m]
          rw [ite_eq_right (fun h ↦ hi.ne' h.1), ite_eq_right]
          rintro ⟨h1, h2, _⟩; exact him ⟨h1, h2⟩
  have hm_range : ∀ i y, ∑ l ∈ range y, m i l =
      if i = 0 then (if 0 < y then b - x₂ - shift else 0)
      else if x₁ + 1 ≤ i ∧ i ≤ x ∧ i - x₁ - shift < y then 1 else 0 := fun i y ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · simp
      · rw [ite_eq_left hy, sum_eq_single 0 (fun l _ hl0 ↦ by simp [m, hl0])
          (fun h0 ↦ absurd (mem_range.mpr hy) h0)]; simp [m]
    · rw [ite_eq_right hi.ne']
      by_cases hP : x₁ + 1 ≤ i ∧ i ≤ x ∧ i - x₁ - shift < y
      · rw [ite_eq_left hP, sum_eq_single (i - x₁ - shift)]
        · have heq : (i - x₁ - shift) + shift = i - x₁ := by omega
          dsimp only [m]
          rw [ite_eq_right (fun h ↦ hi.ne' h.1), ite_eq_left ⟨hP.1, hP.2.1, heq⟩]
        · intro l _ hne
          dsimp only [m]
          rw [ite_eq_right (fun h ↦ hi.ne' h.1), ite_eq_right]
          rintro ⟨_, _, heq⟩; apply hne; omega
        · intro hm; exact absurd (mem_range.mpr hP.2.2) hm
      · rw [ite_eq_right hP]
        refine sum_eq_zero fun l hl ↦ ?_
        rw [mem_range] at hl
        dsimp only [m]
        rw [ite_eq_right (fun h ↦ hi.ne' h.1), ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        exact hP ⟨h1, h2, by omega⟩
  have hcol : ∀ i y, inner.rowLen (i + 1) + ∑ l ∈ range (y + 1), m (i + 1) l ≤
      inner.rowLen i + ∑ l ∈ range y, m i l := fun i y ↦ by
    rw [hin_row (i + 1), hin_row i, hm_range (i + 1) (y + 1), hm_range i y]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      split_ifs <;> omega
    · simp only [Nat.succ_ne_zero, hipos.ne', ↓reduceIte]
      split_ifs <;> omega
  have hzero : ∀ i l, K ≤ l → m i l = 0 := fun i l hl ↦ by
    dsimp only [m, K] at *; split_ifs <;> omega
  let T := TauCeti.SkewSemistandardYoungTableau.ofRowCount hle K m hsum hcol
  have hrc : ∀ i l, T.rowCount i l = m i l :=
    TauCeti.SkewSemistandardYoungTableau.rowCount_ofRowCount hle hsum hcol hzero
  have hout_col : outer.colLen 0 = x + 1 := Nat.Partition.colLen_zero_ofPartition_hookPartition hx
  have hrow_sum : ∀ r l, ∑ i ∈ range r, m i l =
      (if 0 < r ∧ l = 0 then b - x₂ - shift else 0) +
        (if l + shift = 0 then 0
          else if x₁ + l + shift ≤ x ∧ x₁ + l + shift < r then 1 else 0) := fun r l ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [← add_sum_erase _ _ (mem_range.mpr hr)]
      congr 1
      · simp [m, hr]
      · by_cases hls : l + shift = 0
        · rw [ite_eq_left hls]
          refine sum_eq_zero fun i hi ↦ ?_
          have hi0 : i ≠ 0 := (mem_erase.mp hi).1
          dsimp only [m]
          rw [ite_eq_right (fun h ↦ hi0 h.1), ite_eq_right]
          rintro ⟨h1, _, h3⟩; omega
        · rw [ite_eq_right hls]
          by_cases hQ : x₁ + l + shift ≤ x ∧ x₁ + l + shift < r
          · rw [ite_eq_left hQ, sum_eq_single (x₁ + l + shift)]
            · dsimp only [m]
              rw [ite_eq_right (fun h ↦ by have := h.1; omega),
                ite_eq_left ⟨by omega, hQ.1, by omega⟩]
            · intro i hi hne
              have hi0 : i ≠ 0 := (mem_erase.mp hi).1
              dsimp only [m]
              rw [ite_eq_right (fun h ↦ hi0 h.1), ite_eq_right]
              rintro ⟨_, _, heq⟩; apply hne; omega
            · intro hm
              exact absurd (mem_erase.mpr ⟨by omega, mem_range.mpr hQ.2⟩) hm
          · rw [ite_eq_right hQ]
            refine sum_eq_zero fun i hi ↦ ?_
            obtain ⟨hi0, hir⟩ := mem_erase.mp hi
            rw [mem_range] at hir
            dsimp only [m]
            rw [ite_eq_right (fun h ↦ hi0 h.1), ite_eq_right]
            rintro ⟨h1, h2, h3⟩
            exact hQ ⟨by omega, by omega⟩
  refine ⟨⟨T, funext fun l ↦ ?_, ?_⟩⟩
  · rw [← TauCeti.SkewSemistandardYoungTableau.sum_range_rowCount_eq_content T l
      (show (ofPartition (Nat.Partition.hookPartition (a + b) x)).colLen 0 ≤ x + 1 from
        le_of_eq hout_col)]
    simp_rw [hrc]; rw [hrow_sum (x + 1) l, hν_row l]
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · simp only [Nat.succ_pos, and_true, ↓reduceIte, zero_add]
      split_ifs <;> omega
    · simp only [hlpos.ne', and_false, ↓reduceIte, zero_add]
      split_ifs <;> omega
  · rw [TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]
    intro l r
    simp_rw [hrc]; rw [hrow_sum (r + 1) (l + 1), hrow_sum r l]
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · simp only [Nat.succ_ne_zero, and_false, ↓reduceIte, zero_add, and_true]
      split_ifs <;> omega
    · simp only [Nat.succ_ne_zero, hlpos.ne', and_false, ↓reduceIte, zero_add]
      split_ifs <;> omega

/-- Exact binary Littlewood–Richardson formula on hook partitions: for $x < a + b$, $x_1 < a$, and
$x_2 < b$, $c^{(a+b-x, 1^x)}_{(a-x_1, 1^{x_1}), (b-x_2, 1^{x_2})} = 1$ if
$x_1 + x_2 \in \{x - 1, x\}$ and $0$ otherwise. -/
theorem littlewoodRichardsonCoeff_hookPartition {a b x x₁ x₂ : ℕ}
    (hx : x < a + b) (hx₁ : x₁ < a) (hx₂ : x₂ < b) :
    TauCeti.littlewoodRichardsonCoeff (Nat.Partition.hookPartition a x₁)
      (Nat.Partition.hookPartition b x₂) (Nat.Partition.hookPartition (a + b) x) =
      if x₁ + x₂ = x ∨ x₁ + x₂ + 1 = x then 1 else 0 := by
  rw [TauCeti.littlewoodRichardsonCoeff_def]
  split_ifs with hcond
  · have hne : Nonempty (TauCeti.LRTableau
        (ofPartition (Nat.Partition.hookPartition a x₁))
        (ofPartition (Nat.Partition.hookPartition (a + b) x))
        (ofPartition (Nat.Partition.hookPartition b x₂))) := by
      rcases hcond with h0 | h1
      · exact nonempty_hookLRTableau_shift hx hx₁ hx₂ (shift := 0) (by omega) (by omega)
      · exact nonempty_hookLRTableau_shift hx hx₁ hx₂ (shift := 1) (by omega) (by omega)
    have hsub : Subsingleton (TauCeti.LRTableau
        (ofPartition (Nat.Partition.hookPartition a x₁))
        (ofPartition (Nat.Partition.hookPartition (a + b) x))
        (ofPartition (Nat.Partition.hookPartition b x₂))) :=
      ⟨fun T₁ T₂ ↦ Subtype.ext (TauCeti.SkewSemistandardYoungTableau.eq_of_rowCount_eq fun i l ↦ by
        rcases rowCount_hookLRTableau_unique hx hx₁ hx₂ T₁ with ⟨h1, hr1⟩ | ⟨h1, hr1⟩ <;>
          rcases rowCount_hookLRTableau_unique hx hx₁ hx₂ T₂ with ⟨h2, hr2⟩ | ⟨h2, hr2⟩
        · rw [hr1, hr2]
        · omega
        · omega
        · rw [hr1, hr2])⟩
    exact @Nat.card_unique _ hne hsub
  · refine Nat.card_eq_zero.mpr (Or.inl ⟨fun T ↦ hcond ?_⟩)
    rcases rowCount_hookLRTableau_unique hx hx₁ hx₂ T with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1

private theorem equivCast_hookPartition {m n x : ℕ} (h : m = n) :
    Equiv.cast (congrArg Nat.Partition h) (Nat.Partition.hookPartition m x) =
      Nat.Partition.hookPartition n x := by
  subst h; rfl

/-- **Lemma 4.2** (`lem: diff`, `main.tex:268–278`): for any nonempty composition
$\alpha = (\alpha_1, \dots, \alpha_t)$ of $n$ ($t \ge 1$), hook partition
$h = (n - x, 1^x) \in \mathcal{H}(n)$ ($x < n$), and hook partitions
$h_i = (\alpha_i - x_i, 1^{x_i}) \in \mathcal{H}(\alpha_i)$ ($x_i < \alpha_i$),
$\mathcal{LR}(h; h_1, \dots, h_t) = \binom{t - 1}{x - \sum_{i=1}^t x_i}$. -/
theorem multiLR_hookPartition_eq_intBinom :
    ∀ {t n : ℕ}, 1 ≤ t → ∀ (α : Fin t → ℕ) (hα : ∑ i, α i = n) {x : ℕ}, x < n →
      ∀ {xs : Fin t → ℕ}, (∀ i, xs i < α i) →
      multiLR α hα (Nat.Partition.hookPartition n x)
        (fun i ↦ Nat.Partition.hookPartition (α i) (xs i)) =
        intBinom (t - 1) ((x : ℤ) - ∑ i : Fin t, (xs i : ℤ))
  | 0, _, ht, _, _, _, _, _, _ => absurd ht (by omega)
  | 1, n, _, α, hα, x, hx, xs, hxs => by
      classical
      rw [multiLR_one]
      have h0 : α 0 = n := by simpa using hα
      have hx0 : xs 0 < n := h0 ▸ hxs 0
      rw [equivCast_hookPartition h0]
      simp only [Nat.sub_self, Fin.sum_univ_one, intBinom_zero]
      by_cases heq : x = xs 0
      · subst heq; simp
      · have hne : Nat.Partition.hookPartition n x ≠ Nat.Partition.hookPartition n (xs 0) :=
          fun h ↦ heq (hookPartition_injective hx hx0 h)
        rw [ite_eq_right hne, ite_eq_right (by omega)]
  | t + 2, n, _, α, hα, x, hx, xs, hxs => by
      classical
      let α' : Fin (t + 1) → ℕ := fun j ↦ α j.succ
      let xs' : Fin (t + 1) → ℕ := fun j ↦ xs j.succ
      let m : ℕ := ∑ j : Fin (t + 1), α' j
      have hm_pos : 1 ≤ m := by
        have h0 := hxs 1
        have hle := single_le_sum (f := α') (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
        change α 1 ≤ m at hle; omega
      have hα_split : α 0 + m = n := (Fin.sum_univ_succ α).symm.trans hα
      rw [multiLR_cons, equivCast_hookPartition hα_split.symm]
      have hterm : ∀ θ : m.Partition,
          TauCeti.littlewoodRichardsonCoeff (Nat.Partition.hookPartition (α 0) (xs 0)) θ
            (Nat.Partition.hookPartition (α 0 + m) x) *
            multiLR α' rfl θ (fun j ↦ Nat.Partition.hookPartition (α' j) (xs' j)) =
          (if xs 0 ≤ x ∧ x - xs 0 < m ∧ θ = Nat.Partition.hookPartition m (x - xs 0) then
              intBinom t (((x - xs 0 : ℕ) : ℤ) - ∑ j : Fin (t + 1), (xs' j : ℤ)) else 0) +
          (if xs 0 + 1 ≤ x ∧ x - xs 0 - 1 < m ∧
              θ = Nat.Partition.hookPartition m (x - xs 0 - 1) then
              intBinom t (((x - xs 0 - 1 : ℕ) : ℤ) - ∑ j : Fin (t + 1), (xs' j : ℤ)) else 0) := by
        intro θ
        by_cases hθ : θ ∈ hookPartitions m
        · obtain ⟨z, hz, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition hm_pos).mp hθ
          have hx_ab : x < α 0 + m := hα_split.symm ▸ hx
          rw [littlewoodRichardsonCoeff_hookPartition hx_ab (hxs 0) hz,
            multiLR_hookPartition_eq_intBinom (Nat.succ_pos t) α' rfl hz (fun j ↦ hxs j.succ),
            Nat.succ_sub_one]
          by_cases h1 : xs 0 + z = x
          · have hz_eq : z = x - xs 0 := by omega
            subst hz_eq
            have hnot2 : ¬ (xs 0 + 1 ≤ x ∧ x - xs 0 - 1 < m ∧
                Nat.Partition.hookPartition m (x - xs 0) =
                  Nat.Partition.hookPartition m (x - xs 0 - 1)) := by
              rintro ⟨hge, hlt, heq⟩
              have := hookPartition_injective hz hlt heq; omega
            rw [ite_eq_left (Or.inl h1), one_mul, ite_eq_left ⟨by omega, hz, rfl⟩,
              ite_eq_right hnot2, add_zero]
          · by_cases h2 : xs 0 + z + 1 = x
            · have hz_eq : z = x - xs 0 - 1 := by omega
              subst hz_eq
              have hnot1 : ¬ (xs 0 ≤ x ∧ x - xs 0 < m ∧
                  Nat.Partition.hookPartition m (x - xs 0 - 1) =
                    Nat.Partition.hookPartition m (x - xs 0)) := by
                rintro ⟨_, hlt, heq⟩
                have := hookPartition_injective hz hlt heq; omega
              rw [ite_eq_left (Or.inr h2), one_mul, ite_eq_right hnot1,
                ite_eq_left ⟨by omega, hz, rfl⟩, zero_add]
            · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), zero_mul]
              have hnot1 : ¬ (xs 0 ≤ x ∧ x - xs 0 < m ∧
                  Nat.Partition.hookPartition m z = Nat.Partition.hookPartition m (x - xs 0)) := by
                rintro ⟨hle, hlt, heq⟩
                have := hookPartition_injective hz hlt heq; omega
              have hnot2 : ¬ (xs 0 + 1 ≤ x ∧ x - xs 0 - 1 < m ∧
                  Nat.Partition.hookPartition m z =
                    Nat.Partition.hookPartition m (x - xs 0 - 1)) := by
                rintro ⟨hle, hlt, heq⟩
                have := hookPartition_injective hz hlt heq; omega
              rw [ite_eq_right hnot1, ite_eq_right hnot2, add_zero]
        · have hlr0 : TauCeti.littlewoodRichardsonCoeff (Nat.Partition.hookPartition (α 0) (xs 0))
              θ (Nat.Partition.hookPartition (α 0 + m) x) = 0 := by
            by_contra hne
            exact hθ (mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero
              (hookPartition_mem_hookPartitions (hα_split.symm ▸ hx)) hne).2
          have hnot1 : ¬ (xs 0 ≤ x ∧ x - xs 0 < m ∧
              θ = Nat.Partition.hookPartition m (x - xs 0)) := by
            rintro ⟨_, hlt, rfl⟩; exact hθ (hookPartition_mem_hookPartitions hlt)
          have hnot2 : ¬ (xs 0 + 1 ≤ x ∧ x - xs 0 - 1 < m ∧
              θ = Nat.Partition.hookPartition m (x - xs 0 - 1)) := by
            rintro ⟨_, hlt, rfl⟩; exact hθ (hookPartition_mem_hookPartitions hlt)
          rw [hlr0, zero_mul, ite_eq_right hnot1, ite_eq_right hnot2, add_zero]
      rw [sum_congr rfl fun θ _ ↦ hterm θ, sum_add_distrib]
      let S' : ℤ := ∑ j : Fin (t + 1), (xs' j : ℤ)
      let y : ℤ := (x : ℤ) - ∑ i : Fin (t + 2), (xs i : ℤ)
      have hy_eq : y = (x : ℤ) - (xs 0 : ℤ) - S' := by
        simp only [y, S', xs', Fin.sum_univ_succ]; ring
      have hS'_bound : S' + (t + 1 : ℤ) ≤ (m : ℤ) := by
        have h1 : ∑ j : Fin (t + 1), (xs' j + 1) ≤ ∑ j : Fin (t + 1), α' j :=
          sum_le_sum fun j _ ↦ hxs j.succ
        have h2 : (∑ j : Fin (t + 1), (xs' j + 1) : ℤ) ≤ (m : ℤ) := by exact_mod_cast h1
        simpa [S', sum_add_distrib] using h2
      have hsum1 : (∑ θ : m.Partition,
          if xs 0 ≤ x ∧ x - xs 0 < m ∧ θ = Nat.Partition.hookPartition m (x - xs 0) then
            intBinom t (((x - xs 0 : ℕ) : ℤ) - S') else 0) = intBinom t y := by
        by_cases hc1 : xs 0 ≤ x ∧ x - xs 0 < m
        · rw [sum_eq_single (Nat.Partition.hookPartition m (x - xs 0))
            (fun θ _ hne ↦ ite_eq_right fun h ↦ hne h.2.2)
            (fun hm ↦ absurd (mem_univ _) hm), ite_eq_left ⟨hc1.1, hc1.2, rfl⟩]
          congr 1; omega
        · rw [sum_eq_zero fun θ _ ↦ ite_eq_right fun h ↦ hc1 ⟨h.1, h.2.1⟩]
          by_cases hle : xs 0 ≤ x
          · have hge_m : m ≤ x - xs 0 := by omega
            symm; exact intBinom_of_gt (by omega)
          · symm; exact intBinom_of_neg (by
              have hS'_nn : 0 ≤ S' := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
              omega)
      have hsum2 : (∑ θ : m.Partition,
          if xs 0 + 1 ≤ x ∧ x - xs 0 - 1 < m ∧
              θ = Nat.Partition.hookPartition m (x - xs 0 - 1) then
            intBinom t (((x - xs 0 - 1 : ℕ) : ℤ) - S') else 0) = intBinom t (y - 1) := by
        by_cases hc2 : xs 0 + 1 ≤ x ∧ x - xs 0 - 1 < m
        · rw [sum_eq_single (Nat.Partition.hookPartition m (x - xs 0 - 1))
            (fun θ _ hne ↦ ite_eq_right fun h ↦ hne h.2.2)
            (fun hm ↦ absurd (mem_univ _) hm), ite_eq_left ⟨hc2.1, hc2.2, rfl⟩]
          congr 1; omega
        · rw [sum_eq_zero fun θ _ ↦ ite_eq_right fun h ↦ hc2 ⟨h.1, h.2.1⟩]
          by_cases hle : xs 0 + 1 ≤ x
          · have hge_m : m ≤ x - xs 0 - 1 := by omega
            symm; exact intBinom_of_gt (by omega)
          · symm; exact intBinom_of_neg (by
              have hS'_nn : 0 ≤ S' := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
              omega)
      rw [hsum1, hsum2, show t + 2 - 1 = t + 1 by omega, intBinom_succ]

/-- The support set $V = \{(x, 0)\} \cup \{(y, x - y), (y, x - y - 1) \mid y \in [0, x - 1]\}$ of
**Example 4.3** (`main.tex:289`). -/
def hookRestrictionSet (x : ℕ) : Set (ℕ × ℕ) :=
  {(x, 0)} ∪ {p | ∃ y < x, p = (y, x - y) ∨ p = (y, x - y - 1)}

/-- Defining equation for `hookRestrictionSet`. -/
theorem hookRestrictionSet_def (x : ℕ) :
    hookRestrictionSet x = {(x, 0)} ∪ {p | ∃ y < x, p = (y, x - y) ∨ p = (y, x - y - 1)} := by
  rfl

/-- Characterization of membership in `hookRestrictionSet x` for $1 \le x$. -/
theorem mem_hookRestrictionSet_iff {x t z : ℕ} (hx : 1 ≤ x) :
    (t, z) ∈ hookRestrictionSet x ↔ t + z = x ∨ t + z + 1 = x := by
  rw [hookRestrictionSet_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (h0 | ⟨y, hy, h1 | h2⟩)
    · injection h0 with ht hz; omega
    · injection h1 with ht hz; omega
    · injection h2 with ht hz; omega
  · rintro (hsum | hsum)
    · by_cases ht : t = x
      · exact Or.inl (Prod.ext ht (by omega))
      · exact Or.inr ⟨t, by omega, Or.inl (Prod.ext rfl (by omega))⟩
    · exact Or.inr ⟨t, by omega, Or.inr (Prod.ext rfl (by have := hx; omega))⟩

/-- Decidability of membership in `hookRestrictionSet x`. -/
instance instDecidableMemHookRestrictionSet (x : ℕ) (p : ℕ × ℕ) :
    Decidable (p ∈ hookRestrictionSet x) := by
  cases x with
  | zero =>
    refine decidable_of_iff (p = (0, 0)) ?_
    simp [hookRestrictionSet_def]
  | succ x =>
    exact decidable_of_iff (p.1 + p.2 = x + 1 ∨ p.1 + p.2 + 1 = x + 1)
      (mem_hookRestrictionSet_iff (Nat.succ_pos x)).symm

/-- **Example 4.3** (`main.tex:282–293`): for $n \ge 1$, $1 \le x < 2^n$, $t < 2^{n - 1}$, and
$z < 2^{n - 1}$, the Littlewood–Richardson coefficient
$\mathcal{LR}((2^n - x, 1^x); (2^{n-1} - t, 1^t), (2^{n-1} - z, 1^z))$ equals $1$ if
$(t, z) \in \mathrm{hookRestrictionSet}\, x$ and $0$ otherwise. -/
theorem littlewoodRichardsonCoeff_hookPartition_twoPow {n x t z : ℕ}
    (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hx : x < 2 ^ n)
    (ht : t < 2 ^ (n - 1)) (hz : z < 2 ^ (n - 1)) :
    TauCeti.littlewoodRichardsonCoeff
      (Nat.Partition.hookPartition (2 ^ (n - 1)) t)
      (Nat.Partition.hookPartition (2 ^ (n - 1)) z)
      (Equiv.cast (congrArg Nat.Partition (by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [Nat.pow_succ]; ring))
        (Nat.Partition.hookPartition (2 ^ n) x)) =
      if (t, z) ∈ hookRestrictionSet x then 1 else 0 := by
  have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [Nat.pow_succ]; ring
  rw [equivCast_hookPartition hpow.symm,
    littlewoodRichardsonCoeff_hookPartition (hpow.symm ▸ hx) ht hz]
  by_cases hmem : (t, z) ∈ hookRestrictionSet x
  · rw [ite_eq_left hmem, ite_eq_left ((mem_hookRestrictionSet_iff hx1).mp hmem)]
  · rw [ite_eq_right hmem, ite_eq_right (mt (mem_hookRestrictionSet_iff hx1).mpr hmem)]

/-- **Example 4.3**, $x = 0$ case (`main.tex:301`): for $n \ge 1$, $t < 2^{n - 1}$, and
$z < 2^{n - 1}$, $\mathcal{LR}((2^n); (2^{n-1} - t, 1^t), (2^{n-1} - z, 1^z))$ equals $1$ if
$t = 0 \wedge z = 0$ and $0$ otherwise. -/
theorem littlewoodRichardsonCoeff_hookPartition_zero {n t z : ℕ} (hn : 1 ≤ n)
    (ht : t < 2 ^ (n - 1)) (hz : z < 2 ^ (n - 1)) :
    TauCeti.littlewoodRichardsonCoeff
      (Nat.Partition.hookPartition (2 ^ (n - 1)) t)
      (Nat.Partition.hookPartition (2 ^ (n - 1)) z)
      (Equiv.cast (congrArg Nat.Partition (by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [Nat.pow_succ]; ring))
        (Nat.Partition.hookPartition (2 ^ n) 0)) =
      if t = 0 ∧ z = 0 then 1 else 0 := by
  have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [Nat.pow_succ]; ring
  rw [equivCast_hookPartition hpow.symm,
    littlewoodRichardsonCoeff_hookPartition (by omega) ht hz]
  congr 1; exact propext ⟨by omega, by omega⟩

/-! ### Section 3: Hook Partition Boxes $\bar{\mathcal{B}}_n(t)$, $\Diamond$, and Lemma 5.7 -/

/-- The hook partition box $\bar{\mathcal{B}}_n(t) := \mathcal{B}_n(t) \cap \mathcal{H}(n)$
(`main.tex:352`). -/
def hookBox (n t : ℕ) : Set n.Partition :=
  partitionBox n t ∩ hookPartitions n

/-- Defining equation for `hookBox`. -/
theorem hookBox_def (n t : ℕ) :
    hookBox n t = partitionBox n t ∩ hookPartitions n := by
  rfl

/-- Membership characterization for `hookBox n t`. -/
@[simp, grind =]
theorem mem_hookBox_iff {n t : ℕ} {lam : n.Partition} :
    lam ∈ hookBox n t ↔ lam ∈ partitionBox n t ∧ lam ∈ hookPartitions n := by
  rfl

/-- For $x < n$, $(n - x, 1^x) \in \bar{\mathcal{B}}_n(t) \iff n - t \le x \wedge x + 1 \le t$. -/
theorem hookPartition_mem_hookBox_iff {n t x : ℕ} (hx : x < n) :
    Nat.Partition.hookPartition n x ∈ hookBox n t ↔ n - t ≤ x ∧ x + 1 ≤ t := by
  rw [mem_hookBox_iff, mem_partitionBox_iff,
    Nat.Partition.rowLen_ofPartition_hookPartition_zero hx,
    Nat.Partition.colLen_zero_ofPartition_hookPartition hx]
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨by omega, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, h2⟩, hookPartition_mem_hookPartitions hx⟩⟩

/-- `hookBox n t` is closed under partition conjugation (`main.tex:353`). -/
theorem conj_mem_hookBox_iff {n t : ℕ} {lam : n.Partition} :
    lam.conjugate ∈ hookBox n t ↔ lam ∈ hookBox n t := by
  rw [mem_hookBox_iff, mem_hookBox_iff, conj_mem_partitionBox_iff, conj_mem_hookPartitions_iff]

/-- Casting along $m = n$ preserves `hookBox`. -/
theorem cast_mem_hookBox_iff {m n t : ℕ} (h : m = n) {lam : m.Partition} :
    Equiv.cast (congrArg Nat.Partition h) lam ∈ hookBox n t ↔ lam ∈ hookBox m t := by
  subst h; rfl

/-- Monotonicity of `hookBox n t` in $t$. -/
theorem hookBox_mono {n t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : hookBox n t₁ ⊆ hookBox n t₂ :=
  fun _ ⟨hp, hh⟩ ↦ ⟨partitionBox_mono h hp, hh⟩

/-- At $t = n$, $\bar{\mathcal{B}}_n(n) = \mathcal{H}(n)$. -/
@[simp]
theorem hookBox_self (n : ℕ) : hookBox n n = hookPartitions n := by
  rw [hookBox_def, partitionBox_self, Set.univ_inter]

/-- Cardinality of `hookBox n t` in the active range $n < 2 t$ and $t \le n$:
$|\bar{\mathcal{B}}_n(t)| = 2 t - n$. -/
theorem natCard_hookBox {n t : ℕ} (hn : n < 2 * t) (ht : t ≤ n) :
    Nat.card (hookBox n t) = 2 * t - n := by
  have hn1 : 1 ≤ n := by omega
  let e : {x : ℕ // x ∈ Ico (n - t) t} ≃ hookBox n t := Equiv.ofBijective
    (fun i ↦ ⟨Nat.Partition.hookPartition n i.1, by
      have hi := mem_Ico.mp i.2
      exact (hookPartition_mem_hookBox_iff (by omega)).mpr ⟨hi.1, hi.2⟩⟩)
    ⟨fun i j h ↦ Subtype.ext (hookPartition_injective
        (by have := (mem_Ico.mp i.2).2; omega) (by have := (mem_Ico.mp j.2).2; omega)
        (Subtype.mk.inj h)),
      fun ⟨lam, hbox, hhook⟩ ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition hn1).mp hhook
        have hxt := (hookPartition_mem_hookBox_iff hx).mp ⟨hbox, hhook⟩
        exact ⟨⟨x, mem_Ico.mpr ⟨hxt.1, hxt.2⟩⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico]
  omega

/-- Exact inclusion characterization for `hookBox n` when $n < 2 t_1$ and $t_1 \le n$. -/
theorem hookBox_subset_hookBox_iff {n t₁ t₂ : ℕ} (hn₁ : n < 2 * t₁) (ht₁ : t₁ ≤ n) :
    hookBox n t₁ ⊆ hookBox n t₂ ↔ t₁ ≤ t₂ := by
  refine ⟨fun hsub ↦ ?_, hookBox_mono⟩
  have hmem : Nat.Partition.hookPartition n (t₁ - 1) ∈ hookBox n t₁ :=
    (hookPartition_mem_hookBox_iff (by omega)).mpr ⟨by omega, by omega⟩
  have hmem₂ := (hookPartition_mem_hookBox_iff (by omega)).mp (hsub hmem)
  omega

/-- Injectivity of $t \mapsto \bar{\mathcal{B}}_n(t)$ on $\{t \mid n < 2 t \wedge t \le n\}$. -/
theorem hookBox_eq_hookBox_iff {n t₁ t₂ : ℕ}
    (hn₁ : n < 2 * t₁) (ht₁ : t₁ ≤ n) (hn₂ : n < 2 * t₂) (ht₂ : t₂ ≤ n) :
    hookBox n t₁ = hookBox n t₂ ↔ t₁ = t₂ :=
  ⟨fun heq ↦ le_antisymm
      ((hookBox_subset_hookBox_iff hn₁ ht₁).mp heq.subset)
      ((hookBox_subset_hookBox_iff hn₂ ht₂).mp heq.superset),
    fun h ↦ h ▸ rfl⟩

/-- Binary hook diamond operation $A \Diamond B := (A \star B) \cap \mathcal{H}(a + b)$
(`main.tex:506–509`). -/
def hookDiamond {a b : ℕ} (A : Set a.Partition) (B : Set b.Partition) : Set (a + b).Partition :=
  lrStar A B ∩ hookPartitions (a + b)

/-- Defining equation for `hookDiamond`. -/
theorem hookDiamond_def {a b : ℕ} (A : Set a.Partition) (B : Set b.Partition) :
    hookDiamond A B = lrStar A B ∩ hookPartitions (a + b) := by
  rfl

/-- Membership characterization for `hookDiamond`. -/
@[simp, grind =]
theorem mem_hookDiamond_iff {a b : ℕ} {A : Set a.Partition} {B : Set b.Partition}
    {lam : (a + b).Partition} :
    lam ∈ hookDiamond A B ↔ lam ∈ lrStar A B ∧ lam ∈ hookPartitions (a + b) := by
  rfl

/-- Monotonicity of `hookDiamond` in both arguments. -/
theorem hookDiamond_mono {a b : ℕ} {A₁ A₂ : Set a.Partition} {B₁ B₂ : Set b.Partition}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : hookDiamond A₁ B₁ ⊆ hookDiamond A₂ B₂ :=
  fun _ ⟨hlr, hh⟩ ↦ ⟨lrStar_mono hA hB hlr, hh⟩

/-- Multi-factor hook diamond operation $A_1 \Diamond \cdots \Diamond A_k :=
(A_1 \star \cdots \star A_k) \cap \mathcal{H}(n)$ (`main.tex:537`). -/
def multiHookDiamond {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin k, Set (α i).Partition) : Set n.Partition :=
  multiLRStar α hα A ∩ hookPartitions n

/-- Defining equation for `multiHookDiamond`. -/
theorem multiHookDiamond_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin k, Set (α i).Partition) :
    multiHookDiamond α hα A = multiLRStar α hα A ∩ hookPartitions n := by
  rfl

/-- Membership characterization for `multiHookDiamond`. -/
@[simp, grind =]
theorem mem_multiHookDiamond_iff {k n : ℕ} {α : Fin k → ℕ} {hα : ∑ i, α i = n}
    {A : ∀ i : Fin k, Set (α i).Partition} {lam : n.Partition} :
    lam ∈ multiHookDiamond α hα A ↔
      lam ∈ multiLRStar α hα A ∧ lam ∈ hookPartitions n := by
  rfl

/-- Monotonicity of `multiHookDiamond` in the factor sets. -/
theorem multiHookDiamond_mono {k n : ℕ} {α : Fin k → ℕ} {hα : ∑ i, α i = n}
    {A₁ A₂ : ∀ i : Fin k, Set (α i).Partition} (h : ∀ i, A₁ i ⊆ A₂ i) :
    multiHookDiamond α hα A₁ ⊆ multiHookDiamond α hα A₂ :=
  fun _ ⟨hlr, hh⟩ ↦ ⟨multiLRStar_mono h hlr, hh⟩

/-- Head-tail splitting of `multiHookDiamond` on `Fin (k + 1)` into `hookDiamond` (using Lemma 4.1
on the tail factor). -/
theorem multiHookDiamond_cons {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin (k + 1), Set (α i).Partition) (lam : n.Partition) :
    lam ∈ multiHookDiamond α hα A ↔
      Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam ∈
        hookDiamond (A 0) (multiHookDiamond (fun j ↦ α j.succ) rfl (fun j ↦ A j.succ)) := by
  set hab := ((Fin.sum_univ_succ α).symm.trans hα).symm
  rw [mem_multiHookDiamond_iff, multiLRStar_cons, mem_hookDiamond_iff,
    cast_mem_hookPartitions_iff hab]
  refine and_congr_left fun hlam ↦ ?_
  simp only [mem_lrStar_iff, mem_multiHookDiamond_iff]
  constructor
  · rintro ⟨μ₀, hμ₀, θ, hθ, hpos⟩
    have hlam' : Equiv.cast (congrArg Nat.Partition hab) lam ∈
        hookPartitions (α 0 + ∑ j : Fin k, α j.succ) :=
      (cast_mem_hookPartitions_iff hab).mpr hlam
    exact ⟨μ₀, hμ₀, θ, ⟨hθ, (mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero
      hlam' hpos.ne').2⟩, hpos⟩
  · rintro ⟨μ₀, hμ₀, θ, ⟨hθ, _⟩, hpos⟩
    exact ⟨μ₀, hμ₀, θ, hθ, hpos⟩

/-- At $k = 1$, `multiHookDiamond` transports $A_0 \cap \mathcal{H}(\alpha_0)$ along
$\alpha_0 = n$. -/
theorem multiHookDiamond_one {n : ℕ} (α : Fin 1 → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin 1, Set (α i).Partition) :
    multiHookDiamond α hα A =
      Equiv.cast (congrArg Nat.Partition (by simpa using hα)) ''
        (A 0 ∩ hookPartitions (α 0)) := by
  have h0 : α 0 = n := by simpa using hα
  subst h0; ext lam
  rw [mem_multiHookDiamond_iff, multiLRStar_one]
  simp only [Set.mem_image, Equiv.cast_refl, Equiv.refl_apply, exists_eq_right, Set.mem_inter_iff]

/-- At $k = 2$, `multiHookDiamond ![a, b]` coincides with `hookDiamond`. -/
theorem multiHookDiamond_two {a b : ℕ} (A : Set a.Partition) (B : Set b.Partition) :
    multiHookDiamond ![a, b] (by simp)
        (Fin.cons (α := fun i : Fin 2 ↦ Set (![a, b] i).Partition) A
          (Fin.cons (α := fun i : Fin 1 ↦ Set (![a, b] i.succ).Partition) B
            (fun i ↦ i.elim0))) =
      hookDiamond A B := by
  rw [multiHookDiamond_def, multiLRStar_two, hookDiamond_def]

/-- Natural-number formulation of **Lemma 5.7** (`lem: B-diamond`, `main.tex:511–523`): for
$n < 2 t$, $t \le n$, $n' < 2 t'$, and $t' \le n'$,
$\bar{\mathcal{B}}_n(t) \Diamond \bar{\mathcal{B}}_{n'}(t') = \bar{\mathcal{B}}_{n+n'}(t+t')$. -/
theorem hookBox_hookDiamond_eq_nat {n n' t t' : ℕ}
    (hn : n < 2 * t) (ht : t ≤ n) (hn' : n' < 2 * t') (ht' : t' ≤ n') :
    hookDiamond (hookBox n t) (hookBox n' t') = hookBox (n + n') (t + t') := by
  refine Set.Subset.antisymm ?_ ?_
  · calc hookDiamond (hookBox n t) (hookBox n' t')
        ⊆ hookDiamond (partitionBox n t) (partitionBox n' t') :=
          hookDiamond_mono Set.inter_subset_left Set.inter_subset_left
      _ = lrStar (partitionBox n t) (partitionBox n' t') ∩ hookPartitions (n + n') :=
          hookDiamond_def _ _
      _ = partitionBox (n + n') (t + t') ∩ hookPartitions (n + n') := by
          rw [partitionBox_lrStar_eq_nat hn ht hn' ht']
      _ = hookBox (n + n') (t + t') := (hookBox_def _ _).symm
  · intro lam ⟨hbox, hhook⟩
    rw [← partitionBox_lrStar_eq_nat hn ht hn' ht'] at hbox
    obtain ⟨μ, hμ, ν, hν, hpos⟩ := hbox
    obtain ⟨hμh, hνh⟩ := mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero hhook hpos.ne'
    exact ⟨⟨μ, ⟨hμ, hμh⟩, ν, ⟨hν, hνh⟩, hpos⟩, hhook⟩

/-- **Lemma 5.7** (`lem: B-diamond`, `main.tex:511–523`): for $n/2 < t \le n$ and
$n'/2 < t' \le n'$,
$\bar{\mathcal{B}}_n(t) \Diamond \bar{\mathcal{B}}_{n'}(t') = \bar{\mathcal{B}}_{n+n'}(t+t')$. -/
theorem hookBox_hookDiamond_eq {n n' t t' : ℕ}
    (hn : (n : ℚ) / 2 < (t : ℚ)) (ht : t ≤ n)
    (hn' : (n' : ℚ) / 2 < (t' : ℚ)) (ht' : t' ≤ n') :
    hookDiamond (hookBox n t) (hookBox n' t') = hookBox (n + n') (t + t') := by
  have h1 : n < 2 * t := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm (t : ℚ) 2] at hn; exact_mod_cast hn
  have h2 : n' < 2 * t' := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm (t' : ℚ) 2] at hn'; exact_mod_cast hn'
  exact hookBox_hookDiamond_eq_nat h1 ht h2 ht'

/-- Multi-factor **Lemma 5.7**: for $k \ge 1$, composition $\alpha : \mathrm{Fin}\, k \to
\mathbb{N}$ of $n$, and bounds $t : \mathrm{Fin}\, k \to \mathbb{N}$ with $\alpha_i < 2 t_i$ and
$t_i \le \alpha_i$ for all $i$,
$\bar{\mathcal{B}}_{\alpha_1}(t_1) \Diamond \cdots \Diamond \bar{\mathcal{B}}_{\alpha_k}(t_k) =
\bar{\mathcal{B}}_n(\sum_i t_i)$. -/
theorem multiHookDiamond_hookBox_eq :
    ∀ {k n : ℕ}, 1 ≤ k → ∀ (α : Fin k → ℕ) (hα : ∑ i, α i = n) (t : Fin k → ℕ),
      (∀ i, α i < 2 * t i) → (∀ i, t i ≤ α i) →
      multiHookDiamond α hα (fun i ↦ hookBox (α i) (t i)) = hookBox n (∑ i, t i)
  | 0, _, hk, _, _, _, _, _ => absurd hk (by omega)
  | 1, n, _, α, hα, t, _, _ => by
      rw [multiHookDiamond_one]
      have h0 : α 0 = n := by simpa using hα
      subst h0; ext lam
      simp [hookBox_def]
  | k + 2, n, _, α, hα, t, hlo, hhi => by
      set n' := ∑ j : Fin (k + 1), α j.succ
      set T' := ∑ j : Fin (k + 1), t j.succ
      have ih := multiHookDiamond_hookBox_eq (Nat.succ_pos k)
        (fun j : Fin (k + 1) ↦ α j.succ) rfl (fun j ↦ t j.succ)
        (fun j ↦ hlo j.succ) (fun j ↦ hhi j.succ)
      have hn'_lt : n' < 2 * T' := by
        calc n' = ∑ j : Fin (k + 1), α j.succ := rfl
          _ < ∑ j : Fin (k + 1), 2 * t j.succ :=
              sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ hlo j.succ
          _ = 2 * T' := (mul_sum _ _ _).symm
      have hT'_le : T' ≤ n' := sum_le_sum fun j _ ↦ hhi j.succ
      ext lam
      rw [multiHookDiamond_cons, ih, hookBox_hookDiamond_eq_nat (hlo 0) (hhi 0) hn'_lt hT'_le,
        cast_mem_hookBox_iff ((Fin.sum_univ_succ α).symm.trans hα).symm, Fin.sum_univ_succ]

/-! ### Section 4: Murnaghan–Nakayama $n$-Cycle Evaluation on Specht Characters -/

private theorem isRimHook_bot_iff {n : ℕ} (hn : 1 ≤ n) (μ : n.Partition) :
    (ofPartition μ).IsRimHook ⊥ ↔ μ ∈ hookPartitions n := by
  let D := ofPartition μ
  have hD_card : D.card = n := card_ofPartition μ
  have hD_ne : (⊥ : YoungDiagram) ≠ D := fun h ↦ by
    have hc : (⊥ : YoungDiagram).card = D.card := congrArg YoungDiagram.card h
    have hbotc : (⊥ : YoungDiagram).card = 0 := by change (⊥ : YoungDiagram).cells.card = 0; simp
    omega
  constructor
  · intro hrh
    rw [mem_hookPartitions_iff, isHookPartition_iff_notMem]
    intro h11
    have h00 : (0, 0) ∈ D := D.up_left_mem (Nat.zero_le 1) (Nat.zero_le 1) h11
    have h0bot : (0, 0) ∉ (⊥ : YoungDiagram) := by simp
    have h1bot : (1, 1) ∈ (⊥ : YoungDiagram) := hrh.mem_succ_succ_of_notMem h00 h0bot h11
    simp at h1bot
  · intro hhook
    refine ⟨bot_le, hD_ne, ?_, ?_⟩
    · refine ⟨fun i hi j hj k ⟨hik, hkj⟩ ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, rowLen_bot] at hi hj ⊢
      exact mem_iff_lt_rowLen.mp (D.up_left_mem hkj le_rfl (mem_iff_lt_rowLen.mpr hj))
    · intro i _ hi'
      rw [rowLen_bot] at hi' ⊢
      rw [zero_add]
      exact le_antisymm (hhook.rowLen_le_one (Nat.le_add_left 1 i)) hi'

private theorem rimHookHeight_bot_ofPartition {n : ℕ} (hn : 1 ≤ n) (μ : n.Partition) :
    (ofPartition μ).rimHookHeight ⊥ = (ofPartition μ).colLen 0 - 1 := by
  have hc : 1 ≤ (ofPartition μ).colLen 0 := by
    by_contra h0
    have hcard := card_eq_sum_range_rowLen (ofPartition μ) (Nat.eq_zero_of_not_pos h0).le
    rw [card_ofPartition] at hcard; simp at hcard; omega
  have hrows : (ofPartition μ).rimHookRows ⊥ = Icc 0 ((ofPartition μ).colLen 0 - 1) := by
    ext i
    rw [mem_rimHookRows, rowLen_bot, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_Icc]
    omega
  rw [rimHookHeight_eq_sub hrows, Nat.sub_zero]

private theorem spechtChar_zero_eq_one (τ : (0 : ℕ).Partition) (π' : Equiv.Perm (Fin 0)) :
    TauCeti.spechtChar τ π' = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [← TauCeti.character_spechtModuleℂ_intCast, Int.cast_one]
  have hπ' : π' = 1 := Subsingleton.elim _ _
  subst hπ'
  have hdef : (default : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  have h := TauCeti.ClassFunction.characterPairing_ofFDRep_self (TauCeti.spechtModuleℂ τ)
  rw [TauCeti.ClassFunction.characterPairing_ofFDRep, Nat.card_perm, Nat.card_fin,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique, hdef, inv_one,
    FDRep.char_one, ← Nat.cast_mul, Nat.cast_eq_one, mul_eq_one] at h
  rw [FDRep.char_one, h.1, Nat.cast_one]

/-- **Murnaghan–Nakayama evaluation on an $n$-cycle** (\cite[2.4.7]{JK}): for $1 \le n$, any
partition $\mu \vdash n$, and any permutation $\pi \in \mathfrak{S}_n$ of cycle type $(n)$
(`π.partition.parts = {n}`), $\chi^\mu(\pi) = (-1)^{l(\mu) - 1}$ if $\mu \in \mathcal{H}(n)$ and
$0$ otherwise. -/
theorem spechtChar_of_cycleType_singleton {n : ℕ} (hn : 1 ≤ n) (μ : n.Partition)
    (π : Equiv.Perm (Fin n)) (hπ : π.partition.parts = {n}) :
    TauCeti.spechtChar μ π =
      if μ ∈ hookPartitions n then (-1 : ℤ) ^ ((ofPartition μ).colLen 0 - 1) else 0 := by
  classical
  have h0parts : (1 : Equiv.Perm (Fin 0)).partition.parts = 0 :=
    Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
      have hpos := (1 : Equiv.Perm (Fin 0)).partition.parts_pos ha
      have hle := Multiset.le_sum_of_mem ha
      rw [(1 : Equiv.Perm (Fin 0)).partition.parts_sum, Fintype.card_fin] at hle
      omega
  have hπ' : π.partition.parts = n ::ₘ (1 : Equiv.Perm (Fin 0)).partition.parts := by
    rw [hπ, h0parts]; rfl
  rw [TauCeti.spechtChar_eq_sum_rimHook μ π (1 : Equiv.Perm (Fin 0)) hπ', sum_filter,
    Fintype.sum_unique]
  have hbot : ofPartition (default : (0 : ℕ).Partition) = ⊥ := by
    ext c
    simp only [cells_bot, notMem_empty, iff_false]
    intro hc
    have hpos : 0 < (ofPartition (default : (0 : ℕ).Partition)).card := card_pos.mpr ⟨c, hc⟩
    rw [card_ofPartition] at hpos
    exact Nat.lt_irrefl 0 hpos
  rw [hbot, spechtChar_zero_eq_one, mul_one, rimHookHeight_bot_ofPartition hn]
  by_cases hh : μ ∈ hookPartitions n
  · rw [ite_eq_left ((isRimHook_bot_iff hn μ).mpr hh), ite_eq_left hh]
  · rw [ite_eq_right (mt (isRimHook_bot_iff hn μ).mp hh), ite_eq_right hh]

/-- **Murnaghan–Nakayama $n$-cycle evaluation on a hook partition** (\cite[2.4.7]{JK},
`main.tex:247`): for $x < n$ and $\pi \in \mathfrak{S}_n$ of cycle type $(n)$,
$\chi^{(n - x, 1^x)}(\pi) = (-1)^x$. -/
theorem spechtChar_hookPartition_of_cycleType_singleton {n x : ℕ} (hx : x < n)
    (π : Equiv.Perm (Fin n)) (hπ : π.partition.parts = {n}) :
    TauCeti.spechtChar (Nat.Partition.hookPartition n x) π = (-1 : ℤ) ^ x := by
  rw [spechtChar_of_cycleType_singleton (by omega) _ π hπ,
    ite_eq_left (hookPartition_mem_hookPartitions hx),
    Nat.Partition.colLen_zero_ofPartition_hookPartition hx, Nat.add_sub_cancel]

/-- Complex Specht character evaluation on an $n$-cycle: $\chi_{\mathbb{C}}^\mu(\pi) =
(-1)^{l(\mu) - 1}$ if $\mu \in \mathcal{H}(n)$ and $0$ otherwise. -/
theorem character_spechtModuleℂ_of_cycleType_singleton {n : ℕ} (hn : 1 ≤ n) (μ : n.Partition)
    (π : Equiv.Perm (Fin n)) (hπ : π.partition.parts = {n}) :
    (TauCeti.spechtModuleℂ μ).character π =
      if μ ∈ hookPartitions n then (-1 : ℂ) ^ ((ofPartition μ).colLen 0 - 1) else 0 := by
  rw [TauCeti.character_spechtModuleℂ_intCast, spechtChar_of_cycleType_singleton hn μ π hπ]
  split_ifs <;> simp

/-- Complex Specht character evaluation of $(n - x, 1^x)$ on an $n$-cycle:
$\chi_{\mathbb{C}}^{(n - x, 1^x)}(\pi) = (-1)^x$. -/
theorem character_spechtModuleℂ_hookPartition_of_cycleType_singleton {n x : ℕ} (hx : x < n)
    (π : Equiv.Perm (Fin n)) (hπ : π.partition.parts = {n}) :
    (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n x)).character π = (-1 : ℂ) ^ x := by
  rw [TauCeti.character_spechtModuleℂ_intCast,
    spechtChar_hookPartition_of_cycleType_singleton hx π hπ]
  simp

end Papers.arxiv_2301_07580
