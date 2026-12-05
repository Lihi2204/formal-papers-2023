module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.BinaryAbacus
public import Papers.arxiv_2312_02933.SelfConjugate

import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Data.Fin.Rev

/-!
# Pétréolle's Refined Littlewood Decomposition on Self-Conjugate Partitions

This module establishes transposition equivariance of the Littlewood decomposition $\phi_t$,
Pétréolle's theorem (`\label{LD}`, `(SC1)`–`(SC4)`) restricting $\phi_t$ to self-conjugate
partitions, the resulting bijections for even and odd $t$, and the Section 2 example witness on
$\lambda = (7, 7, 5, 4, 3, 2, 2) \vdash 30$ with $t = 4$ from Amdeberhan–Andrews–Ono–Singh,
*Hook lengths in self-conjugate partitions* (`arXiv:2312.02933`).

## Main declarations

- `Papers.arxiv_2312_02933.littlewoodRunner_transpose`,
  `Papers.arxiv_2312_02933.shiftedBetaSet_transpose_neg_sub_one`,
  `Papers.arxiv_2312_02933.littlewoodEquiv_transpose_fst`,
  `Papers.arxiv_2312_02933.littlewoodEquiv_transpose_snd`,
  `Papers.arxiv_2312_02933.transpose_eq_self_iff_littlewood`: transposition equivariance of
  $\phi_t$ and self-conjugacy characterization.
- `Papers.arxiv_2312_02933.littlewood_selfConj_core`,
  `Papers.arxiv_2312_02933.littlewood_selfConj_quotient_rev`,
  `Papers.arxiv_2312_02933.littlewood_selfConj_quotient_mid`,
  `Papers.arxiv_2312_02933.littlewood_selfConj_card_even`,
  `Papers.arxiv_2312_02933.littlewood_selfConj_card_odd`,
  `Papers.arxiv_2312_02933.littlewood_selfConj_hookCount_even`,
  `Papers.arxiv_2312_02933.littlewood_selfConj_hookCount_odd`,
  `Papers.arxiv_2312_02933.selfConjLittlewoodEquivEven`,
  `Papers.arxiv_2312_02933.selfConjLittlewoodEquivOdd`,
  `Papers.arxiv_2312_02933.card_selfConjLittlewoodEquivEven`,
  `Papers.arxiv_2312_02933.card_selfConjLittlewoodEquivOdd`,
  `Papers.arxiv_2312_02933.hookCount_selfConjLittlewoodEquivEven`,
  `Papers.arxiv_2312_02933.hookCount_selfConjLittlewoodEquivOdd`: all clauses `(SC1)`–`(SC4)` of
  Pétréolle's theorem and the restricted bijections for even and odd $t$.
- `Papers.arxiv_2312_02933.littlewood_example_sevenSevenFiveFourThreeTwoTwo`: concrete witness
  for $\lambda = (7, 7, 5, 4, 3, 2, 2)$ and $t = 4$.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex` (Section 2,
`arXiv:2312.02933`):

- `\label{LD}`: `littlewood_selfConj_core` (`(SC1)`), `littlewood_selfConj_quotient_rev`
  (`(SC2)`), `littlewood_selfConj_quotient_mid` (`(SC2')`), `littlewood_selfConj_card_even` and
  `littlewood_selfConj_card_odd` (`(SC3)`), `littlewood_selfConj_hookCount_even` and
  `littlewood_selfConj_hookCount_odd` (`(SC4)`), together with `selfConjLittlewoodEquivEven` and
  `selfConjLittlewoodEquivOdd`.
- Section 2 Example (`SCyoung`, `binary`, `LDyoung`):
  `littlewood_example_sevenSevenFiveFourThreeTwoTwo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02933

open scoped BigOperators

/-! ### Transposition Equivariance and Pétréolle's Theorem -/

/-- **Transposition reflection on Littlewood runners**: for $1 \le t$ and $k \in \mathrm{Fin}\, t$,
$q \in \mathcal{L}_{t, k}(\mu^t) \iff -q - 1 \notin \mathcal{L}_{t, t - 1 - k}(\mu)$. -/
theorem littlewoodRunner_transpose (t : ℕ) (μ : YoungDiagram) (k : Fin t) (q : ℤ) :
    q ∈ littlewoodRunner t μ.transpose k.1 ↔ -q - 1 ∉ littlewoodRunner t μ k.rev.1 := by
  rw [mem_littlewoodRunner_iff, mem_littlewoodRunner_iff, mem_shiftedBetaSet_neg_one_transpose_iff]
  have hrev : (k.rev.1 : ℤ) = (t : ℤ) - 1 - (k.1 : ℤ) := by rw [Fin.val_rev]; have := k.2; omega
  rw [show -((t : ℤ) * q + (k.1 : ℤ)) - 1 = (t : ℤ) * (-q - 1) + (k.rev.1 : ℤ) by rw [hrev]; ring]

/-- **Complement-reflection of shifted $\beta$-sets**: reflecting and complementing
$\mathcal{B}_c(\nu)$ across $-1/2$ yields $\mathcal{B}_{-c - 2}(\nu^t)$. -/
theorem shiftedBetaSet_transpose_neg_sub_one (ν : YoungDiagram) (c : ℤ) :
    {q : ℤ | -q - 1 ∉ ν.shiftedBetaSet c} = ν.transpose.shiftedBetaSet (-c - 2) := by
  ext q; simp only [Set.mem_ofPred_eq]
  have hshift : ∀ (μ : YoungDiagram) (a x : ℤ),
      x ∈ μ.shiftedBetaSet a ↔ x - a - 1 ∈ μ.shiftedBetaSet (-1) := fun μ a x ↦ by
    simp only [YoungDiagram.mem_shiftedBetaSet_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩
  rw [hshift ν c (-q - 1), hshift ν.transpose (-c - 2) q, mem_shiftedBetaSet_neg_one_transpose_iff,
    show -(q - (-c - 2) - 1) - 1 = -q - 1 - c - 1 by ring]

private theorem littlewoodEquiv_transpose_eq (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    littlewoodEquiv t ht μ.transpose =
      (⟨(littlewoodEquiv t ht μ).1.1.transpose,
          YoungDiagram.isCore_transpose_iff.mpr (littlewoodEquiv t ht μ).1.2⟩,
        fun k : Fin t ↦ ((littlewoodEquiv t ht μ).2 k.rev).transpose) := by
  rw [littlewoodEquiv_eq_iff]
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
  refine ⟨fun k ↦ -(littlewoodCharge t ht μ k.rev) - 2, fun k ↦ ?_, fun k ↦ ?_⟩
  · ext q
    rw [littlewoodRunner_transpose t μ k q, littlewoodRunner_eq_shiftedBetaSet t ht μ k.rev]
    exact Set.ext_iff.mp (shiftedBetaSet_transpose_neg_sub_one _ _) q
  · ext q
    rw [littlewoodRunner_transpose t (littlewoodEquiv t ht μ).1.1 k q,
      littlewoodRunner_core_eq_shiftedBetaSet_bot t ht μ k.rev]
    simpa [hbot] using Set.ext_iff.mp
      (shiftedBetaSet_transpose_neg_sub_one ⊥ (littlewoodCharge t ht μ k.rev)) q

/-- **Transposition equivariance of the Littlewood $t$-core**: the $t$-core of $\mu^t$ is the
transpose of the $t$-core of `μ`. -/
@[grind =]
theorem littlewoodEquiv_transpose_fst (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    (littlewoodEquiv t ht μ.transpose).1.1 = (littlewoodEquiv t ht μ).1.1.transpose :=
  congrArg (fun x ↦ x.1.1) (littlewoodEquiv_transpose_eq t ht μ)

/-- **Transposition equivariance of the Littlewood $t$-quotient**: the $k$-th quotient diagram of
$\mu^t$ is the transpose of the $(t - 1 - k)$-th quotient diagram of `μ`. -/
@[simp, grind =]
theorem littlewoodEquiv_transpose_snd (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (k : Fin t) :
    (littlewoodEquiv t ht μ.transpose).2 k = ((littlewoodEquiv t ht μ).2 k.rev).transpose :=
  congrFun (congrArg Prod.snd (littlewoodEquiv_transpose_eq t ht μ)) k

/-- **Self-conjugacy characterization under the Littlewood decomposition**: for $1 \le t$, a Young
diagram `μ` is self-conjugate if and only if its $t$-core is self-conjugate and its $t$-quotient
satisfies $\nu^{(k)} = (\nu^{(t - 1 - k)})^t$ for all $k \in \mathrm{Fin}\, t$. -/
theorem transpose_eq_self_iff_littlewood (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    IsSelfConjugateDiagram μ ↔
      IsSelfConjugateDiagram (littlewoodEquiv t ht μ).1.1 ∧
      ∀ k : Fin t, (littlewoodEquiv t ht μ).2 k = ((littlewoodEquiv t ht μ).2 k.rev).transpose := by
  simp only [isSelfConjugateDiagram_iff]
  refine ⟨fun hsc ↦ ⟨by rw [← littlewoodEquiv_transpose_fst t ht μ, hsc],
    fun k ↦ by rw [← littlewoodEquiv_transpose_snd t ht μ k, hsc]⟩, fun ⟨hcore, hquot⟩ ↦ ?_⟩
  apply (littlewoodEquiv t ht).injective
  exact Prod.ext (Subtype.ext (by rw [littlewoodEquiv_transpose_fst t ht μ, hcore]))
    (funext fun k ↦ by rw [littlewoodEquiv_transpose_snd t ht μ k, ← hquot k])

/-- **Pétréolle's Theorem, `(SC1)`**: for $1 \le t$, the Littlewood $t$-core of a self-conjugate
Young diagram is a self-conjugate $t$-core. -/
theorem littlewood_selfConj_core (t : ℕ) (ht : 1 ≤ t) {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) :
    IsSelfConjugateDiagram (littlewoodEquiv t ht μ).1.1 ∧
      (littlewoodEquiv t ht μ).1.1.IsCore t :=
  ⟨((transpose_eq_self_iff_littlewood t ht μ).mp hμ).1, (littlewoodEquiv t ht μ).1.2⟩

/-- **Pétréolle's Theorem, `(SC2)`**: for $1 \le t$, the $t$-quotient of a self-conjugate Young
diagram satisfies $\nu^{(j)} = (\nu^{(t - 1 - j)})^t$ for every $j \in \mathrm{Fin}\, t$ (in
particular for $0 \le j < \lfloor t / 2 \rfloor$). -/
theorem littlewood_selfConj_quotient_rev (t : ℕ) (ht : 1 ≤ t) {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) (j : Fin t) :
    (littlewoodEquiv t ht μ).2 j = ((littlewoodEquiv t ht μ).2 j.rev).transpose :=
  ((transpose_eq_self_iff_littlewood t ht μ).mp hμ).2 j

/-- **Pétréolle's Theorem, `(SC2')`**: when $t$ is odd, the middle quotient diagram
$\nu^{((t - 1) / 2)}$ of a self-conjugate Young diagram is self-conjugate. -/
theorem littlewood_selfConj_quotient_mid {t : ℕ} (hodd : Odd t) {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) :
    IsSelfConjugateDiagram
      ((littlewoodEquiv t (by obtain ⟨m, rfl⟩ := hodd; omega) μ).2
        ⟨(t - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩) := by
  have ht : 1 ≤ t := by obtain ⟨m, rfl⟩ := hodd; omega
  let mid : Fin t := ⟨(t - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩
  have hrev : mid.rev = mid := by
    ext; simp only [mid, Fin.val_rev]; obtain ⟨m, rfl⟩ := hodd; omega
  have h := littlewood_selfConj_quotient_rev t ht hμ mid
  rw [hrev] at h
  exact h.symm

private theorem sum_fin_even_split {t : ℕ} (heven : Even t) (f : Fin t → ℕ)
    (hsym : ∀ k : Fin t, f k = f k.rev) :
    ∑ k : Fin t, f k =
      2 * ∑ i : Fin (t / 2), f ⟨i.1, by obtain ⟨m, rfl⟩ := heven; omega⟩ := by
  obtain ⟨m, rfl⟩ := heven
  let e : Fin (m + m) ≃ Fin m ⊕ Fin m :=
    { toFun := fun k ↦ if h : k.1 < m then Sum.inl ⟨k.1, h⟩
        else Sum.inr ⟨(m + m) - 1 - k.1, by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => ⟨(m + m) - 1 - i.1, by omega⟩
      left_inv := fun k ↦ by
        ext; by_cases h : k.1 < m <;> [simp [h]; (simp only [h, ↓reduceDIte]; omega)]
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.2]
        | inr i =>
          have hnot : ¬ ((m + m) - 1 - i.1 < m) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp only; omega }
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_sum_type]
  have hright : ∑ i : Fin m, f (e.symm (Sum.inr i)) = ∑ i : Fin m, f (e.symm (Sum.inl i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hrev : (e.symm (Sum.inl i)).rev = e.symm (Sum.inr i) := by
        ext; simp only [e, Equiv.coe_fn_symm_mk, Fin.val_rev]; omega
      rw [← hrev, ← hsym]
  rw [hright, ← two_mul]
  exact congrArg (2 * ·) (Fintype.sum_equiv (finCongr (by omega : m = (m + m) / 2)) _ _ fun _ ↦ rfl)

private theorem sum_fin_odd_split {t : ℕ} (hodd : Odd t) (f : Fin t → ℕ)
    (hsym : ∀ k : Fin t, f k = f k.rev) :
    ∑ k : Fin t, f k =
      2 * ∑ i : Fin ((t - 1) / 2), f ⟨i.1, by obtain ⟨m, rfl⟩ := hodd; omega⟩ +
        f ⟨(t - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩ := by
  obtain ⟨m, rfl⟩ := hodd
  let e : Fin (2 * m + 1) ≃ (Fin m ⊕ Fin m) ⊕ Unit :=
    { toFun := fun k ↦
        if h1 : k.1 < m then Sum.inl (Sum.inl ⟨k.1, h1⟩)
        else if h2 : k.1 = m then Sum.inr ()
        else Sum.inl (Sum.inr ⟨(2 * m + 1) - 1 - k.1, by omega⟩)
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
        | Sum.inl (Sum.inr i) => ⟨(2 * m + 1) - 1 - i.1, by omega⟩
        | Sum.inr () => ⟨m, by omega⟩
      left_inv := fun k ↦ by
        ext
        by_cases h1 : k.1 < m
        · simp [h1]
        · by_cases h2 : k.1 = m <;> [simp [h2]; (simp only [h1, h2, ↓reduceDIte]; omega)]
      right_inv := fun s ↦ by
        rcases s with (i | i) | u
        · simp [i.2]
        · have h1 : ¬ ((2 * m + 1) - 1 - i.1 < m) := by omega
          have h2 : ¬ ((2 * m + 1) - 1 - i.1 = m) := by omega
          simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq]; ext; dsimp only; omega
        · cases u; simp }
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (fun u : Unit ↦ f (e.symm (Sum.inr u)))]
  have hright : ∑ i : Fin m, f (e.symm (Sum.inl (Sum.inr i))) =
      ∑ i : Fin m, f (e.symm (Sum.inl (Sum.inl i))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hrev : (e.symm (Sum.inl (Sum.inl i))).rev = e.symm (Sum.inl (Sum.inr i)) := by
        ext; simp only [e, Equiv.coe_fn_symm_mk, Fin.val_rev]; omega
      rw [← hrev, ← hsym]
  rw [hright, ← two_mul]
  refine congrArg₂ (· + ·)
    (congrArg (2 * ·)
      (Fintype.sum_equiv (finCongr (by omega : m = (2 * m + 1 - 1) / 2)) _ _ fun _ ↦ rfl))
    (congrArg f (Fin.ext (by dsimp [e]; omega)))

/-- **Pétréolle's Theorem, `(SC3)` (even $t$)**: for even $t \ge 1$ and self-conjugate `μ`,
$|\mu| = |\omega| + 2 t \sum_{i = 0}^{t / 2 - 1} |\nu^{(i)}|$. -/
theorem littlewood_selfConj_card_even (t : ℕ) (ht : 1 ≤ t) (heven : Even t) {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) :
    μ.card = (littlewoodEquiv t ht μ).1.1.card +
      2 * t * ∑ i : Fin (t / 2),
        ((littlewoodEquiv t ht μ).2 ⟨i.1, by obtain ⟨m, rfl⟩ := heven; omega⟩).card := by
  rw [card_eq_card_littlewoodCore_add t ht μ, sum_fin_even_split heven _ fun k ↦ by
    rw [littlewood_selfConj_quotient_rev t ht hμ k, YoungDiagram.card_transpose]]
  ring

/-- **Pétréolle's Theorem, `(SC3)` (odd $t$)**: for odd $t$ and self-conjugate `μ`,
$|\mu| = |\omega| + 2 t \sum_{i = 0}^{(t - 3) / 2} |\nu^{(i)}| + t |\nu^{((t - 1) / 2)}|$. -/
theorem littlewood_selfConj_card_odd {t : ℕ} (hodd : Odd t) {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) :
    μ.card = (littlewoodEquiv t (by obtain ⟨m, rfl⟩ := hodd; omega) μ).1.1.card +
      2 * t * ∑ i : Fin ((t - 1) / 2),
        ((littlewoodEquiv t (by obtain ⟨m, rfl⟩ := hodd; omega) μ).2
          ⟨i.1, by obtain ⟨m, rfl⟩ := hodd; omega⟩).card +
      t * ((littlewoodEquiv t (by obtain ⟨m, rfl⟩ := hodd; omega) μ).2
        ⟨(t - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩).card := by
  have ht : 1 ≤ t := by obtain ⟨m, rfl⟩ := hodd; omega
  rw [card_eq_card_littlewoodCore_add t ht μ, sum_fin_odd_split hodd _ fun k ↦ by
    rw [littlewood_selfConj_quotient_rev t ht hμ k, YoungDiagram.card_transpose]]
  ring

/-- **Pétréolle's Theorem, `(SC4)` hook-count formula (even $t$)**: for even $t \ge 1$, any
$m \in \N$, and self-conjugate `μ`, $n_{t m}(\mu) = 2 \sum_{i = 0}^{t / 2 - 1} n_m(\nu^{(i)})$. -/
theorem littlewood_selfConj_hookCount_even (t : ℕ) (ht : 1 ≤ t) (heven : Even t) {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) (m : ℕ) :
    μ.hookCount (t * m) =
      2 * ∑ i : Fin (t / 2),
        ((littlewoodEquiv t ht μ).2 ⟨i.1, by obtain ⟨k, rfl⟩ := heven; omega⟩).hookCount m := by
  rw [hookCount_mul_eq_sum_littlewood t ht μ m]
  exact sum_fin_even_split heven _ fun k ↦ by
    rw [littlewood_selfConj_quotient_rev t ht hμ k, YoungDiagram.hookCount_transpose]

/-- **Pétréolle's Theorem, `(SC4)` hook-count formula (odd $t$)**: for odd $t$, any $m \in \N$, and
self-conjugate `μ`,
$n_{t m}(\mu) = 2 \sum_{i = 0}^{(t - 3) / 2} n_m(\nu^{(i)}) + n_m(\nu^{((t - 1) / 2)})$. -/
theorem littlewood_selfConj_hookCount_odd {t : ℕ} (hodd : Odd t) {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) (m : ℕ) :
    μ.hookCount (t * m) =
      2 * ∑ i : Fin ((t - 1) / 2),
        ((littlewoodEquiv t (by obtain ⟨k, rfl⟩ := hodd; omega) μ).2
          ⟨i.1, by obtain ⟨k, rfl⟩ := hodd; omega⟩).hookCount m +
      ((littlewoodEquiv t (by obtain ⟨k, rfl⟩ := hodd; omega) μ).2
        ⟨(t - 1) / 2, by obtain ⟨k, rfl⟩ := hodd; omega⟩).hookCount m := by
  have ht : 1 ≤ t := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [hookCount_mul_eq_sum_littlewood t ht μ m]
  exact sum_fin_odd_split hodd _ fun k ↦ by
    rw [littlewood_selfConj_quotient_rev t ht hμ k, YoungDiagram.hookCount_transpose]

/-! ### Restricted Littlewood Bijections on Self-Conjugate Diagrams -/

/-- **Restricted Littlewood bijection for even $t \ge 1$**: identifies self-conjugate Young
diagrams with pairs consisting of a self-conjugate $t$-core and a $(t / 2)$-tuple of arbitrary
Young diagrams. -/
noncomputable def selfConjLittlewoodEquivEven (t : ℕ) (ht : 1 ≤ t) (heven : Even t) :
    {μ : YoungDiagram // IsSelfConjugateDiagram μ} ≃
      {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} ×
        (Fin (t / 2) → YoungDiagram) where
  toFun μ :=
    (⟨(littlewoodEquiv t ht μ.1).1.1, littlewood_selfConj_core t ht μ.2⟩,
      fun i ↦ (littlewoodEquiv t ht μ.1).2 ⟨i.1, by obtain ⟨m, rfl⟩ := heven; omega⟩)
  invFun x :=
    let q : Fin t → YoungDiagram := fun k ↦
      if h : k.1 < t / 2 then x.2 ⟨k.1, h⟩
      else (x.2 ⟨t - 1 - k.1, by obtain ⟨m, rfl⟩ := heven; omega⟩).transpose
    let μ := (littlewoodEquiv t ht).symm (⟨x.1.1, x.1.2.2⟩, q)
    ⟨μ, by
      rw [transpose_eq_self_iff_littlewood t ht μ, (littlewoodEquiv t ht).apply_symm_apply]
      refine ⟨x.1.2.1, fun k ↦ ?_⟩; dsimp only [q]
      by_cases hk : k.1 < t / 2
      · have hnot : ¬ (k.rev.1 < t / 2) := by rw [Fin.val_rev]; obtain ⟨m, rfl⟩ := heven; omega
        rw [dite_eq_left hk, dite_eq_right hnot, YoungDiagram.transpose_transpose]
        exact congrArg x.2 (Fin.ext (by dsimp only; rw [Fin.val_rev]; omega))
      · have hlt : k.rev.1 < t / 2 := by rw [Fin.val_rev]; obtain ⟨m, rfl⟩ := heven; omega
        rw [dite_eq_right hk, dite_eq_left hlt]
        exact congrArg YoungDiagram.transpose
          (congrArg x.2 (Fin.ext (by dsimp only; rw [Fin.val_rev]; omega)))⟩
  left_inv μ := by
    ext : 1; apply (littlewoodEquiv t ht).injective; rw [(littlewoodEquiv t ht).apply_symm_apply]
    refine Prod.ext (Subtype.ext rfl) (funext fun k ↦ ?_); dsimp only
    split_ifs with hk
    · rfl
    · have hrev : (⟨t - 1 - k.1, by obtain ⟨m, rfl⟩ := heven; omega⟩ : Fin t) = k.rev :=
        Fin.ext (by dsimp only; rw [Fin.val_rev]; omega)
      rw [hrev, ← littlewood_selfConj_quotient_rev t ht μ.2 k]
  right_inv x := by
    dsimp only
    have hμ := (littlewoodEquiv t ht).apply_symm_apply
      (⟨x.1.1, x.1.2.2⟩, fun k : Fin t ↦
        if h : k.1 < t / 2 then x.2 ⟨k.1, h⟩
        else (x.2 ⟨t - 1 - k.1, by obtain ⟨m, rfl⟩ := heven; omega⟩).transpose)
    refine Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hμ)) (funext fun i ↦ ?_)
    have hi := congrFun (congrArg Prod.snd hμ) ⟨i.1, by obtain ⟨m, rfl⟩ := heven; omega⟩
    dsimp only at hi ⊢; rw [hi]; exact dite_eq_left i.2

/-- Weight formula for `selfConjLittlewoodEquivEven`. -/
theorem card_selfConjLittlewoodEquivEven (t : ℕ) (ht : 1 ≤ t) (heven : Even t)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ}) :
    μ.1.card = (selfConjLittlewoodEquivEven t ht heven μ).1.1.card +
      2 * t * ∑ i : Fin (t / 2), ((selfConjLittlewoodEquivEven t ht heven μ).2 i).card :=
  littlewood_selfConj_card_even t ht heven μ.2

/-- Hook-count formula for `selfConjLittlewoodEquivEven`: for any $m \in \N$,
$n_{t m}(\mu) = 2 \sum_{i = 0}^{t / 2 - 1} n_m(\nu^{(i)})$. -/
theorem hookCount_selfConjLittlewoodEquivEven (t : ℕ) (ht : 1 ≤ t) (heven : Even t)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ}) (m : ℕ) :
    μ.1.hookCount (t * m) =
      2 * ∑ i : Fin (t / 2), ((selfConjLittlewoodEquivEven t ht heven μ).2 i).hookCount m :=
  littlewood_selfConj_hookCount_even t ht heven μ.2 m

/-- **Restricted Littlewood bijection for odd $t$**: identifies self-conjugate Young diagrams with
triples consisting of a self-conjugate $t$-core, a $((t - 1) / 2)$-tuple of arbitrary Young
diagrams, and a self-conjugate middle quotient diagram. -/
noncomputable def selfConjLittlewoodEquivOdd (t : ℕ) (hodd : Odd t) :
    {μ : YoungDiagram // IsSelfConjugateDiagram μ} ≃
      {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} ×
      (Fin ((t - 1) / 2) → YoungDiagram) ×
      {μ : YoungDiagram // IsSelfConjugateDiagram μ} where
  toFun μ :=
    let ht : 1 ≤ t := by obtain ⟨m, rfl⟩ := hodd; omega
    (⟨(littlewoodEquiv t ht μ.1).1.1, littlewood_selfConj_core t ht μ.2⟩,
      (fun i ↦ (littlewoodEquiv t ht μ.1).2 ⟨i.1, by obtain ⟨m, rfl⟩ := hodd; omega⟩,
        ⟨(littlewoodEquiv t ht μ.1).2 ⟨(t - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩,
          littlewood_selfConj_quotient_mid hodd μ.2⟩))
  invFun x :=
    let ht : 1 ≤ t := by obtain ⟨m, rfl⟩ := hodd; omega
    let q : Fin t → YoungDiagram := fun k ↦
      if h1 : k.1 < (t - 1) / 2 then x.2.1 ⟨k.1, h1⟩
      else if h2 : k.1 = (t - 1) / 2 then x.2.2.1
      else (x.2.1 ⟨t - 1 - k.1, by obtain ⟨m, rfl⟩ := hodd; omega⟩).transpose
    let μ := (littlewoodEquiv t ht).symm (⟨x.1.1, x.1.2.2⟩, q)
    ⟨μ, by
      rw [transpose_eq_self_iff_littlewood t ht μ, (littlewoodEquiv t ht).apply_symm_apply]
      refine ⟨x.1.2.1, fun k ↦ ?_⟩; dsimp only [q]
      by_cases h1 : k.1 < (t - 1) / 2
      · have hr1 : ¬ (k.rev.1 < (t - 1) / 2) := by
          rw [Fin.val_rev]; obtain ⟨m, rfl⟩ := hodd; omega
        have hr2 : ¬ (k.rev.1 = (t - 1) / 2) := by
          rw [Fin.val_rev]; obtain ⟨m, rfl⟩ := hodd; omega
        rw [dite_eq_left h1, dite_eq_right hr1, dite_eq_right hr2, YoungDiagram.transpose_transpose]
        exact congrArg x.2.1 (Fin.ext (by dsimp only; rw [Fin.val_rev]; omega))
      · by_cases h2 : k.1 = (t - 1) / 2
        · have hr1 : ¬ (k.rev.1 < (t - 1) / 2) := by
            rw [Fin.val_rev]; obtain ⟨m, rfl⟩ := hodd; omega
          have hr2 : k.rev.1 = (t - 1) / 2 := by rw [Fin.val_rev]; obtain ⟨m, rfl⟩ := hodd; omega
          rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right hr1, dite_eq_left hr2, x.2.2.2]
        · have hr1 : k.rev.1 < (t - 1) / 2 := by rw [Fin.val_rev]; obtain ⟨m, rfl⟩ := hodd; omega
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left hr1]
          exact congrArg YoungDiagram.transpose
            (congrArg x.2.1 (Fin.ext (by dsimp only; rw [Fin.val_rev]; omega)))⟩
  left_inv μ := by
    have ht : 1 ≤ t := by obtain ⟨m, rfl⟩ := hodd; omega
    ext : 1; apply (littlewoodEquiv t ht).injective; rw [(littlewoodEquiv t ht).apply_symm_apply]
    refine Prod.ext (Subtype.ext rfl) (funext fun k ↦ ?_); dsimp only
    split_ifs with h1 h2
    · rfl
    · exact congrArg (littlewoodEquiv t ht μ.1).2 (Fin.ext h2.symm)
    · have hrev : (⟨t - 1 - k.1, by obtain ⟨m, rfl⟩ := hodd; omega⟩ : Fin t) = k.rev :=
        Fin.ext (by dsimp only; rw [Fin.val_rev]; omega)
      rw [hrev, ← littlewood_selfConj_quotient_rev t ht μ.2 k]
  right_inv x := by
    have ht : 1 ≤ t := by obtain ⟨m, rfl⟩ := hodd; omega
    dsimp only
    have hμ := (littlewoodEquiv t ht).apply_symm_apply
      (⟨x.1.1, x.1.2.2⟩, fun k : Fin t ↦
        if h1 : k.1 < (t - 1) / 2 then x.2.1 ⟨k.1, h1⟩
        else if h2 : k.1 = (t - 1) / 2 then x.2.2.1
        else (x.2.1 ⟨t - 1 - k.1, by obtain ⟨m, rfl⟩ := hodd; omega⟩).transpose)
    refine Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hμ))
      (Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_))
    · have hi := congrFun (congrArg Prod.snd hμ) ⟨i.1, by obtain ⟨m, rfl⟩ := hodd; omega⟩
      dsimp only at hi ⊢; rw [hi]; exact dite_eq_left i.2
    · have hm := congrFun (congrArg Prod.snd hμ) ⟨(t - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩
      dsimp only at hm ⊢; rw [hm]
      rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl]

/-- Weight formula for `selfConjLittlewoodEquivOdd`. -/
theorem card_selfConjLittlewoodEquivOdd (t : ℕ) (hodd : Odd t)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ}) :
    μ.1.card = (selfConjLittlewoodEquivOdd t hodd μ).1.1.card +
      2 * t * ∑ i : Fin ((t - 1) / 2), ((selfConjLittlewoodEquivOdd t hodd μ).2.1 i).card +
      t * (selfConjLittlewoodEquivOdd t hodd μ).2.2.1.card :=
  littlewood_selfConj_card_odd hodd μ.2

/-- Hook-count formula for `selfConjLittlewoodEquivOdd`: for any $m \in \N$,
$n_{t m}(\mu) = 2 \sum_{i = 0}^{(t - 3) / 2} n_m(\nu^{(i)}) + n_m(\nu^{((t - 1) / 2)})$. -/
theorem hookCount_selfConjLittlewoodEquivOdd (t : ℕ) (hodd : Odd t)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ}) (m : ℕ) :
    μ.1.hookCount (t * m) =
      2 * ∑ i : Fin ((t - 1) / 2), ((selfConjLittlewoodEquivOdd t hodd μ).2.1 i).hookCount m +
      (selfConjLittlewoodEquivOdd t hodd μ).2.2.1.hookCount m :=
  littlewood_selfConj_hookCount_odd hodd μ.2 m

/-! ### Concrete Example Witness ($\lambda = (7, 7, 5, 4, 3, 2, 2)$, $t = 4$) -/

private theorem hookCount_one_horizontal_three : (YoungDiagram.horizontal 3).hookCount 1 = 1 := by
  rw [YoungDiagram.hookCount_def, YoungDiagram.hookCells_def]
  have hset : (YoungDiagram.horizontal 3).cells.filter
      (fun c ↦ (YoungDiagram.horizontal 3).hookLength c = 1) = {(0, 2)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_horizontal,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hj⟩, hlen⟩
      rw [YoungDiagram.hookLength_horizontal hj] at hlen; omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, by omega⟩, by rw [YoungDiagram.hookLength_horizontal (by omega)]⟩
  rw [hset, Finset.card_singleton]

/-- **Concrete Littlewood decomposition witness** for the self-conjugate partition
$\lambda = (7, 7, 5, 4, 3, 2, 2) \vdash 30$ with $t = 4$:
$\lambda^t = \lambda$, $|\lambda| = 30$, $4$-core $\omega = (3, 2, 1)$, $4$-quotient
$(\bot, \mathrm{Hor}(3), \mathrm{Ver}(3), \bot)$, and $n_4(\lambda) = 2$. -/
theorem littlewood_example_sevenSevenFiveFourThreeTwoTwo :
    let lam : YoungDiagram :=
      YoungDiagram.ofRowLensFin ![7, 7, 5, 4, 3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let core : YoungDiagram :=
      YoungDiagram.ofRowLensFin ![3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    IsSelfConjugateDiagram lam ∧
    lam.card = 30 ∧
    (littlewoodEquiv 4 (by omega) lam).1.1 = core ∧
    (littlewoodEquiv 4 (by omega) lam).2 =
      ![⊥, YoungDiagram.horizontal 3, YoungDiagram.vertical 3, ⊥] ∧
    lam.hookCount 4 = 2 := by
  intro lam core
  have hlam_row : ∀ i : ℕ, lam.rowLen i =
      if h : i < 7 then (![7, 7, 5, 4, 3, 2, 2] : Fin 7 → ℕ) ⟨i, h⟩ else 0 := fun i ↦ by
    split_ifs with hi
    · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)
  have hcore_row : ∀ i : ℕ, core.rowLen i =
      if h : i < 3 then (![3, 2, 1] : Fin 3 → ℕ) ⟨i, h⟩ else 0 := fun i ↦ by
    split_ifs with hi
    · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)
  have hsc : IsSelfConjugateDiagram lam := by
    rw [isSelfConjugateDiagram_iff]
    refine YoungDiagram.rowLen_injective (funext fun j ↦ ?_)
    rw [YoungDiagram.transpose_rowLen_ofRowLensFin, hlam_row]
    by_cases hj : j < 7
    · rw [dite_eq_left hj]
      have hall : ∀ k : Fin 7,
          (Finset.univ.filter fun i : Fin 7 ↦ k.1 < (![7, 7, 5, 4, 3, 2, 2] : Fin 7 → ℕ) i).card =
            (![7, 7, 5, 4, 3, 2, 2] : Fin 7 → ℕ) k := by decide
      exact hall ⟨j, hj⟩
    · rw [dite_eq_right hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hall : ∀ k : Fin 7, (![7, 7, 5, 4, 3, 2, 2] : Fin 7 → ℕ) k ≤ 7 := by decide
      have := hall i; omega
  have hcard : lam.card = 30 := by rw [YoungDiagram.card_ofRowLensFin]; decide
  have hlam_beta : ∀ z : ℤ, z ∈ lam.shiftedBetaSet (-1) ↔
      z ≤ -8 ∨ z = -5 ∨ z = -4 ∨ z = -2 ∨ z = 0 ∨ z = 2 ∨ z = 5 ∨ z = 6 := fun z ↦ by
    simp only [YoungDiagram.mem_shiftedBetaSet_iff, YoungDiagram.intBetaNumber_apply, hlam_row]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h7 : i < 7
      · rw [dite_eq_left h7] at hi
        have hall : ∀ k : Fin 7,
            ((![7, 7, 5, 4, 3, 2, 2] : Fin 7 → ℕ) k : ℤ) - (k.1 : ℤ) + (-1) ∈
              ({-5, -4, -2, 0, 2, 5, 6} : Finset ℤ) := by decide
        have hmem := hall ⟨i, h7⟩; rw [hi] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rw [dite_eq_right h7] at hi; omega
    · rintro (hle | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨(-z - 1).toNat, by rw [dite_eq_right (by omega : ¬ (-z - 1).toNat < 7)]; omega⟩
      · exact ⟨6, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
  have hcore_beta : ∀ z : ℤ, z ∈ core.shiftedBetaSet (-1) ↔
      z ≤ -4 ∨ z = -2 ∨ z = 0 ∨ z = 2 := fun z ↦ by
    simp only [YoungDiagram.mem_shiftedBetaSet_iff, YoungDiagram.intBetaNumber_apply, hcore_row]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h3 : i < 3
      · rw [dite_eq_left h3] at hi
        have hall : ∀ k : Fin 3,
            ((![3, 2, 1] : Fin 3 → ℕ) k : ℤ) - (k.1 : ℤ) + (-1) ∈ ({-2, 0, 2} : Finset ℤ) := by
          decide
        have hmem := hall ⟨i, h3⟩; rw [hi] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> omega
      · rw [dite_eq_right h3] at hi; omega
    · rintro (hle | rfl | rfl | rfl)
      · exact ⟨(-z - 1).toNat, by rw [dite_eq_right (by omega : ¬ (-z - 1).toNat < 3)]; omega⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
  have hcore_isCore : core.IsCore 4 :=
    (YoungDiagram.isCore_iff_intBetaNumber_sub_mem (by omega) core).mpr fun i ↦ by
      have hmem : core.intBetaNumber i - 1 ∈ core.shiftedBetaSet (-1) :=
        YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨i, by ring⟩
      rw [hcore_beta] at hmem
      have hsub : core.intBetaNumber i - 4 - 1 ∈ core.shiftedBetaSet (-1) := by
        rw [hcore_beta]; omega
      rw [YoungDiagram.mem_shiftedBetaSet_iff] at hsub; obtain ⟨k, hk⟩ := hsub; exact ⟨k, by omega⟩
  have hhor3_beta : ∀ q : ℤ, q ∈ (YoungDiagram.horizontal 3).shiftedBetaSet (-2) ↔
      q ≤ -3 ∨ q = 1 := fun q ↦ by
    simp only [YoungDiagram.mem_shiftedBetaSet_iff, YoungDiagram.intBetaNumber_apply]; constructor
    · rintro ⟨_ | i, hi⟩
      · rw [YoungDiagram.rowLen_horizontal_zero] at hi; omega
      · rw [YoungDiagram.rowLen_horizontal_succ] at hi; omega
    · rintro (hle | rfl)
      · refine ⟨(-q - 2).toNat, ?_⟩
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (-q - 2).toNat = n + 1 := ⟨(-q - 3).toNat, by omega⟩
        rw [hn, YoungDiagram.rowLen_horizontal_succ]; omega
      · exact ⟨0, by rw [YoungDiagram.rowLen_horizontal_zero]; norm_num⟩
  have hver3_beta : ∀ q : ℤ, q ∈ (YoungDiagram.vertical 3).shiftedBetaSet 0 ↔
      q ≤ -3 ∨ q = -1 ∨ q = 0 ∨ q = 1 := fun q ↦ by
    simp only [YoungDiagram.mem_shiftedBetaSet_iff, YoungDiagram.intBetaNumber_apply,
      YoungDiagram.rowLen_vertical]; constructor
    · rintro ⟨i, hi⟩; split_ifs at hi with hi3 <;> omega
    · rintro (hle | rfl | rfl | rfl)
      · exact ⟨(-q).toNat, by rw [ite_eq_right (by omega : ¬ (-q).toNat < 3)]; omega⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
  have hdecomp : littlewoodEquiv 4 (by omega) lam =
      (⟨core, hcore_isCore⟩, ![⊥, YoungDiagram.horizontal 3, YoungDiagram.vertical 3, ⊥]) := by
    rw [littlewoodEquiv_eq_iff]
    refine ⟨![0, -2, 0, -2], fun k ↦ ?_, fun k ↦ ?_⟩
    · match k with
      | ⟨0, _⟩ =>
        change littlewoodRunner 4 lam 0 = (⊥ : YoungDiagram).shiftedBetaSet 0
        ext q
        simp only [mem_littlewoodRunner_iff, hlam_beta, YoungDiagram.shiftedBetaSet_bot,
          Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_zero, add_zero]
        omega
      | ⟨1, _⟩ =>
        change littlewoodRunner 4 lam 1 = (YoungDiagram.horizontal 3).shiftedBetaSet (-2)
        ext q
        simp only [mem_littlewoodRunner_iff, hlam_beta, hhor3_beta, Nat.cast_ofNat, Nat.cast_one]
        omega
      | ⟨2, _⟩ =>
        change littlewoodRunner 4 lam 2 = (YoungDiagram.vertical 3).shiftedBetaSet 0
        ext q
        simp only [mem_littlewoodRunner_iff, hlam_beta, hver3_beta, Nat.cast_ofNat]
        omega
      | ⟨3, _⟩ =>
        change littlewoodRunner 4 lam 3 = (⊥ : YoungDiagram).shiftedBetaSet (-2)
        ext q
        simp only [mem_littlewoodRunner_iff, hlam_beta, YoungDiagram.shiftedBetaSet_bot,
          Set.mem_ofPred_eq, Nat.cast_ofNat]
        omega
    · match k with
      | ⟨0, _⟩ =>
        change littlewoodRunner 4 core 0 = (⊥ : YoungDiagram).shiftedBetaSet 0
        ext q
        simp only [mem_littlewoodRunner_iff, hcore_beta, YoungDiagram.shiftedBetaSet_bot,
          Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_zero, add_zero]
        omega
      | ⟨1, _⟩ =>
        change littlewoodRunner 4 core 1 = (⊥ : YoungDiagram).shiftedBetaSet (-2)
        ext q
        simp only [mem_littlewoodRunner_iff, hcore_beta, YoungDiagram.shiftedBetaSet_bot,
          Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one]
        omega
      | ⟨2, _⟩ =>
        change littlewoodRunner 4 core 2 = (⊥ : YoungDiagram).shiftedBetaSet 0
        ext q
        simp only [mem_littlewoodRunner_iff, hcore_beta, YoungDiagram.shiftedBetaSet_bot,
          Set.mem_ofPred_eq, Nat.cast_ofNat]
        omega
      | ⟨3, _⟩ =>
        change littlewoodRunner 4 core 3 = (⊥ : YoungDiagram).shiftedBetaSet (-2)
        ext q
        simp only [mem_littlewoodRunner_iff, hcore_beta, YoungDiagram.shiftedBetaSet_bot,
          Set.mem_ofPred_eq, Nat.cast_ofNat]
        omega
  have hcore_eq : (littlewoodEquiv 4 (by omega) lam).1.1 = core := congrArg (fun p ↦ p.1.1) hdecomp
  have hquot_eq : (littlewoodEquiv 4 (by omega) lam).2 =
      ![⊥, YoungDiagram.horizontal 3, YoungDiagram.vertical 3, ⊥] :=
    congrArg Prod.snd hdecomp
  have hhook4 : lam.hookCount 4 = 2 := by
    rw [hookCount_eq_sum_littlewood_one 4 (by omega) lam, hquot_eq, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      YoungDiagram.hookCount_bot, YoungDiagram.vertical_def, YoungDiagram.hookCount_transpose,
      hookCount_one_horizontal_three]
  exact ⟨hsc, hcard, hcore_eq, hquot_eq, hhook4⟩

end Papers.arxiv_2312_02933

end
