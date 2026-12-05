module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00587.Counterexamples
public import Papers.arxiv_2307_00587.TwoColumnTheorem

/-!
# Main Presentation Theorems and Refutation of the Claimed Converse

This file assembles the main results of `arXiv:2307.00587`:

* Theorem `\label{mainth}` (`main.tex:359`): for any partition $\lambda \vdash n$ whose conjugate
  $\lambda^*$ has distinct parts, over any field `k` of characteristic zero,
  $M^\lambda_k / G^{\lambda,\max}_k \cong_{S_n} S^\lambda_k$, and $G^{\lambda,\max}_k$ is already
  spanned by the maximal Garnir relations indexed by column-strict tableaux.
* Theorem `\label{mainth2}` forward direction (`main.tex:389`): the same presentation and
  column-strict generator reduction hold more generally whenever $\lambda^*$ has distinct parts
  greater than $1$, and in particular whenever $\lambda = (\lambda_1 \ge \dots \ge \lambda_\ell)$
  satisfies $\lambda_i - \lambda_{i+1} \le 1$ for $2 \le i \le \ell - 1$ and $\lambda_\ell = 1$.
* Refutations of two false claims in Section 2 (`main.tex:392` and `main.tex:396`), proved under
  standard Lean axioms:
  1. The converse of Theorem `\label{mainth2}` (`main.tex:392`) is false over every
     characteristic-zero field `k`, witnessed by $\lambda = (3, 2) \vdash 5$ (whose conjugate
     $(2, 2, 1)$ has a repeated part $2 > 1$, refuting both the row-difference formula and the
     prose condition of `main.tex:387`).
  2. The adjacent-column direct-sum equivalence (`main.tex:396`) is false over every
     characteristic-zero field `k`, also witnessed by $\lambda = (3, 2) \vdash 5$, where
     $G^{(3,2),\max}_k = G^{(3,2)}_k$ yet $G^{(3,2),\max}_{k,0} \ne G^{(3,2)}_{k,0}$.

## Main declarations

* `Papers.arxiv_2307_00587.HasDistinctConjugateParts`,
  `Papers.arxiv_2307_00587.HasDistinctConjugatePartsGtOne`,
  `Papers.arxiv_2307_00587.HasMainth2RowCondition`: partition-shape hypotheses for Theorems 1.1
  and 2.1.
* `Papers.arxiv_2307_00587.mainth`, `Papers.arxiv_2307_00587.mainth_columnStrict`:
  Theorem `\label{mainth}` (`main.tex:359`).
* `Papers.arxiv_2307_00587.mainth2_forward`, `Papers.arxiv_2307_00587.mainth2_forward_prose`:
  forward direction of Theorem `\label{mainth2}` (`main.tex:389`).
* `Papers.arxiv_2307_00587.not_converse_mainth2`,
  `Papers.arxiv_2307_00587.not_converse_mainth2_distinctPartsGtOne`,
  `Papers.arxiv_2307_00587.not_garnirMax_eq_garnir_iff_forall_col`:
  disproofs of the claimed converse (`main.tex:392`) and adjacent-column equivalence
  (`main.tex:396`).
* `Papers.arxiv_2307_00587.mainth_nonvacuous`: non-vacuity witness on $\lambda = (2, 1) \vdash 3$.

## Source correspondence

* `Papers.arxiv_2307_00587.mainth`, `Papers.arxiv_2307_00587.mainth_columnStrict`:
  Theorem `\label{mainth}` (`main.tex:359-363`).
* `Papers.arxiv_2307_00587.mainth2_forward`, `Papers.arxiv_2307_00587.mainth2_forward_prose`:
  Theorem `\label{mainth2}`, forward direction (`main.tex:387-392`).
* `Papers.arxiv_2307_00587.not_converse_mainth2`,
  `Papers.arxiv_2307_00587.not_converse_mainth2_distinctPartsGtOne`:
  disproof of the converse of Theorem `\label{mainth2}` (`main.tex:392`).
* `Papers.arxiv_2307_00587.not_garnirMax_eq_garnir_iff_forall_col`:
  disproof of the Section 2 direct-sum claim (`main.tex:396`).
-/

public section

namespace Papers.arxiv_2307_00587

open CategoryTheory TauCeti

/-! ## Conjugate-part and row-difference hypotheses -/

/-- A partition $\lambda \vdash n$ has distinct conjugate parts if the nonzero column lengths of
its Young diagram are pairwise distinct (equivalently, $\lambda^*$ has strictly decreasing
parts). -/
def HasDistinctConjugateParts {n : ℕ} (lam : n.Partition) : Prop :=
  ∀ c₁ c₂ : ℕ, 0 < (YoungDiagram.ofPartition lam).colLen c₁ →
    (YoungDiagram.ofPartition lam).colLen c₁ = (YoungDiagram.ofPartition lam).colLen c₂ → c₁ = c₂

/-- Unfolding lemma for `HasDistinctConjugateParts`. -/
theorem hasDistinctConjugateParts_def {n : ℕ} (lam : n.Partition) :
    HasDistinctConjugateParts lam ↔
      ∀ c₁ c₂ : ℕ, 0 < (YoungDiagram.ofPartition lam).colLen c₁ →
        (YoungDiagram.ofPartition lam).colLen c₁ = (YoungDiagram.ofPartition lam).colLen c₂ →
        c₁ = c₂ :=
  Iff.rfl

/-- A partition $\lambda \vdash n$ has distinct conjugate parts greater than $1$ if no column
length $\ge 2$ of its Young diagram is repeated. -/
def HasDistinctConjugatePartsGtOne {n : ℕ} (lam : n.Partition) : Prop :=
  ∀ c₁ c₂ : ℕ, 1 < (YoungDiagram.ofPartition lam).colLen c₁ →
    (YoungDiagram.ofPartition lam).colLen c₁ = (YoungDiagram.ofPartition lam).colLen c₂ → c₁ = c₂

/-- Unfolding lemma for `HasDistinctConjugatePartsGtOne`. -/
theorem hasDistinctConjugatePartsGtOne_def {n : ℕ} (lam : n.Partition) :
    HasDistinctConjugatePartsGtOne lam ↔
      ∀ c₁ c₂ : ℕ, 1 < (YoungDiagram.ofPartition lam).colLen c₁ →
        (YoungDiagram.ofPartition lam).colLen c₁ = (YoungDiagram.ofPartition lam).colLen c₂ →
        c₁ = c₂ :=
  Iff.rfl

/-- The row-difference condition on a partition $\lambda = (\lambda_1 \ge \dots \ge \lambda_\ell)$
(where $\ell = \mu.\mathrm{colLen}\ 0$): $\lambda_i - \lambda_{i+1} \le 1$ for all
$i = 2, \dots, \ell - 1$ (0-indexed: $1 \le i$ and $i + 1 < \ell$) and $\lambda_\ell = 1$
(whenever $\ell \ge 1$). -/
def HasMainth2RowCondition {n : ℕ} (lam : n.Partition) : Prop :=
  let μ := YoungDiagram.ofPartition lam
  (∀ i : ℕ, 1 ≤ i → i + 1 < μ.colLen 0 → μ.rowLen i - μ.rowLen (i + 1) ≤ 1) ∧
  (0 < μ.colLen 0 → μ.rowLen (μ.colLen 0 - 1) = 1)

/-- Unfolding lemma for `HasMainth2RowCondition`. -/
theorem hasMainth2RowCondition_def {n : ℕ} (lam : n.Partition) :
    HasMainth2RowCondition lam ↔
      (∀ i : ℕ, 1 ≤ i → i + 1 < (YoungDiagram.ofPartition lam).colLen 0 →
        (YoungDiagram.ofPartition lam).rowLen i -
          (YoungDiagram.ofPartition lam).rowLen (i + 1) ≤ 1) ∧
      (0 < (YoungDiagram.ofPartition lam).colLen 0 →
        (YoungDiagram.ofPartition lam).rowLen ((YoungDiagram.ofPartition lam).colLen 0 - 1) = 1) :=
  Iff.rfl

/-- Having distinct conjugate parts implies having distinct conjugate parts greater than $1$. -/
theorem hasDistinctConjugatePartsGtOne_of_hasDistinctConjugateParts {n : ℕ} {lam : n.Partition}
    (h : HasDistinctConjugateParts lam) : HasDistinctConjugatePartsGtOne lam :=
  fun c₁ c₂ h1 heq ↦ h c₁ c₂ (by omega) heq

/-- Equivalent adjacent-column characterization of `HasDistinctConjugateParts`. -/
theorem hasDistinctConjugateParts_iff_adjacent {n : ℕ} (lam : n.Partition) :
    HasDistinctConjugateParts lam ↔
      ∀ c : ℕ, (YoungDiagram.ofPartition lam).colLen (c + 1) <
          (YoungDiagram.ofPartition lam).colLen c ∨
        (YoungDiagram.ofPartition lam).colLen (c + 1) = 0 := by
  rw [hasDistinctConjugateParts_def]
  generalize YoungDiagram.ofPartition lam = μ
  constructor
  · intro h c
    have hle : μ.colLen (c + 1) ≤ μ.colLen c := μ.colLen_anti c (c + 1) (Nat.le_succ c)
    by_cases h0 : μ.colLen (c + 1) = 0
    · exact Or.inr h0
    · left
      by_contra hlt
      have heq : μ.colLen c = μ.colLen (c + 1) := by omega
      have hc : c = c + 1 := h c (c + 1) (by omega) heq
      omega
  · intro h c₁ c₂ hpos heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : μ.colLen (c₁ + 1) ≤ μ.colLen c₁ := μ.colLen_anti c₁ (c₁ + 1) (Nat.le_succ c₁)
      have h2 : μ.colLen c₂ ≤ μ.colLen (c₁ + 1) := μ.colLen_anti (c₁ + 1) c₂ hlt
      rcases h c₁ with hstrict | h0 <;> omega
    · have h1 : μ.colLen (c₂ + 1) ≤ μ.colLen c₂ := μ.colLen_anti c₂ (c₂ + 1) (Nat.le_succ c₂)
      have h2 : μ.colLen c₁ ≤ μ.colLen (c₂ + 1) := μ.colLen_anti (c₂ + 1) c₁ hgt
      rcases h c₂ with hstrict | h0 <;> omega

/-- Equivalent adjacent-column characterization of `HasDistinctConjugatePartsGtOne`: every adjacent
pair of columns satisfies $l_{c+1} < l_c$ or $l_{c+1} \le 1$. -/
theorem hasDistinctConjugatePartsGtOne_iff_adjacent {n : ℕ} (lam : n.Partition) :
    HasDistinctConjugatePartsGtOne lam ↔
      ∀ c : ℕ, (YoungDiagram.ofPartition lam).colLen (c + 1) <
          (YoungDiagram.ofPartition lam).colLen c ∨
        (YoungDiagram.ofPartition lam).colLen (c + 1) ≤ 1 := by
  rw [hasDistinctConjugatePartsGtOne_def]
  generalize YoungDiagram.ofPartition lam = μ
  constructor
  · intro h c
    have hle : μ.colLen (c + 1) ≤ μ.colLen c := μ.colLen_anti c (c + 1) (Nat.le_succ c)
    by_cases h1 : μ.colLen (c + 1) ≤ 1
    · exact Or.inr h1
    · left
      by_contra hlt
      have heq : μ.colLen c = μ.colLen (c + 1) := by omega
      have hc : c = c + 1 := h c (c + 1) (by omega) heq
      omega
  · intro h c₁ c₂ hgt1 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : μ.colLen (c₁ + 1) ≤ μ.colLen c₁ := μ.colLen_anti c₁ (c₁ + 1) (Nat.le_succ c₁)
      have h2 : μ.colLen c₂ ≤ μ.colLen (c₁ + 1) := μ.colLen_anti (c₁ + 1) c₂ hlt
      rcases h c₁ with hstrict | hle1 <;> omega
    · have h1 : μ.colLen (c₂ + 1) ≤ μ.colLen c₂ := μ.colLen_anti c₂ (c₂ + 1) (Nat.le_succ c₂)
      have h2 : μ.colLen c₁ ≤ μ.colLen (c₂ + 1) := μ.colLen_anti (c₂ + 1) c₁ hgt
      rcases h c₂ with hstrict | hle1 <;> omega

/-- The row-difference condition `HasMainth2RowCondition` implies that the conjugate partition has
distinct parts greater than $1$. -/
theorem hasDistinctConjugatePartsGtOne_of_hasMainth2RowCondition {n : ℕ} {lam : n.Partition}
    (h : HasMainth2RowCondition lam) : HasDistinctConjugatePartsGtOne lam := by
  rw [hasDistinctConjugatePartsGtOne_iff_adjacent]
  rw [hasMainth2RowCondition_def] at h
  generalize YoungDiagram.ofPartition lam = μ at h ⊢
  rcases h with ⟨hdiff, hlast⟩
  intro c
  have hle : μ.colLen (c + 1) ≤ μ.colLen c := μ.colLen_anti c (c + 1) (Nat.le_succ c)
  by_cases h1 : μ.colLen (c + 1) ≤ 1
  · exact Or.inr h1
  · left
    by_contra hlt
    have heq : μ.colLen c = μ.colLen (c + 1) := by omega
    set r := μ.colLen (c + 1)
    have hr2 : 2 ≤ r := by omega
    have hmem : (r - 1, c + 1) ∈ μ :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hrow_ge : c + 2 ≤ μ.rowLen (r - 1) := by
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    have hr_le : r ≤ μ.colLen 0 := by
      have := μ.colLen_anti 0 (c + 1) (Nat.zero_le _)
      omega
    by_cases hreq : r = μ.colLen 0
    · have hlast1 : μ.rowLen (r - 1) = 1 := by
        rw [hreq]
        exact hlast (by omega)
      omega
    · have hnotmem : (r, c) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_colLen]
        omega
      have hrow_le : μ.rowLen r ≤ c := by
        by_contra hgt
        exact hnotmem (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      have hd := hdiff (r - 1) (by omega) (by omega)
      have hrsub : r - 1 + 1 = r := by omega
      rw [hrsub] at hd
      omega

/-- For any partition with at least two parts ($\ell \ge 2$), the row-difference condition
`HasMainth2RowCondition` is equivalent to having distinct conjugate parts greater than $1$. -/
theorem hasMainth2RowCondition_iff_hasDistinctConjugatePartsGtOne_of_two_le {n : ℕ}
    {lam : n.Partition} (h2 : 2 ≤ (YoungDiagram.ofPartition lam).colLen 0) :
    HasMainth2RowCondition lam ↔ HasDistinctConjugatePartsGtOne lam := by
  refine ⟨hasDistinctConjugatePartsGtOne_of_hasMainth2RowCondition, ?_⟩
  intro h
  rw [hasDistinctConjugatePartsGtOne_iff_adjacent] at h
  rw [hasMainth2RowCondition_def]
  generalize YoungDiagram.ofPartition lam = μ at h h2 ⊢
  refine ⟨?_, ?_⟩
  · intro i hi1 hi2
    by_contra hgt
    set c := μ.rowLen (i + 1)
    have hmem0 : (i, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hmem1 : (i, c + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hnot0 : (i + 1, c) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hnot1 : (i + 1, c + 1) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hc0 : μ.colLen c = i + 1 := by
      have hge : i + 1 ≤ μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem0
      have hle : μ.colLen c ≤ i + 1 := by
        by_contra hlt
        exact hnot0 (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      omega
    have hc1 : μ.colLen (c + 1) = i + 1 := by
      have hge : i + 1 ≤ μ.colLen (c + 1) := YoungDiagram.mem_iff_lt_colLen.mp hmem1
      have hle : μ.colLen (c + 1) ≤ i + 1 := by
        by_contra hlt
        exact hnot1 (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      omega
    rcases h c with hstrict | hle1 <;> omega
  · intro _
    have hpos : 0 < μ.rowLen (μ.colLen 0 - 1) := by
      have hmem : (μ.colLen 0 - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
    by_contra hne1
    have hge2 : 2 ≤ μ.rowLen (μ.colLen 0 - 1) := by omega
    have hmem1 : (μ.colLen 0 - 1, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hc1_lt : μ.colLen 0 - 1 < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp hmem1
    have hc1_le : μ.colLen 1 ≤ μ.colLen 0 := μ.colLen_anti 0 1 (Nat.zero_le 1)
    have h0 := h 0
    simp only [Nat.zero_add] at h0
    rcases h0 with hstrict | hle1 <;> omega

/-! ## Forward presentation theorems (Theorems 1.1 and 2.1) -/

/-- Whenever $\lambda^*$ has distinct parts greater than $1$, the maximal Garnir submodule equals
the full Garnir submodule over any field `k` of characteristic zero. -/
theorem garnirMaxSubmodule_eq_garnirSubmodule_of_hasDistinctConjugatePartsGtOne
    (k : Type*) [Field k] [CharZero k] {n : ℕ} {lam : n.Partition}
    (h : HasDistinctConjugatePartsGtOne lam) :
    SymmetricGroup.garnirMaxSubmodule k (YoungDiagram.ofPartition lam) =
      SymmetricGroup.garnirSubmodule k (YoungDiagram.ofPartition lam) := by
  rw [hasDistinctConjugatePartsGtOne_iff_adjacent] at h
  apply garnirMaxSubmodule_eq_garnirSubmodule_of_forall_twoColumn
  intro c
  have hle : (YoungDiagram.ofPartition lam).colLen (c + 1) ≤
      (YoungDiagram.ofPartition lam).colLen c :=
    (YoungDiagram.ofPartition lam).colLen_anti c (c + 1) (Nat.le_succ c)
  exact (garnirMaxSubmodule_twoColumn_eq_garnirSubmodule_iff k hle).mpr (h c)

/-- Maximal Garnir Specht presentation under distinct conjugate parts greater than $1$: if
$\lambda^*$ has distinct parts greater than $1$, then over any field `k` of characteristic zero,
$M^\lambda_k / G^{\lambda,\max}_k \cong_{S_n} S^\lambda_k$. -/
theorem mainth2_forward_prose (k : Type*) [Field k] [CharZero k] {n : ℕ} {lam : n.Partition}
    (h : HasDistinctConjugatePartsGtOne lam) :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k lam ≅
      TauCeti.spechtModule (R := k) lam) :=
  garnirMaxQuotientModule_iso_spechtModule_of_eq k lam
    (garnirMaxSubmodule_eq_garnirSubmodule_of_hasDistinctConjugatePartsGtOne k h)

/-- Maximal Garnir Specht presentation under the row-difference condition: if
$\lambda = (\lambda_1 \ge \dots \ge \lambda_\ell)$ satisfies $\lambda_i - \lambda_{i+1} \le 1$ for
all $i = 2, \dots, \ell - 1$ and $\lambda_\ell = 1$, then over any field `k` of characteristic
zero, $M^\lambda_k / G^{\lambda,\max}_k \cong_{S_n} S^\lambda_k$. -/
theorem mainth2_forward (k : Type*) [Field k] [CharZero k] {n : ℕ} {lam : n.Partition}
    (h : HasMainth2RowCondition lam) :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k lam ≅
      TauCeti.spechtModule (R := k) lam) :=
  mainth2_forward_prose k (hasDistinctConjugatePartsGtOne_of_hasMainth2RowCondition h)

/-- Maximal Garnir Specht presentation for distinct conjugate parts: if $\lambda$ is a partition
whose conjugate $\lambda^*$ has distinct parts, then over any field `k` of characteristic zero,
$M^\lambda_k / G^{\lambda,\max}_k \cong_{S_n} S^\lambda_k$. -/
theorem mainth (k : Type*) [Field k] [CharZero k] {n : ℕ} {lam : n.Partition}
    (h : HasDistinctConjugateParts lam) :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k lam ≅
      TauCeti.spechtModule (R := k) lam) :=
  mainth2_forward_prose k (hasDistinctConjugatePartsGtOne_of_hasDistinctConjugateParts h)

/-- Column-strict generator reduction for maximal Garnir submodules: for any commutative ring `k`
and partition $\lambda$, the maximal Garnir submodule $G^{\lambda,\max}_k$ is already spanned by the
maximal Garnir relations $g^t_{c, l_{c+1}}$ indexed by column-strict Young tableaux `t`. -/
theorem mainth_columnStrict (k : Type*) [CommRing k] {n : ℕ} (lam : n.Partition) :
    SymmetricGroup.garnirMaxSubmodule k (YoungDiagram.ofPartition lam) =
      Submodule.span k
        { v | ∃ (c : ℕ) (t : YoungTableau (YoungDiagram.ofPartition lam))
          (_ : t.IsColumnStrict) (_ : 1 ≤ (YoungDiagram.ofPartition lam).colLen (c + 1)),
          v = YoungTableau.fultonGarnir k t c
            ((YoungDiagram.ofPartition lam).colLen (c + 1)) le_rfl } :=
  SymmetricGroup.garnirMaxSubmodule_eq_span_columnStrict k (YoungDiagram.ofPartition lam)

/-! ## Case-2 disproofs of the claimed converse and adjacent-column direct-sum equivalence -/

private theorem colLen_partitionTwo_zero :
    (YoungDiagram.ofPartition partitionTwo).colLen 0 = 1 := by
  rw [YoungDiagram.colLen_ofPartition, partitionTwo_parts]
  decide

private theorem colLen_partitionTwo_one' :
    (YoungDiagram.ofPartition partitionTwo).colLen 1 = 1 := by
  rw [YoungDiagram.colLen_ofPartition, partitionTwo_parts]
  decide

private theorem rowLen_partitionTwo_zero :
    (YoungDiagram.ofPartition partitionTwo).rowLen 0 = 2 := by
  have hmem : (0, 1) ∈ YoungDiagram.ofPartition partitionTwo :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_partitionTwo_one']; omega)
  have hnot : (0, 2) ∉ YoungDiagram.ofPartition partitionTwo := by
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_ofPartition, partitionTwo_parts]
    decide
  have hge : 2 ≤ (YoungDiagram.ofPartition partitionTwo).rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hle : (YoungDiagram.ofPartition partitionTwo).rowLen 0 ≤ 2 := by
    by_contra hgt
    exact hnot (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  omega

/-- The partition $\lambda = (2) \vdash 2$ fails the row-difference condition
`HasMainth2RowCondition` (since $\ell = 1$ and $\lambda_1 = 2 \ne 1$), even though its conjugate
$(1, 1)$ vacuously satisfies `HasDistinctConjugatePartsGtOne`. -/
theorem not_hasMainth2RowCondition_partitionTwo :
    ¬ HasMainth2RowCondition partitionTwo := by
  intro ⟨_, hlast⟩
  have h1 := hlast (by rw [colLen_partitionTwo_zero]; omega)
  rw [colLen_partitionTwo_zero, Nat.sub_self, rowLen_partitionTwo_zero] at h1
  omega

/-- The partition $\lambda = (2) \vdash 2$ satisfies `HasDistinctConjugatePartsGtOne`. -/
theorem hasDistinctConjugatePartsGtOne_partitionTwo :
    HasDistinctConjugatePartsGtOne partitionTwo := by
  rw [hasDistinctConjugatePartsGtOne_iff_adjacent]
  intro c
  right
  have hle : (YoungDiagram.ofPartition partitionTwo).colLen (c + 1) ≤
      (YoungDiagram.ofPartition partitionTwo).colLen 0 :=
    (YoungDiagram.ofPartition partitionTwo).colLen_anti 0 (c + 1) (Nat.zero_le _)
  rw [colLen_partitionTwo_zero] at hle
  exact hle

/-- Having distinct conjugate parts greater than $1$ (`HasDistinctConjugatePartsGtOne`) is not
equivalent to the row-difference condition (`HasMainth2RowCondition`) for single-row partitions
($\ell = 1$), witnessed by $\lambda = (2) \vdash 2$. -/
theorem not_hasMainth2RowCondition_iff_hasDistinctConjugatePartsGtOne :
    ¬ (∀ {n : ℕ} (lam : n.Partition),
      HasMainth2RowCondition lam ↔ HasDistinctConjugatePartsGtOne lam) := by
  intro h
  exact not_hasMainth2RowCondition_partitionTwo
    ((h partitionTwo).mpr hasDistinctConjugatePartsGtOne_partitionTwo)

/-- The partition $\lambda = (3, 2) \vdash 5$ fails `HasDistinctConjugatePartsGtOne`, since its
conjugate $(2, 2, 1)$ has two columns of length $2 > 1$. -/
theorem not_hasDistinctConjugatePartsGtOne_partitionThreeTwo :
    ¬ HasDistinctConjugatePartsGtOne partitionThreeTwo := by
  intro h
  have hc0 : (YoungDiagram.ofPartition partitionThreeTwo).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_ofPartition, partitionThreeTwo_parts]
    decide
  have hc1 : (YoungDiagram.ofPartition partitionThreeTwo).colLen 1 = 2 := by
    rw [YoungDiagram.colLen_ofPartition, partitionThreeTwo_parts]
    decide
  have h01 : (0 : ℕ) = 1 := h 0 1 (by omega) (hc0.trans hc1.symm)
  omega

/-- The partition $\lambda = (3, 2) \vdash 5$ fails the row-difference condition
`HasMainth2RowCondition`. -/
theorem not_hasMainth2RowCondition_partitionThreeTwo :
    ¬ HasMainth2RowCondition partitionThreeTwo :=
  fun h ↦ not_hasDistinctConjugatePartsGtOne_partitionThreeTwo
    (hasDistinctConjugatePartsGtOne_of_hasMainth2RowCondition h)

/-- Refutation of the converse presentation claim (row-difference form): over any field `k` of
characteristic zero, the isomorphism $M^\lambda_k / G^{\lambda,\max}_k \cong_{S_n} S^\lambda_k$
does not imply `HasMainth2RowCondition lam`, witnessed by $\lambda = (3, 2) \vdash 5$. -/
theorem not_converse_mainth2 (k : Type*) [Field k] [CharZero k] :
    ¬ (∀ {n : ℕ} (lam : n.Partition),
      Nonempty (SymmetricGroup.garnirMaxQuotientModule k lam ≅
        TauCeti.spechtModule (R := k) lam) →
      HasMainth2RowCondition lam) :=
  fun h ↦ not_hasMainth2RowCondition_partitionThreeTwo
    (h partitionThreeTwo (garnirMaxQuotientModule_iso_spechtModule_partitionThreeTwo k))

/-- Refutation of the converse presentation claim (distinct conjugate parts greater than $1$): over
any field `k` of characteristic zero, the isomorphism
$M^\lambda_k / G^{\lambda,\max}_k \cong_{S_n} S^\lambda_k$ does not imply
`HasDistinctConjugatePartsGtOne lam`, witnessed by $\lambda = (3, 2) \vdash 5$. -/
theorem not_converse_mainth2_distinctPartsGtOne (k : Type*) [Field k] [CharZero k] :
    ¬ (∀ {n : ℕ} (lam : n.Partition),
      Nonempty (SymmetricGroup.garnirMaxQuotientModule k lam ≅
        TauCeti.spechtModule (R := k) lam) →
      HasDistinctConjugatePartsGtOne lam) :=
  fun h ↦ not_hasDistinctConjugatePartsGtOne_partitionThreeTwo
    (h partitionThreeTwo (garnirMaxQuotientModule_iso_spechtModule_partitionThreeTwo k))

/-- Refutation of the columnwise equivalence for maximal Garnir generation: over any field `k` of
characteristic zero, $G^{\lambda,\max}_k = G^\lambda_k$ does not imply
$G^{\lambda,\max}_{k,c} = G^\lambda_{k,c}$ for all columns `c`, witnessed by
$\lambda = (3, 2) \vdash 5$ at column $c = 0$. -/
theorem not_garnirMax_eq_garnir_iff_forall_col (k : Type*) [Field k] [CharZero k] :
    ¬ (∀ {n : ℕ} (lam : n.Partition),
      SymmetricGroup.garnirMaxSubmodule k (YoungDiagram.ofPartition lam) =
        SymmetricGroup.garnirSubmodule k (YoungDiagram.ofPartition lam) ↔
      ∀ c : ℕ,
        SymmetricGroup.garnirMaxColSubmodule k (YoungDiagram.ofPartition lam) c =
          SymmetricGroup.garnirColSubmodule k (YoungDiagram.ofPartition lam) c) := by
  intro h
  have hcol := (h partitionThreeTwo).mp (garnirMaxSubmodule_eq_garnirSubmodule_partitionThreeTwo k)
  exact garnirMaxColSubmodule_partitionThreeTwo_zero_ne_garnirColSubmodule k (hcol 0)

/-! ## Non-vacuity witness -/

/-- The staircase partition $\lambda = (2, 1) \vdash 3$, used as a non-degenerate non-vacuity
witness for the maximal Garnir presentation hypotheses. -/
def partitionTwoOne : (3 : ℕ).Partition where
  parts := {2, 1}
  parts_pos hi := by simp at hi; omega
  parts_sum := by decide

/-- Non-vacuity witness: the staircase partition $\lambda = (2, 1) \vdash 3$ simultaneously
satisfies `HasDistinctConjugateParts`, `HasDistinctConjugatePartsGtOne`, `HasMainth2RowCondition`,
and the maximal Garnir Specht-module presentation over every characteristic-zero field `k`
(with a nontrivial, two-column, two-row Specht module). -/
theorem mainth_nonvacuous (k : Type*) [Field k] [CharZero k] :
    ∃ (n : ℕ) (lam : n.Partition),
      2 ≤ (YoungDiagram.ofPartition lam).colLen 0 ∧
      HasDistinctConjugateParts lam ∧
      HasMainth2RowCondition lam ∧
      Nonempty (SymmetricGroup.garnirMaxQuotientModule k lam ≅
        TauCeti.spechtModule (R := k) lam) := by
  have hc0 : (YoungDiagram.ofPartition partitionTwoOne).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_ofPartition]
    decide
  have hc1 : (YoungDiagram.ofPartition partitionTwoOne).colLen 1 = 1 := by
    rw [YoungDiagram.colLen_ofPartition]
    decide
  have hdist : HasDistinctConjugateParts partitionTwoOne := by
    rw [hasDistinctConjugateParts_iff_adjacent]
    intro c
    rcases c with _ | _ | c
    · left; rw [hc0, hc1]; omega
    · left
      rw [hc1, YoungDiagram.colLen_ofPartition]
      decide
    · right
      rw [YoungDiagram.colLen_ofPartition]
      simp [partitionTwoOne]
  have hrow1 : (YoungDiagram.ofPartition partitionTwoOne).rowLen 1 = 1 := by
    have hmem : (1, 0) ∈ YoungDiagram.ofPartition partitionTwoOne :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by rw [hc0]; omega)
    have hnot : (1, 1) ∉ YoungDiagram.ofPartition partitionTwoOne := by
      rw [YoungDiagram.mem_iff_lt_colLen, hc1]
      omega
    have hge : 1 ≤ (YoungDiagram.ofPartition partitionTwoOne).rowLen 1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hle : (YoungDiagram.ofPartition partitionTwoOne).rowLen 1 ≤ 1 := by
      by_contra hgt
      exact hnot (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    omega
  refine ⟨3, partitionTwoOne, by omega, hdist, ?_, mainth k hdist⟩
  refine ⟨fun i hi1 hi2 ↦ by omega, fun _ ↦ ?_⟩
  rw [hc0]
  exact hrow1

end Papers.arxiv_2307_00587
