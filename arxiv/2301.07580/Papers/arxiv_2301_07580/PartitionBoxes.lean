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

public import Papers.arxiv_2301_07580.MultiLR

import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Square-Grid Partition Boxes and the Littlewood–Richardson Star Product

This module formalizes under standard Lean axioms the square-grid partition boxes
$\mathcal{B}_n(t)$, the Littlewood–Richardson star operations $\star$, and **Lemma 2.2**
(`lem: B star`, \cite[Proposition 3.3]{GL2}) from Section 2.2 of `arXiv:2301.07580v1`:

## Main declarations

- **Square-grid partition boxes $\mathcal{B}_n(t)$**:
  `partitionBox`, `partitionBox_def`, `mem_partitionBox_iff`, `mem_partitionBox_iff_parts_card`,
  `conj_mem_partitionBox_iff`, `cast_mem_partitionBox_iff`, `partitionBox_mono`,
  `partitionBox_self`.
- **Binary and multi-factor $\star$ products**:
  `lrStar`, `multiLRStar`, `mem_lrStar_comm`, `lrStar_comm`, `littlewoodRichardsonCoeff_assoc`,
  `mem_lrStar_assoc`, `lrStar_assoc`, `multiLRStar_cons`, `multiLRStar_one`, `multiLRStar_two`.
- **Lemma 2.2 ($\mathcal{B}_n(t) \star \mathcal{B}_{n'}(t') = \mathcal{B}_{n+n'}(t+t')$)**:
  `partitionBox_lrStar_subset`, `partitionBox_lrStar_eq_nat`, `partitionBox_lrStar_eq`,
  `multiLRStar_partitionBox_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07580v1`), Section 2.2
(lines 204–215).
-/

@[expose] public section

open Finset YoungDiagram
open scoped BigOperators

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Square-Grid Partition Boxes and the Star Operation -/

/-- The square-grid partition box $\mathcal{B}_n(t) \subseteq \mathcal{P}(n)$ of partitions whose
Young diagram fits inside a $t \times t$ square ($\lambda_1 \le t$ and $l(\lambda) \le t$). -/
def partitionBox (n t : ℕ) : Set n.Partition :=
  {lam | (ofPartition lam).rowLen 0 ≤ t ∧ (ofPartition lam).colLen 0 ≤ t}

/-- Defining equation for `partitionBox`. -/
theorem partitionBox_def (n t : ℕ) :
    partitionBox n t =
      {lam | (ofPartition lam).rowLen 0 ≤ t ∧ (ofPartition lam).colLen 0 ≤ t} :=
  rfl

/-- Membership in `partitionBox n t` in terms of first-row and first-column lengths. -/
@[simp, grind =]
theorem mem_partitionBox_iff {n t : ℕ} {lam : n.Partition} :
    lam ∈ partitionBox n t ↔
      (ofPartition lam).rowLen 0 ≤ t ∧ (ofPartition lam).colLen 0 ≤ t :=
  Iff.rfl

/-- Membership in `partitionBox n t` in terms of $\lambda_1$ and the number of parts
`lam.parts.card`. -/
theorem mem_partitionBox_iff_parts_card {n t : ℕ} {lam : n.Partition} :
    lam ∈ partitionBox n t ↔ (ofPartition lam).rowLen 0 ≤ t ∧ lam.parts.card ≤ t := by
  rw [mem_partitionBox_iff, YoungDiagram.colLen_zero_ofPartition]

/-- `partitionBox n t` is closed under partition conjugation. -/
theorem conj_mem_partitionBox_iff {n t : ℕ} {lam : n.Partition} :
    lam.conjugate ∈ partitionBox n t ↔ lam ∈ partitionBox n t := by
  rw [mem_partitionBox_iff, mem_partitionBox_iff, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose, and_comm]

/-- `partitionBox` is preserved under casting along equalities of $n$. -/
theorem cast_mem_partitionBox_iff {m n t : ℕ} (h : m = n) {lam : m.Partition} :
    Equiv.cast (congrArg Nat.Partition h) lam ∈ partitionBox n t ↔ lam ∈ partitionBox m t := by
  subst h; rfl

/-- Monotonicity of `partitionBox` in the grid bound $t$. -/
theorem partitionBox_mono {n t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    partitionBox n t₁ ⊆ partitionBox n t₂ :=
  fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans h, h2.trans h⟩

/-- Every partition of $n$ belongs to `partitionBox n n`. -/
@[simp]
theorem partitionBox_self (n : ℕ) : partitionBox n n = Set.univ := by
  ext lam
  simp only [mem_partitionBox_iff_parts_card, Set.mem_univ, iff_true]
  refine ⟨?_, lam.card_parts_le⟩
  have hsum := card_eq_sum_range_rowLen (ofPartition lam)
    (le_max_left ((ofPartition lam).colLen 0) 1)
  rw [card_ofPartition] at hsum
  have hr0 : (ofPartition lam).rowLen 0 ≤
      ∑ i ∈ range (max ((ofPartition lam).colLen 0) 1), (ofPartition lam).rowLen i :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
  omega

/-- Binary Littlewood–Richardson star product $A \star B \subseteq \mathcal{P}(a + b)$ of subsets
$A \subseteq \mathcal{P}(a)$ and $B \subseteq \mathcal{P}(b)$. -/
def lrStar {a b : ℕ} (A : Set a.Partition) (B : Set b.Partition) : Set (a + b).Partition :=
  {lam | ∃ μ ∈ A, ∃ ν ∈ B, 0 < TauCeti.littlewoodRichardsonCoeff μ ν lam}

/-- Defining equation for `lrStar`. -/
theorem lrStar_def {a b : ℕ} (A : Set a.Partition) (B : Set b.Partition) :
    lrStar A B = {lam | ∃ μ ∈ A, ∃ ν ∈ B, 0 < TauCeti.littlewoodRichardsonCoeff μ ν lam} :=
  rfl

/-- Membership characterization for `lrStar`. -/
@[simp, grind =]
theorem mem_lrStar_iff {a b : ℕ} {A : Set a.Partition} {B : Set b.Partition}
    {lam : (a + b).Partition} :
    lam ∈ lrStar A B ↔ ∃ μ ∈ A, ∃ ν ∈ B, 0 < TauCeti.littlewoodRichardsonCoeff μ ν lam :=
  Iff.rfl

/-- Monotonicity of `lrStar` in both set arguments. -/
theorem lrStar_mono {a b : ℕ} {A₁ A₂ : Set a.Partition} {B₁ B₂ : Set b.Partition}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : lrStar A₁ B₁ ⊆ lrStar A₂ B₂ :=
  fun _ ⟨μ, hμ, ν, hν, hpos⟩ ↦ ⟨μ, hA hμ, ν, hB hν, hpos⟩

/-- Multi-factor Littlewood–Richardson star product $A_1 \star \cdots \star A_k \subseteq
\mathcal{P}(n)$ along a composition $\alpha : \mathrm{Fin}\, k \to \mathbb{N}$ with
$\sum_i \alpha_i = n$. -/
def multiLRStar {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin k, Set (α i).Partition) : Set n.Partition :=
  {lam | ∃ mu : (∀ i : Fin k, (α i).Partition), (∀ i, mu i ∈ A i) ∧ 0 < multiLR α hα lam mu}

/-- Defining equation for `multiLRStar`. -/
theorem multiLRStar_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin k, Set (α i).Partition) :
    multiLRStar α hα A =
      {lam | ∃ mu : (∀ i : Fin k, (α i).Partition), (∀ i, mu i ∈ A i) ∧ 0 < multiLR α hα lam mu} :=
  rfl

/-- Membership characterization for `multiLRStar`. -/
@[simp, grind =]
theorem mem_multiLRStar_iff {k n : ℕ} {α : Fin k → ℕ} {hα : ∑ i, α i = n}
    {A : ∀ i : Fin k, Set (α i).Partition} {lam : n.Partition} :
    lam ∈ multiLRStar α hα A ↔
      ∃ mu : (∀ i : Fin k, (α i).Partition), (∀ i, mu i ∈ A i) ∧ 0 < multiLR α hα lam mu :=
  Iff.rfl

/-- Monotonicity of `multiLRStar` in the factor sets. -/
theorem multiLRStar_mono {k n : ℕ} {α : Fin k → ℕ} {hα : ∑ i, α i = n}
    {A₁ A₂ : ∀ i : Fin k, Set (α i).Partition} (h : ∀ i, A₁ i ⊆ A₂ i) :
    multiLRStar α hα A₁ ⊆ multiLRStar α hα A₂ :=
  fun _ ⟨mu, hmu, hpos⟩ ↦ ⟨mu, fun i ↦ h i (hmu i), hpos⟩

/-- Commutativity of `lrStar` along `add_comm a b`. -/
theorem mem_lrStar_comm {a b : ℕ} {A : Set a.Partition} {B : Set b.Partition}
    {lam : (a + b).Partition} :
    lam ∈ lrStar A B ↔
      Equiv.cast (congrArg Nat.Partition (add_comm a b)) lam ∈ lrStar B A := by
  simp only [mem_lrStar_iff]
  exact ⟨fun ⟨μ, hμ, ν, hν, hpos⟩ ↦ ⟨ν, hν, μ, hμ, by rwa [← littlewoodRichardsonCoeff_comm]⟩,
    fun ⟨ν, hν, μ, hμ, hpos⟩ ↦ ⟨μ, hμ, ν, hν, by rwa [littlewoodRichardsonCoeff_comm]⟩⟩

/-- Set-level commutativity of `lrStar` transported along `add_comm a b`. -/
theorem lrStar_comm {a b : ℕ} (A : Set a.Partition) (B : Set b.Partition) :
    Equiv.cast (congrArg Nat.Partition (add_comm a b)) '' lrStar A B = lrStar B A := by
  ext lam'
  simp only [Set.mem_image]
  exact ⟨fun ⟨lam, hlam, h⟩ ↦ h ▸ mem_lrStar_comm.mp hlam, fun h ↦
    ⟨Equiv.cast (congrArg Nat.Partition (add_comm b a)) lam',
      by rw [mem_lrStar_comm]; simpa using h, by simp⟩⟩

/-- Associativity convolution identity for binary Littlewood–Richardson coefficients. -/
theorem littlewoodRichardsonCoeff_assoc {a b c : ℕ} (μ : a.Partition) (ν : b.Partition)
    (κ : c.Partition) (lam : (a + b + c).Partition) :
    (∑ θ : (a + b).Partition,
        TauCeti.littlewoodRichardsonCoeff μ ν θ *
          TauCeti.littlewoodRichardsonCoeff θ κ lam) =
      ∑ η : (b + c).Partition,
        TauCeti.littlewoodRichardsonCoeff μ η
          (Equiv.cast (congrArg Nat.Partition (add_assoc a b c)) lam) *
          TauCeti.littlewoodRichardsonCoeff ν κ η := by
  set X := Fin (a + b + c)
  have hcast_schur : ∀ {m n : ℕ} (h : m = n) (kap : m.Partition),
      TauCeti.schurPoly X ℤ (Equiv.cast (congrArg Nat.Partition h) kap) =
        TauCeti.schurPoly X ℤ kap := by
    intro m n h kap; subst h; rfl
  have hlhs : (TauCeti.schurPoly X ℤ μ * TauCeti.schurPoly X ℤ ν) * TauCeti.schurPoly X ℤ κ =
      ∑ kap : (a + b + c).Partition,
        ((∑ θ : (a + b).Partition,
          TauCeti.littlewoodRichardsonCoeff μ ν θ *
            TauCeti.littlewoodRichardsonCoeff θ κ kap : ℕ) : ℤ) •
          TauCeti.schurPoly X ℤ kap := by
    rw [TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff, sum_mul]
    simp_rw [smul_mul_assoc, TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff,
      smul_sum, smul_smul, ← natCast_zsmul]
    rw [sum_comm]
    refine sum_congr rfl fun kap _ ↦ ?_
    rw [Nat.cast_sum, sum_smul]
  let e : (a + b + c).Partition ≃ (a + (b + c)).Partition :=
    Equiv.cast (congrArg Nat.Partition (add_assoc a b c))
  have hrhs : TauCeti.schurPoly X ℤ μ * (TauCeti.schurPoly X ℤ ν * TauCeti.schurPoly X ℤ κ) =
      ∑ kap : (a + b + c).Partition,
        ((∑ η : (b + c).Partition,
          TauCeti.littlewoodRichardsonCoeff μ η (e kap) *
            TauCeti.littlewoodRichardsonCoeff ν κ η : ℕ) : ℤ) •
          TauCeti.schurPoly X ℤ kap := by
    rw [TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff, mul_sum]
    simp_rw [mul_smul_comm, TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff,
      smul_sum, smul_smul, mul_comm (TauCeti.littlewoodRichardsonCoeff ν κ _), ← natCast_zsmul]
    rw [sum_comm, ← Fintype.sum_equiv e _
      (fun kap' : (a + (b + c)).Partition ↦ ∑ x : (b + c).Partition,
        ((TauCeti.littlewoodRichardsonCoeff μ x kap' *
          TauCeti.littlewoodRichardsonCoeff ν κ x : ℕ) : ℤ) • TauCeti.schurPoly X ℤ kap')
      (fun kap ↦ sum_congr rfl fun η _ ↦ by rw [hcast_schur (add_assoc a b c) kap])]
    refine sum_congr rfl fun kap _ ↦ ?_
    rw [Nat.cast_sum, sum_smul]
  have hli := Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_schurPoly (R := ℤ) (σ := X) (n := a + b + c) (by simp [X]))
  have hdiff : ∑ kap : (a + b + c).Partition,
      (((∑ θ : (a + b).Partition, TauCeti.littlewoodRichardsonCoeff μ ν θ *
            TauCeti.littlewoodRichardsonCoeff θ κ kap : ℕ) : ℤ) -
        ((∑ η : (b + c).Partition, TauCeti.littlewoodRichardsonCoeff μ η (e kap) *
            TauCeti.littlewoodRichardsonCoeff ν κ η : ℕ) : ℤ)) •
        TauCeti.schurPoly X ℤ kap = 0 := by
    simp_rw [sub_smul, sum_sub_distrib, ← hlhs, ← hrhs, mul_assoc, sub_self]
  exact Int.ofNat.inj (sub_eq_zero.mp (hli _ hdiff lam))

/-- Membership associativity of `lrStar` along `add_assoc a b c`. -/
theorem mem_lrStar_assoc {a b c : ℕ} {A : Set a.Partition} {B : Set b.Partition}
    {C : Set c.Partition} {lam : (a + b + c).Partition} :
    lam ∈ lrStar (lrStar A B) C ↔
      Equiv.cast (congrArg Nat.Partition (add_assoc a b c)) lam ∈ lrStar A (lrStar B C) := by
  constructor
  · rintro ⟨θ, ⟨μ, hμ, ν, hν, h1⟩, κ, hκ, h2⟩
    have hsum : 0 < ∑ θ' : (a + b).Partition, TauCeti.littlewoodRichardsonCoeff μ ν θ' *
        TauCeti.littlewoodRichardsonCoeff θ' κ lam :=
      (mul_pos h1 h2).trans_le (single_le_sum
        (f := fun θ' ↦ TauCeti.littlewoodRichardsonCoeff μ ν θ' *
          TauCeti.littlewoodRichardsonCoeff θ' κ lam)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ θ))
    rw [littlewoodRichardsonCoeff_assoc] at hsum
    obtain ⟨η, _, hη⟩ := exists_ne_zero_of_sum_ne_zero hsum.ne'
    exact ⟨μ, hμ, η, ⟨ν, hν, κ, hκ, Nat.pos_of_ne_zero (right_ne_zero_of_mul hη)⟩,
      Nat.pos_of_ne_zero (left_ne_zero_of_mul hη)⟩
  · rintro ⟨μ, hμ, η, ⟨ν, hν, κ, hκ, h2⟩, h1⟩
    have hsum : 0 < ∑ η' : (b + c).Partition, TauCeti.littlewoodRichardsonCoeff μ η'
          (Equiv.cast (congrArg Nat.Partition (add_assoc a b c)) lam) *
          TauCeti.littlewoodRichardsonCoeff ν κ η' :=
      (mul_pos h1 h2).trans_le (single_le_sum
        (f := fun η' ↦ TauCeti.littlewoodRichardsonCoeff μ η'
            (Equiv.cast (congrArg Nat.Partition (add_assoc a b c)) lam) *
            TauCeti.littlewoodRichardsonCoeff ν κ η')
        (fun _ _ ↦ Nat.zero_le _) (mem_univ η))
    rw [← littlewoodRichardsonCoeff_assoc] at hsum
    obtain ⟨θ, _, hθ⟩ := exists_ne_zero_of_sum_ne_zero hsum.ne'
    exact ⟨θ, ⟨μ, hμ, ν, hν, Nat.pos_of_ne_zero (left_ne_zero_of_mul hθ)⟩, κ, hκ,
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hθ)⟩

/-- Set-level associativity of `lrStar` transported along `add_assoc a b c`. -/
theorem lrStar_assoc {a b c : ℕ} (A : Set a.Partition) (B : Set b.Partition)
    (C : Set c.Partition) :
    Equiv.cast (congrArg Nat.Partition (add_assoc a b c)) '' lrStar (lrStar A B) C =
      lrStar A (lrStar B C) := by
  ext lam'
  simp only [Set.mem_image]
  exact ⟨fun ⟨lam, hlam, h⟩ ↦ h ▸ mem_lrStar_assoc.mp hlam, fun h ↦
    ⟨Equiv.cast (congrArg Nat.Partition (add_assoc a b c).symm) lam',
      by rw [mem_lrStar_assoc]; simpa using h, by simp⟩⟩

/-- Compatibility of `multiLRStar` with `Fin (k + 1)` head-tail splitting into `lrStar`. -/
theorem multiLRStar_cons {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin (k + 1), Set (α i).Partition) (lam : n.Partition) :
    lam ∈ multiLRStar α hα A ↔
      Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam ∈
        lrStar (A 0) (multiLRStar (fun j ↦ α j.succ) rfl (fun j ↦ A j.succ)) := by
  simp only [mem_multiLRStar_iff, mem_lrStar_iff]
  constructor
  · rintro ⟨mu, hmu, hpos⟩
    rw [multiLR_cons] at hpos
    obtain ⟨θ, _, hθ⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨mu 0, hmu 0, θ, ⟨fun j ↦ mu j.succ, fun j ↦ hmu j.succ,
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hθ)⟩,
      Nat.pos_of_ne_zero (left_ne_zero_of_mul hθ)⟩
  · rintro ⟨μ₀, hμ₀, θ, ⟨mu', hmu', h2⟩, h1⟩
    refine ⟨Fin.cons μ₀ mu', fun i ↦ Fin.cases hμ₀ hmu' i, ?_⟩
    rw [multiLR_cons]; simp only [Fin.cons_zero, Fin.cons_succ]
    exact (mul_pos h1 h2).trans_le (single_le_sum
      (f := fun θ' ↦ TauCeti.littlewoodRichardsonCoeff μ₀ θ'
          (Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam) *
          multiLR (fun j ↦ α j.succ) rfl θ' mu')
      (fun _ _ ↦ Nat.zero_le _) (mem_univ θ))

/-- At $k = 1$, `multiLRStar` transports $A_0$ along $\alpha_0 = n$. -/
theorem multiLRStar_one {n : ℕ} (α : Fin 1 → ℕ) (hα : ∑ i, α i = n)
    (A : ∀ i : Fin 1, Set (α i).Partition) :
    multiLRStar α hα A =
      Equiv.cast (congrArg Nat.Partition (by simpa using hα)) '' (A 0) := by
  classical
  have h0 : α 0 = n := by simpa using hα
  subst h0; ext lam
  simp only [mem_multiLRStar_iff, multiLR_one, Set.mem_image, Equiv.cast_refl, Equiv.refl_apply]
  constructor
  · rintro ⟨mu, hmu, hpos⟩
    by_cases h : lam = mu 0
    · exact ⟨mu 0, hmu 0, h.symm⟩
    · simp [h] at hpos
  · rintro ⟨μ, hμ, rfl⟩
    let mu : ∀ i : Fin 1, (α i).Partition := fun i ↦ (Fin.eq_zero i).symm ▸ μ
    exact ⟨mu, fun i ↦ by fin_cases i; exact hμ, by simp [mu]⟩

/-- At $k = 2$, `multiLRStar ![a, b]` coincides with `lrStar`. -/
theorem multiLRStar_two {a b : ℕ} (A : Set a.Partition) (B : Set b.Partition) :
    multiLRStar ![a, b] (by simp)
        (Fin.cons (α := fun i : Fin 2 ↦ Set (![a, b] i).Partition) A
          (Fin.cons (α := fun i : Fin 1 ↦ Set (![a, b] i.succ).Partition) B
            (fun i ↦ i.elim0))) =
      lrStar A B := by
  ext lam
  simp only [mem_multiLRStar_iff, mem_lrStar_iff]
  constructor
  · rintro ⟨mu, hmu, hpos⟩
    let μ : a.Partition := mu 0
    let ν : b.Partition := mu 1
    have hmu_eq : mu = Fin.cons (α := fun i : Fin 2 ↦ (![a, b] i).Partition) μ
        (Fin.cons (α := fun i : Fin 1 ↦ (![a, b] i.succ).Partition) ν (fun i ↦ i.elim0)) := by
      funext i; fin_cases i <;> rfl
    rw [hmu_eq, multiLR_two] at hpos
    exact ⟨μ, hmu 0, ν, hmu 1, hpos⟩
  · rintro ⟨μ, hμ, ν, hν, hpos⟩
    refine ⟨Fin.cons (α := fun i : Fin 2 ↦ (![a, b] i).Partition) μ
        (Fin.cons (α := fun i : Fin 1 ↦ (![a, b] i.succ).Partition) ν (fun i ↦ i.elim0)),
      fun i ↦ by fin_cases i <;> assumption, ?_⟩
    rwa [multiLR_two]

/-! ### Section 2: Proof of Lemma 2.2 -/

private theorem half_lt_iff {n t : ℕ} : (n : ℚ) / 2 < (t : ℚ) ↔ n < 2 * t := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm (t : ℚ) 2]
  norm_cast

private def addOnesRows (D : YoungDiagram) (k : ℕ) : YoungDiagram :=
  ofRowLensFin (n := max (D.colLen 0) k)
    (fun i ↦ if (i : ℕ) < k then D.rowLen i + 1 else D.rowLen i)
    (show Antitone _ from fun i j hij ↦ by
      have hanti := D.rowLen_anti i j hij; split_ifs <;> omega)

private theorem rowLen_addOnesRows (D : YoungDiagram) (k r : ℕ) :
    (addOnesRows D k).rowLen r = if r < k then D.rowLen r + 1 else D.rowLen r := by
  by_cases hr : r < max (D.colLen 0) k
  · exact rowLen_ofRowLensFin _ _ ⟨r, hr⟩
  · have hcol : D.colLen 0 ≤ r := (le_max_left _ _).trans (not_lt.mp hr)
    have hk : ¬ r < k := not_lt.mpr ((le_max_right _ _).trans (not_lt.mp hr))
    rw [addOnesRows, rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hr),
      ite_eq_right hk, rowLen_eq_zero_of_colLen_le hcol]

private theorem card_addOnesRows (D : YoungDiagram) (k : ℕ) :
    (addOnesRows D k).card = D.card + k := by
  set N := max (D.colLen 0) k
  rw [addOnesRows, card_ofRowLensFin, card_eq_sum_range_rowLen D (le_max_left (D.colLen 0) k),
    ← Fin.sum_univ_eq_sum_range _ N]
  have h1 : ∀ i : Fin N, (if (i : ℕ) < k then D.rowLen i + 1 else D.rowLen i) =
      D.rowLen i + if (i : ℕ) < k then 1 else 0 := fun i ↦ by split_ifs <;> omega
  simp_rw [h1, sum_add_distrib]; congr 1
  have hsub : range k ⊆ range N :=
    range_subset.mpr fun x hx ↦ mem_range.mpr (hx.trans_le (le_max_right _ _))
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r < k then 1 else 0) N,
    ← sum_subset hsub fun r _ hr ↦ by simp [mem_range.not.mp hr],
    sum_congr rfl fun r hr ↦ ite_eq_left (mem_range.mp hr)]
  simp

private theorem colLen_zero_addOnesRows (D : YoungDiagram) (k : ℕ) :
    (addOnesRows D k).colLen 0 = max (D.colLen 0) k := by
  refine le_antisymm (colLen_zero_ofRowLensFin_le _ _) (max_le ?_ ?_)
  · by_contra hlt
    have hr : 0 < D.rowLen ((addOnesRows D k).colLen 0) :=
      mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (not_le.mp hlt))
    have h0 := rowLen_eq_zero_of_colLen_le (le_rfl : (addOnesRows D k).colLen 0 ≤ _)
    rw [rowLen_addOnesRows] at h0; split_ifs at h0; omega
  · by_contra hlt
    have h0 := rowLen_eq_zero_of_colLen_le (le_rfl : (addOnesRows D k).colLen 0 ≤ _)
    rw [rowLen_addOnesRows, ite_eq_left (not_le.mp hlt)] at h0; omega

private theorem nonempty_lrTableau_addOnesRows {μ lam₀ ν₀ : YoungDiagram} (k : ℕ)
    (h : Nonempty (TauCeti.LRTableau μ lam₀ ν₀)) :
    Nonempty (TauCeti.LRTableau μ (addOnesRows lam₀ k) (addOnesRows ν₀ k)) := by
  obtain ⟨T₀⟩ := h
  set lam₁ := addOnesRows lam₀ k
  set ν₁ := addOnesRows ν₀ k
  set K := max (lam₀.colLen 0) k + 1
  let m : ℕ → ℕ → ℕ := fun i l ↦ T₀.1.rowCount i l + if i < k ∧ l = i then 1 else 0
  have hind : ∀ (a y : ℕ),
      (∑ b ∈ range y, if a < k ∧ b = a then 1 else 0) = if a < k ∧ a < y then 1 else 0 :=
    fun a y ↦ by
      by_cases ha : a < k ∧ a < y
      · rw [sum_eq_single a (fun b _ hb ↦ by simp [hb]) (fun hm ↦ absurd (mem_range.mpr ha.2) hm),
          ite_eq_left ⟨ha.1, rfl⟩, ite_eq_left ha]
      · rw [ite_eq_right ha]
        exact sum_eq_zero fun b hb ↦ ite_eq_right fun ⟨hak, rfl⟩ ↦ ha ⟨hak, mem_range.mp hb⟩
  have hle : μ ≤ lam₁ := le_iff_forall_rowLen_le.mpr fun i ↦ by
    have h0 := rowLen_le_of_le T₀.1.le i; rw [rowLen_addOnesRows]; split_ifs <;> omega
  have hT₀_sum : ∀ i, ∑ l ∈ range K, T₀.1.rowCount i l = lam₀.rowLen i - μ.rowLen i := fun i ↦ by
    by_cases hi : i < lam₀.colLen 0
    · refine TauCeti.SkewSemistandardYoungTableau.sum_range_rowCount_of_forall_lt T₀.1
        fun j _ _ ↦ (T₀.entry_le i j).trans_lt ?_
      have : lam₀.colLen 0 ≤ max (lam₀.colLen 0) k := le_max_left _ _; omega
    · rw [sum_eq_zero fun l _ ↦
            TauCeti.SkewSemistandardYoungTableau.rowCount_eq_zero_of_colLen_le T₀.1
              (not_lt.mp hi) l,
        rowLen_eq_zero_of_colLen_le (not_lt.mp hi), Nat.zero_sub]
  have hsum : ∀ i, ∑ l ∈ range K, m i l = lam₁.rowLen i - μ.rowLen i := fun i ↦ by
    have h0 := rowLen_le_of_le T₀.1.le i
    have hkK : k < K := Nat.lt_succ_of_le (le_max_right _ _)
    dsimp only [lam₁]
    simp only [m, sum_add_distrib, hT₀_sum, hind, rowLen_addOnesRows]; split_ifs <;> omega
  have hcol : ∀ i x, μ.rowLen (i + 1) + ∑ l ∈ range (x + 1), m (i + 1) l ≤
      μ.rowLen i + ∑ l ∈ range x, m i l := fun i x ↦ by
    have h0 := T₀.1.rowLen_add_sum_range_rowCount_succ_le i x
    simp only [m, sum_add_distrib, hind]; split_ifs <;> omega
  have hzero : ∀ i l, K ≤ l → m i l = 0 := fun i l hl ↦ by
    have hkK : k < K := Nat.lt_succ_of_le (le_max_right _ _)
    have hcolK : lam₀.colLen 0 < K := Nat.lt_succ_of_le (le_max_left _ _)
    have hrc0 : T₀.1.rowCount i l = 0 := by
      by_cases hi : i < lam₀.colLen 0
      · rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def, card_eq_zero, filter_eq_empty_iff]
        intro j _ hTj; have := T₀.entry_le i j; omega
      · exact TauCeti.SkewSemistandardYoungTableau.rowCount_eq_zero_of_colLen_le T₀.1
          (not_lt.mp hi) l
    simp only [m, hrc0, zero_add]; split_ifs <;> omega
  let T₁ := TauCeti.SkewSemistandardYoungTableau.ofRowCount hle K m hsum hcol
  have hrc₁ : ∀ i l, T₁.rowCount i l = m i l :=
    TauCeti.SkewSemistandardYoungTableau.rowCount_ofRowCount hle hsum hcol hzero
  have hind' : ∀ (c y : ℕ),
      (∑ r ∈ range y, if r < k ∧ c = r then 1 else 0) = if c < k ∧ c < y then 1 else 0 :=
    fun c y ↦ by rw [← hind c y]; exact sum_congr rfl fun r _ ↦ by split_ifs <;> omega
  have hlam₁_col : lam₁.colLen 0 ≤ K := by rw [colLen_zero_addOnesRows]; exact Nat.le_succ _
  have hlam₀_col : lam₀.colLen 0 ≤ K := (le_max_left _ _).trans (Nat.le_succ _)
  refine ⟨⟨T₁, funext fun l ↦ ?_, ?_⟩⟩
  · rw [← TauCeti.SkewSemistandardYoungTableau.sum_range_rowCount_eq_content T₁ l hlam₁_col]
    simp_rw [hrc₁, m]
    dsimp only [ν₁]
    rw [sum_add_distrib,
      TauCeti.SkewSemistandardYoungTableau.sum_range_rowCount_eq_content T₀.1 l hlam₀_col,
      T₀.2.1, rowLen_addOnesRows, hind']
    have hkK : k < K := Nat.lt_succ_of_le (le_max_right _ _)
    split_ifs <;> omega
  · rw [TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]
    intro l x
    have hlat₀ := (TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff T₀.1).mp
      T₀.2.2 l x
    simp_rw [hrc₁, m, sum_add_distrib, hind']; split_ifs <;> omega

private def subOnesRows (D : YoungDiagram) (k : ℕ)
    (hdrop : k = 0 ∨ D.rowLen k < D.rowLen (k - 1)) : YoungDiagram :=
  ofRowLensFin (n := D.colLen 0) (fun i ↦ if (i : ℕ) < k then D.rowLen i - 1 else D.rowLen i)
    (show Antitone _ from fun i j hij ↦ by
      have hanti := D.rowLen_anti i j hij
      split_ifs with hjk hik
      · omega
      · omega
      · rcases hdrop with rfl | hlt
        · omega
        · have := D.rowLen_anti i (k - 1) (by omega); have := D.rowLen_anti k j (not_lt.mp hjk)
          omega
      · exact hanti)

private theorem rowLen_subOnesRows (D : YoungDiagram) (k : ℕ)
    (hdrop : k = 0 ∨ D.rowLen k < D.rowLen (k - 1)) (r : ℕ) :
    (subOnesRows D k hdrop).rowLen r = if r < k then D.rowLen r - 1 else D.rowLen r := by
  by_cases hr : r < D.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨r, hr⟩
  · rw [subOnesRows, rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hr),
      rowLen_eq_zero_of_colLen_le (not_lt.mp hr)]; split_ifs <;> rfl

private theorem addOnesRows_subOnesRows (D : YoungDiagram) (k : ℕ)
    (hk : k ≤ D.colLen 0) (hdrop : k = 0 ∨ D.rowLen k < D.rowLen (k - 1)) :
    addOnesRows (subOnesRows D k hdrop) k = D := by
  apply rowLen_injective; ext r; rw [rowLen_addOnesRows, rowLen_subOnesRows]
  split_ifs with hr
  · have : 0 < D.rowLen r := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hr.trans_le hk)); omega
  · rfl

private theorem colLen_zero_subOnesRows_le (D : YoungDiagram) (k : ℕ)
    (hdrop : k = 0 ∨ D.rowLen k < D.rowLen (k - 1)) :
    (subOnesRows D k hdrop).colLen 0 ≤ D.colLen 0 := colLen_zero_ofRowLensFin_le _ _

private theorem rowLen_zero_add_colLen_zero_le_card_add_one (D : YoungDiagram) :
    D.rowLen 0 + D.colLen 0 ≤ D.card + 1 := by
  rcases Nat.eq_zero_or_pos (D.colLen 0) with h0 | hpos
  · rw [h0, rowLen_eq_zero_of_colLen_le (le_of_eq h0)]; omega
  · obtain ⟨m, hm⟩ : ∃ m, D.colLen 0 = m + 1 := ⟨D.colLen 0 - 1, by omega⟩
    rw [card_eq_sum_range_rowLen D le_rfl, hm, sum_range_succ']
    have hones : m ≤ ∑ i ∈ range m, D.rowLen (i + 1) := by
      calc m = ∑ _i ∈ range m, 1 := by simp
        _ ≤ ∑ i ∈ range m, D.rowLen (i + 1) := sum_le_sum fun i hi ↦ mem_iff_lt_rowLen.mp
            (mem_iff_lt_colLen.mpr (by rw [hm]; exact Nat.succ_lt_succ (mem_range.mp hi)))
    omega

/-- Unconditional inclusion $\mathcal{B}_n(t) \star \mathcal{B}_{n'}(t') \subseteq
\mathcal{B}_{n+n'}(t+t')$. -/
theorem partitionBox_lrStar_subset {n n' t t' : ℕ} :
    lrStar (partitionBox n t) (partitionBox n' t') ⊆ partitionBox (n + n') (t + t') := by
  rintro lam ⟨μ, ⟨hμr, hμc⟩, ν, ⟨hνr, hνc⟩, hpos⟩
  have h1 := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hpos.ne'
  have hpos_conj : 0 < TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate lam.conjugate := by
    rwa [littlewoodRichardsonCoeff_conj]
  have h2 := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hpos_conj.ne'
  simp only [ofPartition_conjugate, rowLen_transpose] at h2
  exact ⟨by omega, by omega⟩

private theorem mem_lrStar_one_of_corner {m s : ℕ} {lam : (m + 1).Partition} (r₀ : ℕ)
    (hr₀ : r₀ < (ofPartition lam).colLen 0)
    (hdrop : (ofPartition lam).rowLen (r₀ + 1) < (ofPartition lam).rowLen r₀)
    (hr_bd : (if r₀ = 0 then (ofPartition lam).rowLen 0 - 1 else (ofPartition lam).rowLen 0) ≤ s)
    (hc_bd : (ofPartition lam).colLen 0 ≤ s) :
    lam ∈ lrStar (partitionBox m s) (partitionBox 1 1) := by
  set D := ofPartition lam
  have hDcard : D.card = m + 1 := card_ofPartition lam
  let p₁ : (1 : ℕ).Partition := Nat.Partition.indiscrete 1
  have hp₁_mem : p₁ ∈ partitionBox 1 1 := by
    rw [mem_partitionBox_iff_parts_card, rowLen_ofPartition,
      Nat.Partition.indiscrete_parts one_ne_zero, Multiset.sort_singleton]
    simp
  let D₀ := ofRowLensFin (n := D.colLen 0)
    (fun i ↦ if (i : ℕ) = r₀ then D.rowLen r₀ - 1 else D.rowLen i)
    (show Antitone _ from fun i j hij ↦ by
      have hanti := D.rowLen_anti i j hij
      split_ifs with hj hi
      · omega
      · rw [← hj]; omega
      · have hj1 := D.rowLen_anti (r₀ + 1) j (by omega); omega
      · exact hanti)
  have hD₀_row : ∀ i, D₀.rowLen i = if i = r₀ then D.rowLen r₀ - 1 else D.rowLen i := fun i ↦ by
    by_cases hi : i < D.colLen 0
    · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        rowLen_eq_zero_of_colLen_le (not_lt.mp hi), ite_eq_right (by omega)]
  have hD₀_card : D₀.card = m := by
    rw [card_ofRowLensFin,
      Fin.sum_univ_eq_sum_range (fun i ↦ if i = r₀ then D.rowLen r₀ - 1 else D.rowLen i)]
    have hDsum := card_eq_sum_range_rowLen D le_rfl
    have hmem : r₀ ∈ range (D.colLen 0) := mem_range.mpr hr₀
    have h1 := add_sum_erase (range (D.colLen 0))
      (fun i ↦ if i = r₀ then D.rowLen r₀ - 1 else D.rowLen i) hmem
    have h2 := add_sum_erase (range (D.colLen 0)) D.rowLen hmem
    have herase : ∑ x ∈ (range (D.colLen 0)).erase r₀,
        (if x = r₀ then D.rowLen r₀ - 1 else D.rowLen x) =
        ∑ x ∈ (range (D.colLen 0)).erase r₀, D.rowLen x :=
      sum_congr rfl fun x hx ↦ ite_eq_right (ne_of_mem_erase hx)
    rw [ite_eq_left rfl, herase] at h1; omega
  have hinter : D.InterlacedBy D₀ := interlacedBy_iff.mpr fun i ↦ by
    rw [hD₀_row]; split_ifs with hi
    · subst hi; exact ⟨by omega, Nat.sub_le _ _⟩
    · exact ⟨D.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩
  let μ : m.Partition := D₀.toPartition hD₀_card
  have hμ_mem : μ ∈ partitionBox m s := by
    rw [mem_partitionBox_iff, ofPartition_toPartition, hD₀_row]
    refine ⟨?_, (colLen_zero_ofRowLensFin_le _ _).trans hc_bd⟩
    split_ifs with h0
    · subst h0; simpa using hr_bd
    · simpa [Ne.symm h0] using hr_bd
  have hlr : TauCeti.littlewoodRichardsonCoeff μ p₁ lam = 1 := by
    rw [← TauCeti.finrank_hom_spechtModule_outerTensorInd,
      TauCeti.finrank_hom_spechtModule_outerTensorInd_indiscrete,
      ofPartition_toPartition, ite_eq_left hinter]
  exact ⟨μ, hμ_mem, p₁, hp₁_mem, by omega⟩

private theorem partitionBox_lrStar_one_eq {m s : ℕ} (hm : m < 2 * s) :
    lrStar (partitionBox m s) (partitionBox 1 1) = partitionBox (m + 1) (s + 1) := by
  refine Set.Subset.antisymm partitionBox_lrStar_subset ?_
  intro lam ⟨hlamr, hlamc⟩
  have hDcard : (ofPartition lam).card = m + 1 := card_ofPartition lam
  have hsum_rc := rowLen_zero_add_colLen_zero_le_card_add_one (ofPartition lam)
  have row_case : ∀ (lam' : (m + 1).Partition),
      (ofPartition lam').rowLen 0 = s + 1 → (ofPartition lam').colLen 0 ≤ s →
      lam' ∈ lrStar (partitionBox m s) (partitionBox 1 1) := fun lam' hr hc ↦ by
    have hEcard : (ofPartition lam').card = m + 1 := card_ofPartition lam'
    have hr1 : (ofPartition lam').rowLen 1 < (ofPartition lam').rowLen 0 := by
      by_contra hge
      have h2 := card_eq_sum_range_rowLen (ofPartition lam')
        (le_max_left ((ofPartition lam').colLen 0) 2)
      have hsub : ({0, 1} : Finset ℕ) ⊆ range (max ((ofPartition lam').colLen 0) 2) := fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx; exact mem_range.mpr (by omega)
      have hle2 := sum_le_sum_of_subset (f := (ofPartition lam').rowLen) hsub
      simp only [sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle2; omega
    have h1col : 0 < (ofPartition lam').colLen 0 :=
      lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr (by omega : 0 < (ofPartition lam').rowLen 0))
    exact mem_lrStar_one_of_corner 0 h1col hr1 (by simp only [↓reduceIte, hr]; omega) hc
  by_cases hr : (ofPartition lam).rowLen 0 = s + 1
  · exact row_case lam hr (by omega)
  · by_cases hc : (ofPartition lam).colLen 0 = s + 1
    · obtain ⟨μ, hμ, ν, hν, hpos⟩ := row_case lam.conjugate
        (by rw [ofPartition_conjugate, rowLen_transpose]; exact hc)
        (by rw [ofPartition_conjugate, colLen_transpose]; omega)
      exact ⟨μ.conjugate, conj_mem_partitionBox_iff.mpr hμ, ν.conjugate,
        conj_mem_partitionBox_iff.mpr hν, by
          rw [← littlewoodRichardsonCoeff_conj, Nat.Partition.conjugate_conjugate,
            Nat.Partition.conjugate_conjugate]; exact hpos⟩
    · have hc_pos : 1 ≤ (ofPartition lam).colLen 0 := by
        by_contra h0
        have := card_eq_sum_range_rowLen (ofPartition lam) (Nat.eq_zero_of_not_pos h0).le
        simp [hDcard] at this
      set r₀ := (ofPartition lam).colLen 0 - 1
      have hr₀_pos : 1 ≤ (ofPartition lam).rowLen r₀ := mem_iff_lt_rowLen.mp
        (mem_iff_lt_colLen.mpr (by omega : r₀ < (ofPartition lam).colLen 0))
      have hr₀_next : (ofPartition lam).rowLen (r₀ + 1) = 0 :=
        rowLen_eq_zero_of_colLen_le (by omega)
      exact mem_lrStar_one_of_corner r₀ (by omega) (by omega) (by split_ifs <;> omega) (by omega)

private theorem lr_pos_addOnesCols {a b₀ b₁ : ℕ} {μ : a.Partition} {ν₀ : b₀.Partition}
    {lam₀ : (a + b₀).Partition} (k : ℕ)
    (hpos : 0 < TauCeti.littlewoodRichardsonCoeff μ ν₀ lam₀)
    (hν₁ : ((addOnesRows (ofPartition ν₀).transpose k).transpose).card = b₁)
    (hlam₁ : ((addOnesRows (ofPartition lam₀).transpose k).transpose).card = a + b₁) :
    0 < TauCeti.littlewoodRichardsonCoeff μ
      (((addOnesRows (ofPartition ν₀).transpose k).transpose).toPartition hν₁)
      (((addOnesRows (ofPartition lam₀).transpose k).transpose).toPartition hlam₁) := by
  set ν₁ := ((addOnesRows (ofPartition ν₀).transpose k).transpose).toPartition hν₁
  set lam₁ := ((addOnesRows (ofPartition lam₀).transpose k).transpose).toPartition hlam₁
  rw [← littlewoodRichardsonCoeff_conj, TauCeti.littlewoodRichardsonCoeff_def]
  have hpos_conj :
      0 < TauCeti.littlewoodRichardsonCoeff μ.conjugate ν₀.conjugate lam₀.conjugate := by
    rwa [littlewoodRichardsonCoeff_conj]
  rw [TauCeti.littlewoodRichardsonCoeff_def] at hpos_conj
  have hne₀ := nonempty_lrTableau_addOnesRows k (Nat.card_pos_iff.mp hpos_conj).1
  have h1 : ofPartition lam₁.conjugate = addOnesRows (ofPartition lam₀.conjugate) k := by
    rw [ofPartition_conjugate, ofPartition_toPartition, transpose_transpose, ofPartition_conjugate]
  have h2 : ofPartition ν₁.conjugate = addOnesRows (ofPartition ν₀.conjugate) k := by
    rw [ofPartition_conjugate, ofPartition_toPartition, transpose_transpose, ofPartition_conjugate]
  rw [h1, h2]
  exact Nat.card_pos_iff.mpr ⟨hne₀, inferInstance⟩

private theorem partitionBox_odd_delete_first_row {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ih : ∀ n₁ n₁' t₁ t₁' : ℕ, n₁ + n₁' < (2 * a + 1) + (2 * b + 1) →
      n₁ < 2 * t₁ → t₁ ≤ n₁ → n₁' < 2 * t₁' → t₁' ≤ n₁' →
      partitionBox (n₁ + n₁') (t₁ + t₁') ⊆ lrStar (partitionBox n₁ t₁) (partitionBox n₁' t₁'))
    {lam : ((2 * a + 1) + (2 * b + 1)).Partition}
    (hr2 : 2 ≤ (ofPartition lam).rowLen 0)
    (hrb : (ofPartition lam).rowLen 0 ≤ b + 1)
    (hc : (ofPartition lam).colLen 0 ≤ a + b + 2) :
    lam ∈ lrStar (partitionBox (2 * a + 1) (a + 1)) (partitionBox (2 * b + 1) (b + 1)) := by
  set D := ofPartition lam
  set r := D.rowLen 0
  have hcardD : D.card = (2 * a + 1) + (2 * b + 1) := card_ofPartition lam
  have hr_col : r = D.transpose.colLen 0 := (colLen_transpose D 0).symm
  have hdrop : r = 0 ∨ D.transpose.rowLen r < D.transpose.rowLen (r - 1) := Or.inr <| by
    rw [rowLen_eq_zero_of_colLen_le (le_of_eq hr_col.symm)]
    exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : r - 1 < D.transpose.colLen 0))
  set E₀ := subOnesRows D.transpose r hdrop
  set D₀ := E₀.transpose
  have haddE : addOnesRows E₀ r = D.transpose :=
    addOnesRows_subOnesRows D.transpose r (le_of_eq hr_col) hdrop
  have hD₀_card : D₀.card = (2 * a + 1) + (2 * b + 1 - r) := by
    have hEcard := card_addOnesRows E₀ r
    rw [haddE, card_transpose, hcardD] at hEcard; rw [card_transpose]; omega
  let lam₀ : ((2 * a + 1) + (2 * b + 1 - r)).Partition := D₀.toPartition hD₀_card
  have hlam₀_mem : lam₀ ∈ partitionBox ((2 * a + 1) + (2 * b + 1 - r)) ((a + 1) + b) := by
    rw [mem_partitionBox_iff, ofPartition_toPartition]
    have hcol₀ : D₀.colLen 0 = D.colLen 0 - 1 := by
      rw [colLen_transpose, rowLen_subOnesRows, ite_eq_left (by omega : 0 < r), rowLen_transpose]
    have hrow₀ : D₀.rowLen 0 ≤ r := by
      rw [rowLen_transpose]
      exact (colLen_zero_subOnesRows_le D.transpose r hdrop).trans (le_of_eq hr_col.symm)
    exact ⟨by omega, by omega⟩
  obtain ⟨μ, hμ, ν₀, ⟨hν₀r, hν₀c⟩, hpos₀⟩ := ih (2 * a + 1) (2 * b + 1 - r) (a + 1) b
    (by omega) (by omega) (by omega) (by omega) (by omega) hlam₀_mem
  have hν₁_card : ((addOnesRows (ofPartition ν₀).transpose r).transpose).card = 2 * b + 1 := by
    rw [card_transpose, card_addOnesRows, card_transpose, card_ofPartition]; omega
  have hlam₁_card : ((addOnesRows (ofPartition lam₀).transpose r).transpose).card =
      (2 * a + 1) + (2 * b + 1) := by
    rw [ofPartition_toPartition, transpose_transpose, haddE, transpose_transpose]; exact hcardD
  have hpos₁ := lr_pos_addOnesCols r hpos₀ hν₁_card hlam₁_card
  have hlam₁_eq : ((addOnesRows (ofPartition lam₀).transpose r).transpose).toPartition hlam₁_card =
      lam := by
    apply ofPartition_injective
    rw [ofPartition_toPartition, ofPartition_toPartition, transpose_transpose, haddE,
      transpose_transpose]
  rw [hlam₁_eq] at hpos₁
  set ν := ((addOnesRows (ofPartition ν₀).transpose r).transpose).toPartition hν₁_card
  have hν_mem : ν ∈ partitionBox (2 * b + 1) (b + 1) := by
    rw [mem_partitionBox_iff, ofPartition_toPartition, rowLen_transpose, colLen_transpose,
      colLen_zero_addOnesRows, rowLen_addOnesRows, ite_eq_left (by omega : 0 < r),
      colLen_transpose, rowLen_transpose]
    exact ⟨max_le (hν₀r.trans (Nat.le_succ b)) hrb, Nat.succ_le_succ hν₀c⟩
  exact ⟨μ, hμ, ν, hν_mem, hpos₁⟩

/-! #### Column-shift Littlewood–Richardson tableau construction for the odd-odd boundary case -/

private theorem card_eq_sum_range_colLen (D : YoungDiagram) {N : ℕ} (hN : D.rowLen 0 ≤ N) :
    D.card = ∑ c ∈ range N, D.colLen c := by
  have hN' : D.transpose.colLen 0 ≤ N := by rwa [colLen_transpose]
  rw [← card_transpose, card_eq_sum_range_rowLen D.transpose hN']
  exact sum_congr rfl fun c _ ↦ rowLen_transpose D c

private theorem colLen_anti (D : YoungDiagram) : Antitone D.colLen := fun c₁ c₂ h ↦ by
  rw [← rowLen_transpose, ← rowLen_transpose]; exact D.transpose.rowLen_anti c₁ c₂ h

private def colShiftSSYT {μ D : YoungDiagram} (hle : μ ≤ D) (shift0 : Bool)
    (hrow : shift0 = true → D.colLen 1 ≤ μ.colLen 0) :
    TauCeti.SkewSemistandardYoungTableau μ D where
  entry r c :=
    if (r, c) ∈ D ∧ (r, c) ∉ μ then
      (r - μ.colLen c) + (if shift0 = true ∧ c = 0 then 1 else 0)
    else 0
  le := hle
  row_weak' {r c₁ c₂} hc h₁ h₂ := by
    have h₁D : (r, c₁) ∈ D := D.up_left_mem le_rfl hc.le h₂
    have h₂μ : (r, c₂) ∉ μ := fun h ↦ h₁ (μ.up_left_mem le_rfl hc.le h)
    have hm : μ.colLen c₂ ≤ μ.colLen c₁ := colLen_anti μ hc.le
    simp only [h₁D, h₁, h₂, h₂μ, not_false_eq_true, and_self, ↓reduceIte]
    split_ifs with h1 h2
    · omega
    · exfalso
      have hr₁ : μ.colLen 0 ≤ r := by
        rw [← h1.2]; exact not_lt.mp (mem_iff_lt_colLen.not.mp h₁)
      have hr₂ : r < D.colLen 1 := mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (by omega) h₂)
      have := hrow h1.1; omega
    · omega
    · omega
  col_strict' {r₁ r₂ c} hr h₁ h₂ := by
    have h₁D : (r₁, c) ∈ D := D.up_left_mem hr.le le_rfl h₂
    have h₂μ : (r₂, c) ∉ μ := fun h ↦ h₁ (μ.up_left_mem hr.le le_rfl h)
    have hm : μ.colLen c ≤ r₁ := not_lt.mp (mem_iff_lt_colLen.not.mp h₁)
    simp only [h₁D, h₁, h₂, h₂μ, not_false_eq_true, and_self, ↓reduceIte]; omega
  zeros_inner' h := ite_eq_right fun h' ↦ h'.2 h
  zeros' h := ite_eq_right fun h' ↦ h h'.1

private theorem sum_range_rowCount_colShift {μ D : YoungDiagram} (hle : μ ≤ D)
    (shift0 : Bool) (hrow : shift0 = true → D.colLen 1 ≤ μ.colLen 0) (y k : ℕ) :
    ∑ r ∈ range y, (colShiftSSYT hle shift0 hrow).rowCount r k =
      ∑ c ∈ range (D.rowLen 0),
        let s := if shift0 = true ∧ c = 0 then 1 else 0
        if s ≤ k ∧ μ.colLen c + (k - s) < D.colLen c ∧ μ.colLen c + (k - s) < y then 1 else 0 := by
  have hrc : ∀ r, (colShiftSSYT hle shift0 hrow).rowCount r k =
      ∑ c ∈ range (D.rowLen 0),
        if (r, c) ∈ D ∧ (r, c) ∉ μ ∧ colShiftSSYT hle shift0 hrow r c = k then 1 else 0 := by
    intro r
    rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def, card_filter]
    have hsub : Ico (μ.rowLen r) (D.rowLen r) ⊆ range (D.rowLen 0) := fun c hc ↦
      mem_range.mpr ((mem_Ico.mp hc).2.trans_le (D.rowLen_anti 0 r (Nat.zero_le r)))
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun c hc ↦ ?_
      rw [mem_Ico] at hc
      simp [mem_iff_lt_rowLen.mpr hc.2, mem_iff_lt_rowLen.not.mpr (not_lt.mpr hc.1)]
    · intro c _ hc; rw [mem_Ico, not_and_or, not_le, not_lt] at hc
      refine ite_eq_right fun ⟨hD, hμ, _⟩ ↦ hc.elim (fun h ↦ hμ (mem_iff_lt_rowLen.mpr h))
        fun h ↦ (not_lt.mpr h) (mem_iff_lt_rowLen.mp hD)
  simp_rw [hrc]; rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  set s := if shift0 = true ∧ c = 0 then 1 else 0
  set r₀ := μ.colLen c + (k - s)
  have hcond : ∀ r, ((r, c) ∈ D ∧ (r, c) ∉ μ ∧ colShiftSSYT hle shift0 hrow r c = k) ↔
      (r = r₀ ∧ s ≤ k ∧ r₀ < D.colLen c) := fun r ↦ by
    constructor
    · rintro ⟨hD, hμ, hval⟩
      have h1 : r < D.colLen c := mem_iff_lt_colLen.mp hD
      have h2 : μ.colLen c ≤ r := not_lt.mp (mem_iff_lt_colLen.not.mp hμ)
      change (if (r, c) ∈ D ∧ (r, c) ∉ μ then (r - μ.colLen c) + s else 0) = k at hval
      rw [ite_eq_left ⟨hD, hμ⟩] at hval; exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨rfl, hsk, hlt⟩
      have hD : (r₀, c) ∈ D := mem_iff_lt_colLen.mpr hlt
      have hμ : (r₀, c) ∉ μ := mem_iff_lt_colLen.not.mpr (by omega)
      refine ⟨hD, hμ, ?_⟩
      change (if (r₀, c) ∈ D ∧ (r₀, c) ∉ μ then (r₀ - μ.colLen c) + s else 0) = k
      rw [ite_eq_left ⟨hD, hμ⟩]; omega
  simp_rw [hcond]
  by_cases hP : s ≤ k ∧ r₀ < D.colLen c ∧ r₀ < y
  · rw [ite_eq_left hP, sum_eq_single r₀ (fun r _ hr ↦ ite_eq_right fun h ↦ hr h.1)
      (fun hm ↦ absurd (mem_range.mpr hP.2.2) hm), ite_eq_left ⟨rfl, hP.1, hP.2.1⟩]
  · rw [ite_eq_right hP]
    exact sum_eq_zero fun r hr ↦ ite_eq_right fun ⟨hr0, hsk, hlt⟩ ↦
      hP ⟨hsk, hlt, hr0 ▸ mem_range.mp hr⟩

private theorem content_colShift {μ D : YoungDiagram} (hle : μ ≤ D)
    (shift0 : Bool) (hrow : shift0 = true → D.colLen 1 ≤ μ.colLen 0) (k : ℕ) :
    (colShiftSSYT hle shift0 hrow).content k =
      ∑ c ∈ range (D.rowLen 0),
        let s := if shift0 = true ∧ c = 0 then 1 else 0
        if s ≤ k ∧ μ.colLen c + (k - s) < D.colLen c then 1 else 0 := by
  rw [← TauCeti.SkewSemistandardYoungTableau.sum_range_rowCount_eq_content _ k le_rfl,
    sum_range_rowCount_colShift]
  refine sum_congr rfl fun c _ ↦ ?_
  have hcle : D.colLen c ≤ D.colLen 0 := colLen_anti D (Nat.zero_le c)
  dsimp only; congr 1
  exact propext ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h2.trans_le hcle⟩⟩

private theorem nonempty_lrTableau_colShift_zero {μ D : YoungDiagram} {tp : ℕ}
    (hle : μ ≤ D) (hcol : ∀ c, D.colLen c - μ.colLen c ≤ tp)
    (hrow0 : #{c ∈ range (D.rowLen 0) | μ.colLen c < D.colLen c} ≤ tp) :
    ∃ ν : YoungDiagram, ν.rowLen 0 ≤ tp ∧ ν.colLen 0 ≤ tp ∧
      Nonempty (TauCeti.LRTableau μ D ν) := by
  let T := colShiftSSYT hle false (fun h ↦ by cases h)
  have hcont : ∀ k, T.content k = #{c ∈ range (D.rowLen 0) | μ.colLen c + k < D.colLen c} :=
    fun k ↦ by rw [content_colShift, card_filter]; exact sum_congr rfl fun c _ ↦ by simp
  have hanti : Antitone (fun i : Fin tp ↦ T.content i) := fun i j hij ↦ by
    dsimp only; rw [hcont, hcont]
    exact card_le_card fun c hc ↦ by rw [mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩
  let ν := ofRowLensFin (fun i : Fin tp ↦ T.content i) hanti
  have hν_row : ∀ k, T.content k = ν.rowLen k := fun k ↦ by
    dsimp only [ν]
    by_cases hk : k < tp
    · exact (rowLen_ofRowLensFin (fun i : Fin tp ↦ T.content i) hanti ⟨k, hk⟩).symm
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hk), hcont, card_eq_zero,
        filter_eq_empty_iff]
      intro c _; have := hcol c; omega
  have hlat : T.readingWord.IsLatticeWord :=
    (TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff T).mpr fun k x ↦ by
      rw [sum_range_rowCount_colShift, sum_range_rowCount_colShift]
      refine sum_le_sum fun c _ ↦ ?_
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, Nat.zero_le, Nat.sub_zero, true_and]
      split_ifs <;> omega
  refine ⟨ν, ?_, colLen_zero_ofRowLensFin_le _ _, ⟨⟨T, funext hν_row, hlat⟩⟩⟩
  rw [← hν_row 0, hcont]; simpa using hrow0

private theorem nonempty_lrTableau_colShift_one {μ D : YoungDiagram} {tp : ℕ}
    (hle : μ ≤ D) (hR : 0 < D.rowLen 0) (hrow : D.colLen 1 ≤ μ.colLen 0)
    (hcol0 : D.colLen 0 - μ.colLen 0 + 1 ≤ tp)
    (hcol1 : ∀ c, 1 ≤ c → D.colLen c - μ.colLen c ≤ tp)
    (hrow0 : #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c} ≤ tp)
    (hlat0 : 1 + #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c + 1 < D.colLen c} ≤
      #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c}) :
    ∃ ν : YoungDiagram, ν.rowLen 0 ≤ tp ∧ ν.colLen 0 ≤ tp ∧
      Nonempty (TauCeti.LRTableau μ D ν) := by
  let T := colShiftSSYT hle true (fun _ ↦ hrow)
  have hsplit : ∀ f : ℕ → ℕ,
      ∑ c ∈ range (D.rowLen 0), f c = f 0 + ∑ c ∈ Ico 1 (D.rowLen 0), f c := fun f ↦ by
    rw [← add_sum_erase _ _ (mem_range.mpr hR)]
    congr 1; refine sum_congr ?_ fun _ _ ↦ rfl
    ext c; simp only [mem_erase, mem_range, mem_Ico]; omega
  have hcont0 : T.content 0 = #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c} := by
    rw [content_colShift, hsplit, card_filter]
    have h0 : (let s := if true = true ∧ (0 : ℕ) = 0 then 1 else 0
        if s ≤ 0 ∧ μ.colLen 0 + (0 - s) < D.colLen 0 then 1 else 0) = 0 := by simp
    rw [h0, zero_add]
    refine sum_congr rfl fun c hc ↦ ?_
    have hc0 : c ≠ 0 := by rw [mem_Ico] at hc; omega
    simp [hc0]
  have hcontS : ∀ k, T.content (k + 1) =
      (if μ.colLen 0 + k < D.colLen 0 then 1 else 0) +
        #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c + (k + 1) < D.colLen c} := fun k ↦ by
    rw [content_colShift, hsplit, card_filter]
    congr 1
    · simp
    · refine sum_congr rfl fun c hc ↦ ?_
      have hc0 : c ≠ 0 := by rw [mem_Ico] at hc; omega
      simp [hc0]
  have hanti_nat : Antitone T.content := antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero => rw [hcont0, hcontS 0]; simp only [zero_add]; split_ifs <;> omega
    | succ k =>
      rw [hcontS (k + 1), hcontS k]
      have h1 : (if μ.colLen 0 + (k + 1) < D.colLen 0 then 1 else 0) ≤
          if μ.colLen 0 + k < D.colLen 0 then 1 else 0 := by split_ifs <;> omega
      have h2 : #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c + (k + 1 + 1) < D.colLen c} ≤
          #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c + (k + 1) < D.colLen c} :=
        card_le_card fun c hc ↦ by rw [mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩
      omega
  have hanti : Antitone (fun i : Fin tp ↦ T.content i) := fun _ _ h ↦ hanti_nat h
  let ν := ofRowLensFin (fun i : Fin tp ↦ T.content i) hanti
  have hν_row : ∀ k, T.content k = ν.rowLen k := fun k ↦ by
    dsimp only [ν]
    by_cases hk : k < tp
    · exact (rowLen_ofRowLensFin (fun i : Fin tp ↦ T.content i) hanti ⟨k, hk⟩).symm
    · rw [rowLen_ofRowLensFin_eq_zero_of_le (fun i : Fin tp ↦ T.content i) hanti (not_lt.mp hk)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hcontS k', ite_eq_right (by omega), zero_add, card_eq_zero, filter_eq_empty_iff]
      intro c hc; have := hcol1 c (mem_Ico.mp hc).1; omega
  have hlat : T.readingWord.IsLatticeWord :=
    (TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff T).mpr fun k x ↦ by
      rw [sum_range_rowCount_colShift, sum_range_rowCount_colShift]
      cases k with
      | succ k => refine sum_le_sum fun c _ ↦ ?_; dsimp only; split_ifs <;> omega
      | zero =>
        rw [hsplit, hsplit]
        have htail : ∀ (a b : ℕ),
            (∑ c ∈ Ico 1 (D.rowLen 0),
              let s := if true = true ∧ c = 0 then 1 else 0
              if s ≤ a ∧ μ.colLen c + (a - s) < D.colLen c ∧ μ.colLen c + (a - s) < b
              then 1 else 0) =
            #{c ∈ Ico 1 (D.rowLen 0) |
                μ.colLen c + a < D.colLen c ∧ μ.colLen c + a < b} := fun a b ↦ by
          rw [card_filter]
          refine sum_congr rfl fun c hc ↦ ?_
          have hc0 : c ≠ 0 := by rw [mem_Ico] at hc; omega
          simp [hc0]
        have h0R : (let s := if true = true ∧ (0 : ℕ) = 0 then 1 else 0
            if s ≤ 0 ∧ μ.colLen 0 + (0 - s) < D.colLen 0 ∧ μ.colLen 0 + (0 - s) < x
            then 1 else 0) = 0 := by simp
        have h0L : (let s := if true = true ∧ (0 : ℕ) = 0 then 1 else 0
            if s ≤ 1 ∧ μ.colLen 0 + (1 - s) < D.colLen 0 ∧ μ.colLen 0 + (1 - s) < x + 1
            then 1 else 0) = if μ.colLen 0 < D.colLen 0 ∧ μ.colLen 0 < x + 1 then 1 else 0 := by
          simp
        rw [htail 1 (x + 1), htail 0 x, h0R, h0L, zero_add]
        by_cases hx : x < μ.colLen 0
        · rw [ite_eq_right (by omega), zero_add]
          exact card_le_card fun c hc ↦ by
            rw [mem_filter] at hc ⊢; exact ⟨hc.1, by omega, by omega⟩
        · have h1 : #{c ∈ Ico 1 (D.rowLen 0) |
                μ.colLen c + 1 < D.colLen c ∧ μ.colLen c + 1 < x + 1} ≤
              #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c + 1 < D.colLen c} :=
            card_le_card fun c hc ↦ by rw [mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
          have h2 : #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c} =
              #{c ∈ Ico 1 (D.rowLen 0) |
                μ.colLen c + 0 < D.colLen c ∧ μ.colLen c + 0 < x} := by
            congr 1; ext c; simp only [mem_filter, add_zero]
            refine and_congr_right fun hc ↦ ⟨fun hlt ↦ ⟨hlt, ?_⟩, fun h ↦ h.1⟩
            have := colLen_anti D (mem_Ico.mp hc).1; omega
          rw [← h2]; split_ifs <;> omega
  refine ⟨ν, ?_, colLen_zero_ofRowLensFin_le _ _, ⟨⟨T, funext hν_row, hlat⟩⟩⟩
  rw [← hν_row 0, hcont0]; exact hrow0

private theorem build_m_greedy {t n : ℕ} (lo hi : Fin t → ℕ)
    (hlo : Antitone lo) (hhi : Antitone hi) (hle : ∀ i, lo i ≤ hi i)
    (hmin : ∑ i, lo i ≤ n) (hmax : n ≤ ∑ i, hi i) :
    ∃ m : Fin t → ℕ, Antitone m ∧ (∀ i, lo i ≤ m i ∧ m i ≤ hi i) ∧ ∑ i, m i = n := by
  let rem := n - ∑ i, lo i
  let cap : Fin t → ℕ := fun i ↦ hi i - lo i
  let filt : ℕ → Finset (Fin t) := fun k ↦ univ.filter fun j : Fin t ↦ j.1 < k
  let S : ℕ → ℕ := fun k ↦ ∑ j ∈ filt k, cap j
  let add : Fin t → ℕ := fun i ↦ min (cap i) (rem - S i.1)
  let m : Fin t → ℕ := fun i ↦ lo i + add i
  have hfilt : ∀ k (hk : k < t), filt (k + 1) = insert ⟨k, hk⟩ (filt k) := fun k hk ↦ by
    ext j; simp only [filt, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  have hS_step : ∀ k (hk : k < t), S (k + 1) = S k + cap ⟨k, hk⟩ := fun k hk ↦ by
    have hnot : (⟨k, hk⟩ : Fin t) ∉ filt k := by simp [filt]
    simp only [S, hfilt k hk, sum_insert hnot]; omega
  have hS_mono : ∀ a b, a ≤ b → S a ≤ S b := fun a b hab ↦
    sum_le_sum_of_subset fun j hj ↦ by
      simp only [filt, mem_filter, mem_univ, true_and] at hj ⊢; omega
  have hadd_sum : ∀ k ≤ t, ∑ j ∈ filt k, add j = min rem (S k) := fun k hk ↦ by
    induction k with
    | zero => simp [filt, S]
    | succ k ih =>
      have hnot : (⟨k, hk⟩ : Fin t) ∉ filt k := by simp [filt]
      rw [hfilt k hk, sum_insert hnot, ih (Nat.le_of_succ_le hk), hS_step k hk]
      change min (cap ⟨k, hk⟩) (rem - S k) + min rem (S k) = min rem (S k + cap ⟨k, hk⟩); omega
  have hall : filt t = univ := by ext j; simp [filt]
  have hSt : S t = ∑ i, hi i - ∑ i, lo i := by
    have : ∑ i, cap i + ∑ i, lo i = ∑ i, hi i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    simp only [S, hall]; omega
  refine ⟨m, ?_, fun i ↦ ⟨Nat.le_add_right _ _, by have := hle i; dsimp [m, add, cap]; omega⟩, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := hlo hij; have h2 := hhi hij; have h3 := hle i; have h4 := hle j
      by_cases hfull : cap i ≤ rem - S i.1
      · dsimp [m, add, cap] at hfull ⊢; omega
      · have hSj : S i.1 + cap i ≤ S j.1 :=
          (hS_step i.1 i.2).symm.le.trans (hS_mono (i.1 + 1) j.1 hlt)
        dsimp [m, add]; omega
  · have hsum_add : ∑ i, add i = rem := by have h := hadd_sum t le_rfl; rw [hall, hSt] at h; omega
    simp only [m, sum_add_distrib, hsum_add]; omega

private def zeroShiftLo (t tp : ℕ) (D : YoungDiagram) (c : Fin t) : ℕ :=
  let s := t - (D.rowLen 0 - tp)
  if c.1 < s then max (D.colLen c - tp) (D.colLen s) else D.colLen c

private def zeroShiftOK (t tp : ℕ) (D : YoungDiagram) : Prop :=
  D.colLen (t - (D.rowLen 0 - tp)) ≤ t ∧ ∑ c : Fin t, zeroShiftLo t tp D c ≤ 2 * t - 1

private theorem colLen_ge_t_le_tp {t tp : ℕ} (ht : 2 ≤ t) (htp : t ≤ tp) {D : YoungDiagram}
    (hcard : D.card = 2 * t + 2 * tp - 2) {c : ℕ} (hc : t ≤ c) : D.colLen c ≤ tp := by
  by_contra hgt; push Not at hgt
  have hmem : (tp, t) ∈ D := D.up_left_mem le_rfl hc (mem_iff_lt_colLen.mpr hgt)
  have hge : (tp + 1) * (t + 1) ≤ D.card := by
    rw [card_eq_sum_range_rowLen D le_rfl]
    calc (tp + 1) * (t + 1) = ∑ _r ∈ range (tp + 1), (t + 1) := by simp
      _ ≤ ∑ r ∈ range (tp + 1), D.rowLen r := sum_le_sum fun r hr ↦
          mem_iff_lt_rowLen.mp (D.up_left_mem (by rw [mem_range] at hr; omega) le_rfl hmem)
      _ ≤ ∑ r ∈ range (D.colLen 0), D.rowLen r := sum_le_sum_of_subset
          (range_subset.mpr fun x hx ↦ mem_range.mpr (hx.trans_le (lt_colLen_zero_of_mem hmem)))
  have : (tp + 1) * (t + 1) ≤ 2 * t + 2 * tp := by omega
  nlinarith

private theorem exists_lrTableau_of_zeroShiftOK {t tp : ℕ} (ht : 2 ≤ t) (htp : t ≤ tp)
    {D : YoungDiagram} (hcard : D.card = 2 * t + 2 * tp - 2)
    (hr_lo : tp + 1 ≤ D.rowLen 0) (hr_hi : D.rowLen 0 ≤ t + tp)
    (hc_lo : tp + 1 ≤ D.colLen 0) (hc_hi : D.colLen 0 ≤ t + tp)
    (hok : zeroShiftOK t tp D) :
    ∃ μ ν : YoungDiagram, μ.card = 2 * t - 1 ∧ μ.rowLen 0 ≤ t ∧ μ.colLen 0 ≤ t ∧
      ν.rowLen 0 ≤ tp ∧ ν.colLen 0 ≤ tp ∧ Nonempty (TauCeti.LRTableau μ D ν) := by
  set s := t - (D.rowLen 0 - tp)
  let lo : Fin t → ℕ := zeroShiftLo t tp D
  let hi : Fin t → ℕ := fun c ↦ min (D.colLen c) t
  have hlo_anti : Antitone lo := fun i j hij ↦ by
    have hD := colLen_anti D hij; dsimp only [lo, zeroShiftLo]
    split_ifs with hj1 hi1
    · exact max_le_max (Nat.sub_le_sub_right hD tp) le_rfl
    · omega
    · exact (colLen_anti D (not_lt.mp hj1)).trans (le_max_right _ _)
    · exact hD
  have hle : ∀ c : Fin t, lo c ≤ hi c := fun c ↦ by
    have hc0 := colLen_anti D (Nat.zero_le c.1); have hst := hok.1
    dsimp only [lo, zeroShiftLo, hi]
    split_ifs with hcs
    · have := colLen_anti D hcs.le; omega
    · have := colLen_anti D (not_lt.mp hcs); omega
  have hmax : 2 * t - 1 ≤ ∑ c : Fin t, hi c := by
    rw [← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin t))]
    have h0 : hi ⟨0, by omega⟩ = t := by dsimp [hi]; omega
    have hrest : t - 1 ≤ ∑ c ∈ univ.erase (⟨0, by omega⟩ : Fin t), hi c := by
      calc t - 1 = ∑ _c ∈ univ.erase (⟨0, by omega⟩ : Fin t), 1 := by simp
        _ ≤ ∑ c ∈ univ.erase (⟨0, by omega⟩ : Fin t), hi c := sum_le_sum fun c _ ↦ by
            have : 1 ≤ D.colLen c := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
            dsimp [hi]; omega
    omega
  obtain ⟨m, hm_anti, hm_bd, hm_sum⟩ :=
    build_m_greedy lo hi hlo_anti (fun _ _ h ↦ min_le_min (colLen_anti D h) le_rfl) hle hok.2 hmax
  let μ := (ofRowLensFin m hm_anti).transpose
  have hμ_col : ∀ c, μ.colLen c = if hc : c < t then m ⟨c, hc⟩ else 0 := fun c ↦ by
    rw [colLen_transpose]
    split_ifs with hc
    · exact rowLen_ofRowLensFin m hm_anti ⟨c, hc⟩
    · exact rowLen_ofRowLensFin_eq_zero_of_le m hm_anti (not_lt.mp hc)
  have hμ_le : μ ≤ D := fun ⟨r, c⟩ hmem ↦ by
    rw [mem_iff_lt_colLen] at hmem ⊢; rw [hμ_col] at hmem
    split_ifs at hmem with hc
    · exact hmem.trans_le ((hm_bd ⟨c, hc⟩).2.trans (min_le_left _ _))
    · omega
  have hcol_bd : ∀ c, D.colLen c - μ.colLen c ≤ tp := fun c ↦ by
    rw [hμ_col]
    split_ifs with hc
    · have h1 := (hm_bd ⟨c, hc⟩).1; dsimp only [lo, zeroShiftLo] at h1; split_ifs at h1 <;> omega
    · rw [Nat.sub_zero]; exact colLen_ge_t_le_tp ht htp hcard (not_lt.mp hc)
  have hrow0 : #{c ∈ range (D.rowLen 0) | μ.colLen c < D.colLen c} ≤ tp := by
    have hsub : {c ∈ range (D.rowLen 0) | μ.colLen c < D.colLen c} ⊆
        range s ∪ Ico t (D.rowLen 0) := fun c hc ↦ by
      rw [mem_filter, mem_range] at hc; rw [mem_union, mem_range, mem_Ico]
      by_cases hct : c < t
      · left; by_contra hcs
        have h1 := (hm_bd ⟨c, hct⟩).1
        dsimp only [lo, zeroShiftLo] at h1; rw [ite_eq_right hcs] at h1
        rw [hμ_col, dite_eq_left hct] at hc; omega
      · exact Or.inr ⟨not_lt.mp hct, hc.1⟩
    have hle_card := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range, Nat.card_Ico] at hle_card; omega
  obtain ⟨ν, hνr, hνc, hlr⟩ := nonempty_lrTableau_colShift_zero hμ_le hcol_bd hrow0
  exact ⟨μ, ν, by rw [card_transpose, card_ofRowLensFin, hm_sum],
    by rw [rowLen_transpose]; exact colLen_zero_ofRowLensFin_le m hm_anti,
    by rw [hμ_col, dite_eq_left (by omega)]; exact (hm_bd ⟨0, by omega⟩).2.trans (min_le_right _ _),
    hνr, hνc, hlr⟩

private theorem sum_Ico_colLen_ge_of_ge_two {D : YoungDiagram} {d s R : ℕ}
    (hds : d ≤ s) (hsR : s < R) (hR : R = D.rowLen 0) (hs2 : 2 ≤ D.colLen s) :
    s + R - 2 * d + 1 ≤ ∑ c ∈ Ico d R, D.colLen c := by
  have hsplit := (sum_Ico_consecutive D.colLen (by omega : d ≤ s + 1) (by omega : s + 1 ≤ R)).symm
  have h1 : 2 * (s + 1 - d) ≤ ∑ c ∈ Ico d (s + 1), D.colLen c := by
    calc 2 * (s + 1 - d) = ∑ _c ∈ Ico d (s + 1), 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ Ico d (s + 1), D.colLen c := sum_le_sum fun c hc ↦
          hs2.trans (colLen_anti D (by rw [mem_Ico] at hc; omega))
  have h2 : R - (s + 1) ≤ ∑ c ∈ Ico (s + 1) R, D.colLen c := by
    calc R - (s + 1) = ∑ _c ∈ Ico (s + 1) R, 1 := by simp
      _ ≤ ∑ c ∈ Ico (s + 1) R, D.colLen c := sum_le_sum fun c hc ↦
          mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [mem_Ico] at hc; omega))
  omega

private theorem bounds_of_not_zeroShiftOK {t tp : ℕ} (ht : 2 ≤ t) (htp : t ≤ tp)
    {D : YoungDiagram} (hcard : D.card = 2 * t + 2 * tp - 2)
    (hr_lo : tp + 1 ≤ D.rowLen 0) (hr_hi : D.rowLen 0 ≤ t + tp)
    (hc_lo : tp + 1 ≤ D.colLen 0) (hc_hi : D.colLen 0 ≤ t + tp)
    (hfail : ¬ zeroShiftOK t tp D) :
    D.colLen 0 < t + tp ∧ D.colLen 1 ≤ t ∧ 2 ≤ D.colLen (t - (D.rowLen 0 - tp)) := by
  set s := t - (D.rowLen 0 - tp)
  have hlo_eq : ∀ c : Fin t, zeroShiftLo t tp D c =
      if c.1 < s then max (D.colLen c - tp) (D.colLen s) else D.colLen c := fun _ ↦ rfl
  have hsum_all : ∑ c ∈ range (D.rowLen 0), D.colLen c = 2 * t + 2 * tp - 2 := by
    rw [← card_eq_sum_range_colLen D le_rfl, hcard]
  have hpos_col : ∀ c < D.rowLen 0, 1 ≤ D.colLen c := fun c hc ↦
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc)
  have hsplit1 : ∑ c ∈ range (D.rowLen 0), D.colLen c =
      D.colLen 0 + ∑ c ∈ Ico 1 (D.rowLen 0), D.colLen c := by
    have h0R : range (D.rowLen 0) = Ico 0 (D.rowLen 0) := by ext x; simp
    rw [h0R, ← sum_Ico_consecutive D.colLen (Nat.zero_le 1) (by omega : 1 ≤ D.rowLen 0)]; simp
  have hsplit2 : ∑ c ∈ Ico 1 (D.rowLen 0), D.colLen c =
      D.colLen 1 + ∑ c ∈ Ico 2 (D.rowLen 0), D.colLen c := by
    rw [← sum_Ico_consecutive D.colLen (by omega : 1 ≤ 2) (by omega : 2 ≤ D.rowLen 0)]; simp
  have htail_ge : ∀ d ≤ D.rowLen 0, D.rowLen 0 - d ≤ ∑ c ∈ Ico d (D.rowLen 0), D.colLen c := by
    intro d hd
    calc D.rowLen 0 - d = ∑ _c ∈ Ico d (D.rowLen 0), 1 := by simp
      _ ≤ ∑ c ∈ Ico d (D.rowLen 0), D.colLen c :=
          sum_le_sum fun c hc ↦ hpos_col c (mem_Ico.mp hc).2
  have hok_of_one : D.colLen s = 1 → 1 ≤ s → D.colLen 1 ≤ tp → False := fun hs1 hs_pos h1tp ↦ by
    apply hfail; refine ⟨by change D.colLen s ≤ t; omega, ?_⟩
    have hlo0 : zeroShiftLo t tp D ⟨0, by omega⟩ = D.colLen 0 - tp := by
      rw [hlo_eq, ite_eq_left (by omega : 0 < s), hs1]; dsimp only; omega
    have hlo_pos : ∀ c : Fin t, c.1 ≠ 0 → zeroShiftLo t tp D c = 1 := fun c hc0 ↦ by
      have h1c := (colLen_anti D (by omega : 1 ≤ c.1)).trans h1tp
      have hpc := hpos_col c.1 (by omega)
      rw [hlo_eq]
      split_ifs with hcs
      · omega
      · have := colLen_anti D (not_lt.mp hcs); omega
    have hsum1 : ∑ c ∈ univ.erase (⟨0, by omega⟩ : Fin t), zeroShiftLo t tp D c =
        ∑ _c ∈ univ.erase (⟨0, by omega⟩ : Fin t), 1 :=
      sum_congr rfl fun c hc ↦ hlo_pos c fun h ↦ (mem_erase.mp hc).1 (Fin.ext h)
    rw [← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin t)), hlo0, hsum1]; simp; omega
  have h2_le_tp : D.colLen 2 ≤ tp := by
    by_contra hgt; push Not at hgt
    have hsplit3 : ∑ c ∈ Ico 2 (D.rowLen 0), D.colLen c =
        D.colLen 2 + ∑ c ∈ Ico 3 (D.rowLen 0), D.colLen c := by
      rw [← sum_Ico_consecutive D.colLen (by omega : 2 ≤ 3) (by omega : 3 ≤ D.rowLen 0)]; simp
    have h1 := hgt.trans_le (colLen_anti D (by omega : 1 ≤ 2))
    have h3 := htail_ge 3 (by omega); omega
  have hc0_lt : D.colLen 0 < t + tp := by
    by_contra hge
    have hR_le : D.rowLen 0 - 1 ≤ t + tp - 2 := (htail_ge 1 (by omega)).trans (by omega)
    have h1_lt : D.colLen 1 ≤ t - 1 := by have := htail_ge 2 (by omega); omega
    have hs_eq : D.colLen s = 1 := by
      have := hpos_col s (by omega); by_contra hne
      have := sum_Ico_colLen_ge_of_ge_two (by omega : 1 ≤ s) (by omega : s < D.rowLen 0) rfl
        (by omega)
      omega
    exact hok_of_one hs_eq (by omega) (by omega)
  have hc1_le : D.colLen 1 ≤ t := by
    by_contra hgt; push Not at hgt
    have hR_le : D.rowLen 0 - 2 ≤ t + tp - 4 := (htail_ge 2 (by omega)).trans (by omega)
    have hs_eq : D.colLen s = 1 := by
      have := hpos_col s (by omega); by_contra hne
      have := sum_Ico_colLen_ge_of_ge_two (by omega : 2 ≤ s) (by omega : s < D.rowLen 0) rfl
        (by omega)
      omega
    have h01_sum : D.colLen 0 + D.colLen 1 ≤ 2 * t + tp - 1 := by
      have := htail_ge 2 (by omega); omega
    apply hfail; refine ⟨by change D.colLen s ≤ t; omega, ?_⟩
    have hlo0 : zeroShiftLo t tp D ⟨0, by omega⟩ = D.colLen 0 - tp := by
      rw [hlo_eq, ite_eq_left (by omega : 0 < s), hs_eq]; dsimp only; omega
    have hlo1 : zeroShiftLo t tp D ⟨1, by omega⟩ = max (D.colLen 1 - tp) 1 := by
      rw [hlo_eq, ite_eq_left (by omega : 1 < s), hs_eq]
    have hlo2 : ∀ c : Fin t, 2 ≤ c.1 → zeroShiftLo t tp D c = 1 := fun c hc2 ↦ by
      have h2c := (colLen_anti D hc2).trans h2_le_tp; have hpc := hpos_col c.1 (by omega)
      rw [hlo_eq]
      split_ifs with hcs
      · omega
      · have := colLen_anti D (not_lt.mp hcs); omega
    let S2 : Finset (Fin t) := (univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩
    have hmem1 : (⟨1, by omega⟩ : Fin t) ∈ univ.erase (⟨0, by omega⟩ : Fin t) := by
      simp [Fin.ext_iff]
    rw [← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin t)),
      ← add_sum_erase _ _ hmem1, hlo0, hlo1]
    have hsum_rest : ∑ c ∈ S2, zeroShiftLo t tp D c = t - 2 := by
      have h1 : ∑ c ∈ S2, zeroShiftLo t tp D c = ∑ _c ∈ S2, 1 := sum_congr rfl fun c hc ↦ hlo2 c
        (by
          have h1 : c ≠ ⟨1, by omega⟩ := (mem_erase.mp hc).1
          have h0 : c ≠ ⟨0, by omega⟩ := (mem_erase.mp (mem_erase.mp hc).2).1
          simp only [ne_eq, Fin.ext_iff] at h0 h1; omega)
      rw [h1]; simp [S2, card_erase_of_mem hmem1]; omega
    change (D.colLen 0 - tp) + (max (D.colLen 1 - tp) 1 + ∑ c ∈ S2, zeroShiftLo t tp D c) ≤ _
    rw [hsum_rest]; omega
  refine ⟨hc0_lt, hc1_le, ?_⟩
  by_contra hlt
  have hs_eq : D.colLen s = 1 := by have := hpos_col s (by omega); omega
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs_eq; omega
  exact hok_of_one hs_eq hs1 (by omega)

private theorem exists_lrTableau_of_not_zeroShiftOK_both {t tp : ℕ} (ht : 2 ≤ t) (htp : t ≤ tp)
    {D : YoungDiagram} (hcard : D.card = 2 * t + 2 * tp - 2)
    (hr_lo : tp + 1 ≤ D.rowLen 0) (hr_hi : D.rowLen 0 ≤ t + tp)
    (hc_lo : tp + 1 ≤ D.colLen 0) (hc_hi : D.colLen 0 ≤ t + tp)
    (hfailD : ¬ zeroShiftOK t tp D) (hfailDt : ¬ zeroShiftOK t tp D.transpose) :
    ∃ μ ν : YoungDiagram, μ.card = 2 * t - 1 ∧ μ.rowLen 0 ≤ t ∧ μ.colLen 0 ≤ t ∧
      ν.rowLen 0 ≤ tp ∧ ν.colLen 0 ≤ tp ∧ Nonempty (TauCeti.LRTableau μ D ν) := by
  have ⟨hc0_lt, hc1_le, _⟩ :=
    bounds_of_not_zeroShiftOK ht htp hcard hr_lo hr_hi hc_lo hc_hi hfailD
  have ⟨hr0_lt, hr1_le, hrs'_ge2⟩ := bounds_of_not_zeroShiftOK ht htp
    (by rwa [card_transpose]) (by rwa [rowLen_transpose])
    (by rwa [rowLen_transpose]) (by rwa [colLen_transpose])
    (by rwa [colLen_transpose]) hfailDt
  simp only [colLen_transpose, rowLen_transpose] at hr0_lt hr1_le hrs'_ge2
  set C := D.colLen 0
  set s' := t - (C - tp)
  have hrow01_sum : D.rowLen 0 + D.rowLen 1 ≤ t + tp + 1 := by
    have hsum_rows : ∑ r ∈ range C, D.rowLen r = 2 * t + 2 * tp - 2 := by
      rw [← card_eq_sum_range_rowLen D le_rfl, hcard]
    have hsplit0 : ∑ r ∈ range C, D.rowLen r =
        D.rowLen 0 + D.rowLen 1 + ∑ r ∈ Ico 2 C, D.rowLen r := by
      have h0C : range C = Ico 0 C := by ext x; simp
      rw [h0C, ← sum_Ico_consecutive D.rowLen (by omega : 0 ≤ 2) (by omega : 2 ≤ C)]
      simp [sum_range_succ]
    have hIco2 :=
      (sum_Ico_consecutive D.rowLen (by omega : 2 ≤ s' + 1) (by omega : s' + 1 ≤ C)).symm
    have hge2 : 2 * (s' - 1) ≤ ∑ r ∈ Ico 2 (s' + 1), D.rowLen r := by
      calc 2 * (s' - 1) = ∑ _r ∈ Ico 2 (s' + 1), 2 := by simp [mul_comm]
        _ ≤ ∑ r ∈ Ico 2 (s' + 1), D.rowLen r := sum_le_sum fun r hr ↦
            hrs'_ge2.trans (D.rowLen_anti r s' (by rw [mem_Ico] at hr; omega))
    have hge1 : C - (s' + 1) ≤ ∑ r ∈ Ico (s' + 1) C, D.rowLen r := by
      calc C - (s' + 1) = ∑ _r ∈ Ico (s' + 1) C, 1 := by simp
        _ ≤ ∑ r ∈ Ico (s' + 1) C, D.rowLen r := sum_le_sum fun r hr ↦
            mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (mem_Ico.mp hr).2)
    omega
  let m : Fin t → ℕ := fun c ↦ if c.1 = 0 then t else 1
  have hm_anti : Antitone m := fun i j hij ↦ by dsimp only [m]; split_ifs <;> omega
  let μ := (ofRowLensFin m hm_anti).transpose
  have hμ_col : ∀ c, μ.colLen c = if c = 0 then t else if c < t then 1 else 0 := fun c ↦ by
    rw [colLen_transpose]
    by_cases hc : c < t
    · rw [rowLen_ofRowLensFin m hm_anti ⟨c, hc⟩]; dsimp only [m]; split_ifs <;> omega
    · rw [rowLen_ofRowLensFin_eq_zero_of_le m hm_anti (not_lt.mp hc)]; split_ifs <;> omega
  have hμ_le : μ ≤ D := fun ⟨r, c⟩ hmem ↦ by
    rw [mem_iff_lt_colLen] at hmem ⊢; rw [hμ_col] at hmem
    split_ifs at hmem with h0 hct
    · subst h0; omega
    · exact hmem.trans_le (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega)))
    · omega
  have hμ_card : μ.card = 2 * t - 1 := by
    rw [card_transpose, card_ofRowLensFin, ← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin t))]
    have hsum1 : ∑ c ∈ univ.erase (⟨0, by omega⟩ : Fin t), m c =
        ∑ _c ∈ univ.erase (⟨0, by omega⟩ : Fin t), 1 := sum_congr rfl fun c hc ↦ by
      have : c.1 ≠ 0 := fun h ↦ (mem_erase.mp hc).1 (Fin.ext h); simp [m, this]
    rw [hsum1]; simp [m]; omega
  have hrow0 : #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c} ≤ tp := by
    have hsub : {c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c} ⊆
        Ico 1 (D.rowLen 1) ∪ Ico t (D.rowLen 0) := fun c hc ↦ by
      rw [mem_filter, mem_Ico] at hc; rw [mem_union, mem_Ico, mem_Ico]
      by_cases hct : c < t
      · left; rw [hμ_col, ite_eq_right (by omega), ite_eq_left hct] at hc
        exact ⟨hc.1.1, mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc.2)⟩
      · exact Or.inr ⟨not_lt.mp hct, hc.1.2⟩
    have hcard_u := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico, Nat.card_Ico] at hcard_u
    have hr1_pos : 1 ≤ D.rowLen 1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < C))
    omega
  have hlat0 : 1 + #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c + 1 < D.colLen c} ≤
      #{c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c} := by
    have hss : {c ∈ Ico 1 (D.rowLen 0) | μ.colLen c + 1 < D.colLen c} ⊂
        {c ∈ Ico 1 (D.rowLen 0) | μ.colLen c < D.colLen c} := by
      rw [ssubset_iff_of_subset fun c hc ↦ by rw [mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩]
      refine ⟨D.rowLen 0 - 1, ?_, ?_⟩
      · rw [mem_filter, mem_Ico, hμ_col, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨⟨by omega, by omega⟩, mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))⟩
      · rw [mem_filter, not_and]; intro _
        rw [hμ_col, ite_eq_right (by omega), ite_eq_right (by omega), zero_add]
        intro h2; have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h2); omega
    have := card_lt_card hss; omega
  obtain ⟨ν, hνr, hνc, hlr⟩ := nonempty_lrTableau_colShift_one hμ_le (by omega)
    (by rw [hμ_col, ite_eq_left rfl]; exact hc1_le) (by rw [hμ_col, ite_eq_left rfl]; omega)
    (fun c hc ↦ by have := (colLen_anti D hc).trans hc1_le; omega) hrow0 hlat0
  exact ⟨μ, ν, hμ_card,
    by rw [rowLen_transpose]; exact colLen_zero_ofRowLensFin_le m hm_anti,
    by rw [hμ_col, ite_eq_left rfl], hνr, hνc, hlr⟩

private theorem mem_lrStar_of_diagram_split {a b : ℕ} {lam : ((2 * a + 1) + (2 * b + 1)).Partition}
    (μ ν : YoungDiagram) (hμ_card : μ.card = 2 * a + 1)
    (hμr : μ.rowLen 0 ≤ a + 1) (hμc : μ.colLen 0 ≤ a + 1)
    (hνr : ν.rowLen 0 ≤ b + 1) (hνc : ν.colLen 0 ≤ b + 1)
    (hlr : Nonempty (TauCeti.LRTableau μ (ofPartition lam) ν)) :
    lam ∈ lrStar (partitionBox (2 * a + 1) (a + 1)) (partitionBox (2 * b + 1) (b + 1)) := by
  obtain ⟨T⟩ := hlr
  have hν_card : ν.card = 2 * b + 1 := by
    have hc := T.card_eq; rw [card_ofPartition, hμ_card] at hc; omega
  refine ⟨μ.toPartition hμ_card,
    by rw [mem_partitionBox_iff, ofPartition_toPartition]; exact ⟨hμr, hμc⟩,
    ν.toPartition hν_card,
    by rw [mem_partitionBox_iff, ofPartition_toPartition]; exact ⟨hνr, hνc⟩, ?_⟩
  rw [TauCeti.littlewoodRichardsonCoeff_def, ofPartition_toPartition, ofPartition_toPartition]
  exact Nat.card_pos_iff.mpr ⟨⟨T⟩, inferInstance⟩

private theorem conj_mem_lrStar_box {n n' t t' : ℕ} {lam : (n + n').Partition}
    (h : lam.conjugate ∈ lrStar (partitionBox n t) (partitionBox n' t')) :
    lam ∈ lrStar (partitionBox n t) (partitionBox n' t') := by
  obtain ⟨μ, hμ, ν, hν, hpos⟩ := h
  refine ⟨μ.conjugate, conj_mem_partitionBox_iff.mpr hμ,
    ν.conjugate, conj_mem_partitionBox_iff.mpr hν, ?_⟩
  rw [← littlewoodRichardsonCoeff_conj, Nat.Partition.conjugate_conjugate,
    Nat.Partition.conjugate_conjugate]
  exact hpos

private theorem partitionBox_odd_odd_remaining {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {lam : ((2 * a + 1) + (2 * b + 1)).Partition}
    (hr_lo : b + 2 ≤ (ofPartition lam).rowLen 0) (hr_hi : (ofPartition lam).rowLen 0 ≤ a + b + 2)
    (hc_lo : b + 2 ≤ (ofPartition lam).colLen 0) (hc_hi : (ofPartition lam).colLen 0 ≤ a + b + 2) :
    lam ∈ lrStar (partitionBox (2 * a + 1) (a + 1)) (partitionBox (2 * b + 1) (b + 1)) := by
  set t := a + 1; set tp := b + 1; set D := ofPartition lam
  have hcard : D.card = 2 * t + 2 * tp - 2 := by rw [YoungDiagram.card_ofPartition]; omega
  by_cases hokD : zeroShiftOK t tp D
  · obtain ⟨μ, ν, hμc, hμr, hμcol, hνr, hνcol, hlr⟩ :=
      exists_lrTableau_of_zeroShiftOK (by omega) (by omega) hcard
        (by omega) (by omega) (by omega) (by omega) hokD
    exact mem_lrStar_of_diagram_split μ ν (by omega) hμr hμcol hνr hνcol hlr
  · by_cases hokDt : zeroShiftOK t tp D.transpose
    · obtain ⟨μ, ν, hμc, hμr, hμcol, hνr, hνcol, hlr⟩ :=
        exists_lrTableau_of_zeroShiftOK (by omega) (by omega)
          (by rw [card_transpose]; exact hcard)
          (by rw [rowLen_transpose]; omega) (by rw [rowLen_transpose]; omega)
          (by rw [colLen_transpose]; omega) (by rw [colLen_transpose]; omega) hokDt
      exact conj_mem_lrStar_box (mem_lrStar_of_diagram_split μ ν (by omega) hμr hμcol hνr hνcol
        (by rwa [ofPartition_conjugate]))
    · obtain ⟨μ, ν, hμc, hμr, hμcol, hνr, hνcol, hlr⟩ :=
        exists_lrTableau_of_not_zeroShiftOK_both (by omega) (by omega) hcard
          (by omega) (by omega) (by omega) (by omega) hokD hokDt
      exact mem_lrStar_of_diagram_split μ ν (by omega) hμr hμcol hνr hνcol hlr

private theorem equivCast_trans_partition {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (p : a.Partition) :
    Equiv.cast (congrArg Nat.Partition (h1.trans h2)) p =
      Equiv.cast (congrArg Nat.Partition h2) (Equiv.cast (congrArg Nat.Partition h1) p) := by
  subst h1; subst h2; rfl

private theorem mem_lrStar_right_comm {a b c : ℕ}
    {A : Set a.Partition} {B : Set b.Partition} {C : Set c.Partition}
    {lam : (a + b + c).Partition} (h : lam ∈ lrStar (lrStar A B) C) :
    Equiv.cast (congrArg Nat.Partition (Nat.add_right_comm a b c)) lam ∈
      lrStar (lrStar A C) B := by
  obtain ⟨μ, hμ, η, hη, hpos⟩ := mem_lrStar_assoc.mp h
  have hcast_lr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (ν : m₁.Partition) (κ : (a + m₁).Partition),
      TauCeti.littlewoodRichardsonCoeff μ (Equiv.cast (congrArg Nat.Partition hm) ν)
        (Equiv.cast (congrArg Nat.Partition (congrArg (a + ·) hm)) κ) =
        TauCeti.littlewoodRichardsonCoeff μ ν κ := by
    intro m₁ m₂ hm ν κ; subst hm; rfl
  have h2 : Equiv.cast (congrArg Nat.Partition (congrArg (a + ·) (add_comm b c)))
      (Equiv.cast (congrArg Nat.Partition (add_assoc a b c)) lam) ∈ lrStar A (lrStar C B) :=
    ⟨μ, hμ, Equiv.cast (congrArg Nat.Partition (add_comm b c)) η, mem_lrStar_comm.mp hη,
      by rwa [hcast_lr (add_comm b c)]⟩
  refine mem_lrStar_assoc.mpr ?_
  have heq : Equiv.cast (congrArg Nat.Partition (add_assoc a c b))
      (Equiv.cast (congrArg Nat.Partition (Nat.add_right_comm a b c)) lam) =
      Equiv.cast (congrArg Nat.Partition (congrArg (a + ·) (add_comm b c)))
        (Equiv.cast (congrArg Nat.Partition (add_assoc a b c)) lam) := by
    rw [← equivCast_trans_partition (Nat.add_right_comm a b c) (add_assoc a c b),
      ← equivCast_trans_partition (add_assoc a b c) (congrArg (a + ·) (add_comm b c))]
  rwa [heq]

private theorem peel_left {m t₀ n' t' : ℕ} (hm : m < 2 * t₀) (hn' : n' < 2 * t')
    (ih : partitionBox (m + n') (t₀ + t') ⊆ lrStar (partitionBox m t₀) (partitionBox n' t')) :
    partitionBox ((m + 1) + n') ((t₀ + 1) + t') ⊆
      lrStar (partitionBox (m + 1) (t₀ + 1)) (partitionBox n' t') := fun lam hlam ↦ by
  have hcast : Equiv.cast (congrArg Nat.Partition (Nat.add_right_comm m 1 n')) lam ∈
      partitionBox ((m + n') + 1) ((t₀ + t') + 1) := by
    rw [cast_mem_partitionBox_iff (Nat.add_right_comm m 1 n')]
    exact partitionBox_mono (by omega) hlam
  rw [← partitionBox_lrStar_one_eq (by omega)] at hcast
  have hcomm := mem_lrStar_right_comm (lrStar_mono ih Set.Subset.rfl hcast)
  rw [partitionBox_lrStar_one_eq hm] at hcomm
  simpa using hcomm

private theorem rowLen_zero_ge_two_of_colLen_lt_card {D : YoungDiagram}
    (h : D.colLen 0 < D.card) : 2 ≤ D.rowLen 0 := by
  by_contra hlt
  have hle : D.card ≤ D.colLen 0 := by
    rw [card_eq_sum_range_rowLen D le_rfl]
    calc ∑ r ∈ range (D.colLen 0), D.rowLen r
        ≤ ∑ _r ∈ range (D.colLen 0), 1 :=
          sum_le_sum fun r _ ↦ (D.rowLen_anti 0 r (Nat.zero_le r)).trans (by omega)
      _ = D.colLen 0 := by simp
  omega

private theorem partitionBox_lrStar_subset_rev :
    ∀ S : ℕ, ∀ {n n' t t' : ℕ}, n + n' ≤ S →
      n < 2 * t → t ≤ n → n' < 2 * t' → t' ≤ n' →
      partitionBox (n + n') (t + t') ⊆ lrStar (partitionBox n t) (partitionBox n' t') := by
  intro S
  induction S using Nat.strong_induction_on with
  | _ S ihS =>
    intro n n' t t' hS hn ht hn' ht'
    by_cases hn_slack : n + 2 ≤ 2 * t
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + 1 := ⟨t - 1, by omega⟩
      exact peel_left (by omega) hn'
        (ihS (m + n') (by omega) le_rfl (by omega) (by omega) hn' ht')
    · by_cases hn'_slack : n' + 2 ≤ 2 * t'
      · intro lam hlam; rw [mem_lrStar_comm]
        have hlam' : Equiv.cast (congrArg Nat.Partition (add_comm n n')) lam ∈
            partitionBox (n' + n) (t' + t) := by
          rw [cast_mem_partitionBox_iff (add_comm n n')]
          exact partitionBox_mono (by omega) hlam
        obtain ⟨m', rfl⟩ : ∃ m', n' = m' + 1 := ⟨n' - 1, by omega⟩
        obtain ⟨t₀', rfl⟩ : ∃ t₀', t' = t₀' + 1 := ⟨t' - 1, by omega⟩
        exact peel_left (by omega) hn
          (ihS (m' + n) (by omega) le_rfl (by omega) (by omega) hn ht) hlam'
      · obtain ⟨a, rfl, rfl⟩ : ∃ a, n = 2 * a + 1 ∧ t = a + 1 := ⟨t - 1, by omega, by omega⟩
        obtain ⟨b, rfl, rfl⟩ : ∃ b, n' = 2 * b + 1 ∧ t' = b + 1 := ⟨t' - 1, by omega, by omega⟩
        by_cases hb0 : b = 0
        · subst hb0
          simpa only [Nat.mul_zero, zero_add] using
            (partitionBox_lrStar_one_eq (m := 2 * a + 1) (s := a + 1) (by omega)).ge
        · by_cases ha0 : a = 0
          · subst ha0; intro lam hlam; rw [mem_lrStar_comm]
            have hlam' : Equiv.cast (congrArg Nat.Partition (add_comm (2 * 0 + 1) (2 * b + 1)))
                lam ∈ partitionBox ((2 * b + 1) + (2 * 0 + 1)) ((b + 1) + 1) := by
              rw [cast_mem_partitionBox_iff (add_comm (2 * 0 + 1) (2 * b + 1))]
              exact partitionBox_mono (by omega) hlam
            exact (partitionBox_lrStar_one_eq (m := 2 * b + 1) (s := b + 1) (by omega)).ge hlam'
          · have odd_odd_ordered : ∀ {a₁ b₁ : ℕ}, 1 ≤ a₁ → a₁ ≤ b₁ →
                (2 * a₁ + 1) + (2 * b₁ + 1) ≤ S →
                partitionBox ((2 * a₁ + 1) + (2 * b₁ + 1)) ((a₁ + 1) + (b₁ + 1)) ⊆
                  lrStar (partitionBox (2 * a₁ + 1) (a₁ + 1))
                    (partitionBox (2 * b₁ + 1) (b₁ + 1)) := by
              intro a₁ b₁ ha₁ hab₁ hS₁ lam ⟨hr, hc⟩
              have hcardD : (ofPartition lam).card = (2 * a₁ + 1) + (2 * b₁ + 1) :=
                card_ofPartition lam
              have hr2 : 2 ≤ (ofPartition lam).rowLen 0 :=
                rowLen_zero_ge_two_of_colLen_lt_card (by omega)
              have hc2 : 2 ≤ (ofPartition lam).colLen 0 := by
                rw [← rowLen_transpose]
                exact rowLen_zero_ge_two_of_colLen_lt_card
                  (by rw [card_transpose, colLen_transpose]; omega)
              have ih_sub : ∀ n₁ n₁' t₁ t₁' : ℕ, n₁ + n₁' < (2 * a₁ + 1) + (2 * b₁ + 1) →
                  n₁ < 2 * t₁ → t₁ ≤ n₁ → n₁' < 2 * t₁' → t₁' ≤ n₁' →
                  partitionBox (n₁ + n₁') (t₁ + t₁') ⊆
                    lrStar (partitionBox n₁ t₁) (partitionBox n₁' t₁') :=
                fun n₁ n₁' t₁ t₁' hlt ↦ ihS (n₁ + n₁') (by omega) le_rfl
              by_cases hrb : (ofPartition lam).rowLen 0 ≤ b₁ + 1
              · exact partitionBox_odd_delete_first_row ha₁ (by omega) ih_sub hr2 hrb (by omega)
              · by_cases hcb : (ofPartition lam).colLen 0 ≤ b₁ + 1
                · refine conj_mem_lrStar_box (partitionBox_odd_delete_first_row
                    (lam := lam.conjugate) ha₁ (by omega) ih_sub ?_ ?_ ?_)
                  · rw [ofPartition_conjugate, rowLen_transpose]; exact hc2
                  · rw [ofPartition_conjugate, rowLen_transpose]; exact hcb
                  · rw [ofPartition_conjugate, colLen_transpose]; omega
                · exact partitionBox_odd_odd_remaining ha₁ hab₁ (by omega) (by omega)
                    (by omega) (by omega)
            rcases le_total a b with hab | hba
            · exact odd_odd_ordered (by omega) hab hS
            · intro lam hlam; rw [mem_lrStar_comm]
              have hlam' : Equiv.cast (congrArg Nat.Partition (add_comm (2 * a + 1) (2 * b + 1)))
                  lam ∈ partitionBox ((2 * b + 1) + (2 * a + 1)) ((b + 1) + (a + 1)) := by
                rw [cast_mem_partitionBox_iff (add_comm (2 * a + 1) (2 * b + 1))]
                exact partitionBox_mono (by omega) hlam
              exact odd_odd_ordered (by omega) hba (by omega) hlam'

/-- Natural-number formulation of **Lemma 2.2** (`lem: B star`, `[GL2, Proposition 3.3]`): for
$n, n', t, t' \in \mathbb{N}$ with $n < 2t$, $t \le n$, $n' < 2t'$, and $t' \le n'$,
$\mathcal{B}_n(t) \star \mathcal{B}_{n'}(t') = \mathcal{B}_{n+n'}(t+t')$. -/
theorem partitionBox_lrStar_eq_nat {n n' t t' : ℕ}
    (hn : n < 2 * t) (ht : t ≤ n) (hn' : n' < 2 * t') (ht' : t' ≤ n') :
    lrStar (partitionBox n t) (partitionBox n' t') = partitionBox (n + n') (t + t') :=
  Set.Subset.antisymm partitionBox_lrStar_subset
    (partitionBox_lrStar_subset_rev (n + n') le_rfl hn ht hn' ht')

/-- **Lemma 2.2** (`lem: B star`, `[GL2, Proposition 3.3]`): for $n, n', t, t' \in \mathbb{N}$
with $n/2 < t \le n$ and $n'/2 < t' \le n'$,
$\mathcal{B}_n(t) \star \mathcal{B}_{n'}(t') = \mathcal{B}_{n+n'}(t+t')$. -/
theorem partitionBox_lrStar_eq {n n' t t' : ℕ}
    (hn : (n : ℚ) / 2 < (t : ℚ)) (ht : t ≤ n)
    (hn' : (n' : ℚ) / 2 < (t' : ℚ)) (ht' : t' ≤ n') :
    lrStar (partitionBox n t) (partitionBox n' t') = partitionBox (n + n') (t + t') :=
  partitionBox_lrStar_eq_nat (half_lt_iff.mp hn) ht (half_lt_iff.mp hn') ht'

/-- Multi-factor corollary of **Lemma 2.2**: for any composition $\alpha : \mathrm{Fin}\, k \to
\mathbb{N}$ of $n$ and grid bounds $t : \mathrm{Fin}\, k \to \mathbb{N}$ satisfying
$\alpha_i < 2 t_i$ and $t_i \le \alpha_i$ for all $i$,
$\mathcal{B}_{\alpha_1}(t_1) \star \cdots \star \mathcal{B}_{\alpha_k}(t_k) =
\mathcal{B}_n(\sum_i t_i)$. -/
theorem multiLRStar_partitionBox_eq :
    ∀ {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) (t : Fin k → ℕ),
      (∀ i, α i < 2 * t i) → (∀ i, t i ≤ α i) →
      multiLRStar α hα (fun i ↦ partitionBox (α i) (t i)) = partitionBox n (∑ i, t i)
  | 0, n, α, hα, t, _, _ => by
      have hn : n = 0 := by simpa using hα.symm
      subst hn; ext lam
      simp only [mem_multiLRStar_iff, univ_eq_empty, sum_empty, partitionBox_self, Set.mem_univ,
        iff_true]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | 1, n, α, hα, t, _, _ => by
      rw [multiLRStar_one]
      have h0 : α 0 = n := by simpa using hα
      subst h0; ext lam
      simp only [Set.mem_image, Fin.sum_univ_one]
      exact ⟨fun ⟨μ, hμ, h⟩ ↦ h ▸ (cast_mem_partitionBox_iff rfl).mpr hμ,
        fun hlam ↦ ⟨lam, hlam, rfl⟩⟩
  | k + 2, n, α, hα, t, hlo, hhi => by
      set n' := ∑ j : Fin (k + 1), α j.succ
      set T' := ∑ j : Fin (k + 1), t j.succ
      have ih := multiLRStar_partitionBox_eq (fun j : Fin (k + 1) ↦ α j.succ) rfl
        (fun j ↦ t j.succ) (fun j ↦ hlo j.succ) (fun j ↦ hhi j.succ)
      have hn'_lt : n' < 2 * T' := by
        calc n' = ∑ j : Fin (k + 1), α j.succ := rfl
          _ < ∑ j : Fin (k + 1), 2 * t j.succ :=
              sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ hlo j.succ
          _ = 2 * T' := (mul_sum _ _ _).symm
      have hT'_le : T' ≤ n' := sum_le_sum fun j _ ↦ hhi j.succ
      ext lam
      rw [multiLRStar_cons, ih,
        partitionBox_lrStar_eq_nat (hlo 0) (hhi 0) hn'_lt hT'_le,
        cast_mem_partitionBox_iff ((Fin.sum_univ_succ α).symm.trans hα).symm, Fin.sum_univ_succ]

end Papers.arxiv_2301_07580
