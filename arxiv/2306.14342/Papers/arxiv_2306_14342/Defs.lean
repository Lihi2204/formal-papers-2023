module

public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.Coding.LCD
public import TauCeti.InformationTheory.Coding.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, "New Euclidean and Hermitian
   Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances", arXiv:2306.14342 (v1),
   https://arxiv.org/abs/2306.14342. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.14342/README.md.
-/

/-!
# Preliminaries and the $[{\bf u} \mid {\bf u} + {\bf v}]$ Plotkin Construction

This module formalizes the foundational definitions and preliminary identities from Section 1 and
Section 2 of Hao Chen, *"New Euclidean and Hermitian Self-Dual Cyclic Codes with Square-Root-Like
Minimum Distances"* (`arXiv:2306.14342v1`):

1. Euclidean dual-containing codes (`IsEuclideanDualContaining`: ${\bf C}^\perp \subseteq {\bf C}$)
   and the duality relation with Euclidean self-orthogonal codes (`Submodule.IsSelfOrthogonal`).
2. Hermitian dual-containing codes (`IsHermitianDualContaining`:
   ${\bf C}^{\perp_H} \subseteq {\bf C}$), Hermitian LCD codes (`IsHermitianLCD`:
   ${\bf C}^{\perp_H} \cap {\bf C} = \{0\}$), and the duality relation with Hermitian
   self-orthogonal codes (`Submodule.IsHermitianSelfOrthogonal`).
3. The coordinatewise $q$-th power operation ${\bf C}^q$ (`qPowerCode`) on linear codes over
   ${\bf F}_{q^2}$ and the factorization ${\bf C}^{\perp_H} = ({\bf C}^\perp)^q = ({\bf C}^q)^\perp$
   (`hermitianDual_eq_qPowerCode_euclideanDual`, `hermitianDual_eq_euclideanDual_qPowerCode`).
4. The $[{\bf u} \mid {\bf u} + {\bf v}]$ Plotkin construction (`plotkinWord`, `plotkinLinearMap`,
   `plotkinLinearEquiv`, `plotkinCode`) mapping pairs of length-$n$ words/codes to length-$2n$
   words/codes on `Fin (2 * n) → R`, together with its dimension formula, Euclidean and Hermitian
   inner-product identities, and Hamming weight bounds.
-/

public section

namespace Papers.arxiv_2306_14342

open Module TauCeti

/-! ### Section 1: Euclidean dual-containing codes -/

section EuclideanDualContaining

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- A linear code ${\bf C} \subseteq R^\iota$ is **Euclidean dual-containing** if
${\bf C}^\perp \subseteq {\bf C}$ (`main.tex:32`). -/
def IsEuclideanDualContaining (C : LinearCode R ι) : Prop :=
  C.euclideanDual ≤ C

/-- Unfolding lemma for `IsEuclideanDualContaining`. -/
theorem isEuclideanDualContaining_def (C : LinearCode R ι) :
    IsEuclideanDualContaining C = (C.euclideanDual ≤ C) := by rfl

/-- Characterization of `IsEuclideanDualContaining` via submodule inclusion
${\bf C}^\perp \le {\bf C}$. -/
@[simp, grind =]
theorem isEuclideanDualContaining_iff {C : LinearCode R ι} :
    IsEuclideanDualContaining C ↔ C.euclideanDual ≤ C := Iff.rfl

/-- Elimination form of `IsEuclideanDualContaining`. -/
theorem IsEuclideanDualContaining.euclideanDual_le {C : LinearCode R ι}
    (hC : IsEuclideanDualContaining C) : C.euclideanDual ≤ C := hC

/-- The full ambient space $\top$ is Euclidean dual-containing. -/
theorem isEuclideanDualContaining_top :
    IsEuclideanDualContaining (⊤ : LinearCode R ι) := by
  simp

/-- The Euclidean dual of a Euclidean dual-containing code is Euclidean self-orthogonal
(`main.tex:32`). -/
theorem IsEuclideanDualContaining.isSelfOrthogonal_euclideanDual {C : LinearCode R ι}
    (hC : IsEuclideanDualContaining C) : C.euclideanDual.IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le]
  exact hC.euclideanDual_le.trans (Submodule.le_euclideanDual_comm.mp le_rfl)

/-- Any Euclidean self-dual code is Euclidean dual-containing. -/
theorem isEuclideanDualContaining_of_isSelfDual {C : LinearCode R ι}
    (hC : C.IsSelfDual) : IsEuclideanDualContaining C := by
  rw [isEuclideanDualContaining_iff, hC.euclideanDual_eq]

end EuclideanDualContaining

section EuclideanDualContainingField

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Over a field, ${\bf C}$ is Euclidean dual-containing if and only if ${\bf C}^\perp$ is
Euclidean self-orthogonal (`main.tex:32`). -/
theorem isEuclideanDualContaining_iff_isSelfOrthogonal_euclideanDual {C : LinearCode F ι} :
    IsEuclideanDualContaining C ↔ C.euclideanDual.IsSelfOrthogonal := by
  rw [isEuclideanDualContaining_iff, Submodule.isSelfOrthogonal_iff_le,
    Submodule.euclideanDual_euclideanDual]

/-- Over a field on a nonempty index set, a Euclidean dual-containing code is nonzero. -/
theorem IsEuclideanDualContaining.ne_bot [Nonempty ι] {C : LinearCode F ι}
    (hC : IsEuclideanDualContaining C) : C ≠ ⊥ := by
  intro hbot
  have hle : (⊤ : LinearCode F ι) ≤ ⊥ := by
    simpa [hbot, Submodule.euclideanDual_bot_eq_top] using hC.euclideanDual_le
  exact top_ne_bot (le_bot_iff.mp hle)

/-- For a Euclidean dual-containing code ${\bf C}$ with ${\bf C}^\perp \neq \perp$, the minimum
distance of ${\bf C}^\perp$ is at least the minimum distance of ${\bf C}$. -/
theorem IsEuclideanDualContaining.hammingMinDist_le_euclideanDual [DecidableEq F]
    {C : LinearCode F ι} (hC : IsEuclideanDualContaining C) (hne : C.euclideanDual ≠ ⊥) :
    (C : Set (ι → F)).hammingMinDist ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist :=
  Set.hammingMinDist_le_of_subcode hne hC.euclideanDual_le

end EuclideanDualContainingField

/-! ### Section 1: Hermitian dual-containing codes, Hermitian LCD codes, and ${\bf C}^q$ -/

section QPowerCode

variable {F ι : Type*} [Field F] [Finite F]

/-- The coordinatewise $q$-th power code
${\bf C}^q = \{(c_i^q)_{i \in \iota} : c \in {\bf C}\} \subseteq {\bf F}_{q^2}^\iota$
(`main.tex:32`). -/
def qPowerCode (q : ℕ) (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) : LinearCode F ι where
  carrier := {v : ι → F | (fun i ↦ v i ^ q) ∈ C}
  zero_mem' := by
    have hq0 : q ≠ 0 := FiniteField.ne_zero_of_natCard_eq_sq hq
    change (fun i : ι ↦ (0 : F) ^ q) ∈ C
    have h0 : (fun _ : ι ↦ (0 : F) ^ q) = 0 := by
      ext
      exact zero_pow hq0
    rw [h0]
    exact C.zero_mem
  add_mem' {x y} hx hy := by
    change (fun i ↦ (x i + y i) ^ q) ∈ C
    have hadd : (fun i ↦ (x i + y i) ^ q) = (fun i ↦ x i ^ q) + (fun i ↦ y i ^ q) := by
      ext i
      simpa [FiniteField.qFrobeniusEquiv_apply hq] using
        map_add (FiniteField.qFrobeniusEquiv F q hq) (x i) (y i)
    rw [hadd]
    exact C.add_mem hx hy
  smul_mem' c {x} hx := by
    change (fun i ↦ (c * x i) ^ q) ∈ C
    have hsmul : (fun i ↦ (c * x i) ^ q) = c ^ q • (fun i ↦ x i ^ q) := by
      ext i
      simp [mul_pow]
    rw [hsmul]
    exact C.smul_mem (c ^ q) hx

/-- Unfolding lemma for `qPowerCode`. -/
theorem qPowerCode_def (q : ℕ) (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) :
    (qPowerCode q hq C : Set (ι → F)) = {v : ι → F | (fun i ↦ v i ^ q) ∈ C} := by rfl

/-- Membership in `qPowerCode q hq C`: since $x \mapsto x^q$ is an involution on ${\bf F}_{q^2}$,
$v \in {\bf C}^q$ if and only if $(v_i^q)_i \in {\bf C}$ (equivalently $v = (c_i^q)_i$ for some
$c \in {\bf C}$). -/
@[simp, grind =]
theorem mem_qPowerCode_iff {q : ℕ} {hq : Nat.card F = q ^ 2} {C : LinearCode F ι} {v : ι → F} :
    v ∈ qPowerCode q hq C ↔ (fun i ↦ v i ^ q) ∈ C := Iff.rfl

/-- Explicit image characterization of `qPowerCode q hq C` matching
${\bf C}^q = \{(c_0^q, \dots, c_{n-1}^q) : c \in {\bf C}\}$
(`main.tex:32`). -/
theorem mem_qPowerCode_iff_exists {q : ℕ} (hq : Nat.card F = q ^ 2) {C : LinearCode F ι}
    {v : ι → F} :
    v ∈ qPowerCode q hq C ↔ ∃ c ∈ C, (fun i ↦ c i ^ q) = v := by
  rw [mem_qPowerCode_iff]
  constructor
  · intro hv
    refine ⟨fun i ↦ v i ^ q, hv, ?_⟩
    ext i
    simpa [FiniteField.qFrobeniusEquiv_apply hq] using
      FiniteField.qFrobeniusEquiv_involutive hq (v i)
  · rintro ⟨c, hc, rfl⟩
    have hinv : (fun i ↦ (c i ^ q) ^ q) = c := by
      ext i
      simpa [FiniteField.qFrobeniusEquiv_apply hq] using
        FiniteField.qFrobeniusEquiv_involutive hq (c i)
    rwa [hinv]

/-- Applying `qPowerCode q hq` twice returns the original code ${\bf C}$. -/
@[simp]
theorem qPowerCode_qPowerCode {q : ℕ} (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) :
    qPowerCode q hq (qPowerCode q hq C) = C := by
  ext v
  simp only [mem_qPowerCode_iff]
  have hinv : (fun i ↦ (v i ^ q) ^ q) = v := by
    ext i
    simpa [FiniteField.qFrobeniusEquiv_apply hq] using
      FiniteField.qFrobeniusEquiv_involutive hq (v i)
  rw [hinv]

end QPowerCode

section HermitianDualContaining

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- A linear code ${\bf C} \subseteq {\bf F}_{q^2}^\iota$ is **Hermitian dual-containing** if
${\bf C}^{\perp_H} \subseteq {\bf C}$ (`main.tex:32`). -/
def IsHermitianDualContaining (q : ℕ) (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) : Prop :=
  C.hermitianDual q hq ≤ C

/-- Unfolding lemma for `IsHermitianDualContaining`. -/
theorem isHermitianDualContaining_def (q : ℕ) (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) :
    IsHermitianDualContaining q hq C = (C.hermitianDual q hq ≤ C) := by rfl

/-- Characterization of `IsHermitianDualContaining` via submodule inclusion
${\bf C}^{\perp_H} \le {\bf C}$. -/
@[simp, grind =]
theorem isHermitianDualContaining_iff {q : ℕ} {hq : Nat.card F = q ^ 2} {C : LinearCode F ι} :
    IsHermitianDualContaining q hq C ↔ C.hermitianDual q hq ≤ C := Iff.rfl

/-- Elimination form of `IsHermitianDualContaining`. -/
theorem IsHermitianDualContaining.hermitianDual_le {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : LinearCode F ι} (hC : IsHermitianDualContaining q hq C) :
    C.hermitianDual q hq ≤ C := hC

/-- The full ambient space $\top$ is Hermitian dual-containing. -/
theorem isHermitianDualContaining_top (q : ℕ) (hq : Nat.card F = q ^ 2) :
    IsHermitianDualContaining q hq (⊤ : LinearCode F ι) := by
  simp

/-- The Hermitian dual of a Hermitian dual-containing code is Hermitian self-orthogonal
(`main.tex:32`). -/
theorem IsHermitianDualContaining.isHermitianSelfOrthogonal_hermitianDual {q : ℕ}
    {hq : Nat.card F = q ^ 2} {C : LinearCode F ι}
    (hC : IsHermitianDualContaining q hq C) :
    (C.hermitianDual q hq).IsHermitianSelfOrthogonal q hq := by
  rw [Submodule.isHermitianSelfOrthogonal_def]
  exact hC.hermitianDual_le.trans ((Submodule.le_hermitianDual_comm hq).mp le_rfl)

/-- ${\bf C}$ is Hermitian dual-containing if and only if ${\bf C}^{\perp_H}$ is Hermitian
self-orthogonal (`main.tex:32`). -/
theorem isHermitianDualContaining_iff_isHermitianSelfOrthogonal_hermitianDual {q : ℕ}
    (hq : Nat.card F = q ^ 2) {C : LinearCode F ι} :
    IsHermitianDualContaining q hq C ↔
      (C.hermitianDual q hq).IsHermitianSelfOrthogonal q hq := by
  rw [isHermitianDualContaining_iff, Submodule.isHermitianSelfOrthogonal_def,
    Submodule.hermitianDual_hermitianDual]

/-- Any Hermitian self-dual code is Hermitian dual-containing. -/
theorem isHermitianDualContaining_of_isHermitianSelfDual {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : LinearCode F ι} (hC : C.IsHermitianSelfDual q hq) :
    IsHermitianDualContaining q hq C := by
  rw [isHermitianDualContaining_iff, hC.hermitianDual_eq]

/-- On a nonempty index set, a Hermitian dual-containing code is nonzero. -/
theorem IsHermitianDualContaining.ne_bot [Nonempty ι] {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : LinearCode F ι} (hC : IsHermitianDualContaining q hq C) : C ≠ ⊥ := by
  intro hbot
  have hle : (⊤ : LinearCode F ι) ≤ ⊥ := by
    simpa [hbot, Submodule.hermitianDual_bot] using hC.hermitianDual_le
  exact top_ne_bot (le_bot_iff.mp hle)

/-- For a Hermitian dual-containing code ${\bf C}$ with ${\bf C}^{\perp_H} \neq \perp$, the minimum
distance of ${\bf C}^{\perp_H}$ is at least the minimum distance of ${\bf C}$. -/
theorem IsHermitianDualContaining.hammingMinDist_le_hermitianDual [DecidableEq F]
    {q : ℕ} {hq : Nat.card F = q ^ 2} {C : LinearCode F ι}
    (hC : IsHermitianDualContaining q hq C) (hne : C.hermitianDual q hq ≠ ⊥) :
    (C : Set (ι → F)).hammingMinDist ≤ (C.hermitianDual q hq : Set (ι → F)).hammingMinDist :=
  Set.hammingMinDist_le_of_subcode hne hC.hermitianDual_le

/-- A linear code ${\bf C} \subseteq {\bf F}_{q^2}^\iota$ is **Hermitian linear complementary dual
(LCD)** if ${\bf C}^{\perp_H} \cap {\bf C} = \{0\}$ (`main.tex:32`).
-/
def IsHermitianLCD (q : ℕ) (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) : Prop :=
  Disjoint (C.hermitianDual q hq) C

/-- Unfolding lemma for `IsHermitianLCD`. -/
theorem isHermitianLCD_def (q : ℕ) (hq : Nat.card F = q ^ 2) (C : LinearCode F ι) :
    IsHermitianLCD q hq C = Disjoint (C.hermitianDual q hq) C := by rfl

/-- Characterization of `IsHermitianLCD` via ${\bf C}^{\perp_H} \sqcap {\bf C} = \perp$. -/
@[simp, grind =]
theorem isHermitianLCD_iff {q : ℕ} {hq : Nat.card F = q ^ 2} {C : LinearCode F ι} :
    IsHermitianLCD q hq C ↔ C.hermitianDual q hq ⊓ C = ⊥ :=
  disjoint_iff

/-- **Hermitian dual factorization** ${\bf C}^{\perp_H} = ({\bf C}^\perp)^q$
(`main.tex:32`). -/
theorem hermitianDual_eq_qPowerCode_euclideanDual {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : LinearCode F ι) :
    C.hermitianDual q hq = qPowerCode q hq C.euclideanDual := by
  ext y
  rw [Submodule.mem_hermitianDual hq, mem_qPowerCode_iff, Submodule.mem_euclideanDual']
  simp only [CodingTheory.hermitianInner_def, dotProduct]

/-- **Hermitian dual factorization** ${\bf C}^{\perp_H} = ({\bf C}^q)^\perp$
(`main.tex:32`). -/
theorem hermitianDual_eq_euclideanDual_qPowerCode {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : LinearCode F ι) :
    C.hermitianDual q hq = (qPowerCode q hq C).euclideanDual := by
  ext y
  rw [Submodule.mem_hermitianDual' hq, Submodule.mem_euclideanDual']
  constructor
  · intro hy x hx
    rw [mem_qPowerCode_iff_exists hq] at hx
    rcases hx with ⟨c, hc, rfl⟩
    simpa [CodingTheory.hermitianInner_def, dotProduct, mul_comm] using hy c hc
  · intro hy c hc
    have hcq : (fun i ↦ c i ^ q) ∈ qPowerCode q hq C :=
      (mem_qPowerCode_iff_exists hq).mpr ⟨c, hc, rfl⟩
    simpa [CodingTheory.hermitianInner_def, dotProduct, mul_comm] using hy (fun i ↦ c i ^ q) hcq

end HermitianDualContaining

/-! ### Section 2: The $[{\bf u} \mid {\bf u} + {\bf v}]$ Plotkin construction -/

section PlotkinConstruction

/-- The index-splitting equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending `Sum.inl i` to `i` and
`Sum.inr i` to `n + i`. -/
def finSumEquivFinTwoMul (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Unfolding lemma for `finSumEquivFinTwoMul`. -/
theorem finSumEquivFinTwoMul_def (n : ℕ) :
    finSumEquivFinTwoMul n = finSumFinEquiv.trans (finCongr (by omega)) := by rfl

/-- Evaluation of `finSumEquivFinTwoMul n` on `Sum.inl i`. -/
@[simp, grind =]
theorem finSumEquivFinTwoMul_inl_val {n : ℕ} (i : Fin n) :
    (finSumEquivFinTwoMul n (Sum.inl i) : ℕ) = (i : ℕ) := by rfl

/-- Evaluation of `finSumEquivFinTwoMul n` on `Sum.inr i`. -/
@[simp, grind =]
theorem finSumEquivFinTwoMul_inr_val {n : ℕ} (i : Fin n) :
    (finSumEquivFinTwoMul n (Sum.inr i) : ℕ) = n + (i : ℕ) := by rfl

/-- Given two length-$n$ words ${\bf u}, {\bf v} \in R^n$, `plotkinWord u v : Fin (2 * n) → R` is
the concatenated word $[{\bf u} \mid {\bf u} + {\bf v}] \in R^{2n}$ taking value $u_i$ for
$0 \le i < n$ and $u_{i-n} + v_{i-n}$ for $n \le i < 2n$
(`main.tex:79`). -/
def plotkinWord {R : Type*} [Add R] {n : ℕ} (u v : Fin n → R) : Fin (2 * n) → R :=
  fun i ↦
    if h : (i : ℕ) < n then
      u ⟨(i : ℕ), h⟩
    else
      u ⟨(i : ℕ) - n, by omega⟩ + v ⟨(i : ℕ) - n, by omega⟩

/-- Unfolding lemma for `plotkinWord`. -/
theorem plotkinWord_def {R : Type*} [Add R] {n : ℕ} (u v : Fin n → R) :
    plotkinWord u v = fun i : Fin (2 * n) ↦
      if h : (i : ℕ) < n then
        u ⟨(i : ℕ), h⟩
      else
        u ⟨(i : ℕ) - n, by omega⟩ + v ⟨(i : ℕ) - n, by omega⟩ := by rfl

/-- Coordinate of `plotkinWord u v` in the first half ($i < n$). -/
@[simp, grind =]
theorem plotkinWord_apply_lt {R : Type*} [Add R] {n : ℕ} (u v : Fin n → R) {i : Fin (2 * n)}
    (hi : (i : ℕ) < n) :
    plotkinWord u v i = u ⟨(i : ℕ), hi⟩ := by
  simp [plotkinWord, hi]

/-- Coordinate of `plotkinWord u v` in the second half ($n \le i < 2n$). -/
@[simp, grind =]
theorem plotkinWord_apply_ge {R : Type*} [Add R] {n : ℕ} (u v : Fin n → R) {i : Fin (2 * n)}
    (hi : n ≤ (i : ℕ)) :
    plotkinWord u v i = u ⟨(i : ℕ) - n, by omega⟩ + v ⟨(i : ℕ) - n, by omega⟩ := by
  have hnot : ¬ ((i : ℕ) < n) := Nat.not_lt.mpr hi
  simp [plotkinWord, hnot]

/-- Coordinate of `plotkinWord u v` on `finSumEquivFinTwoMul n (Sum.inl j)`. -/
@[grind =]
theorem plotkinWord_inl {R : Type*} [Add R] {n : ℕ} (u v : Fin n → R) (j : Fin n) :
    plotkinWord u v (finSumEquivFinTwoMul n (Sum.inl j)) = u j := by
  rw [plotkinWord_apply_lt u v (by simp [j.isLt])]
  rfl

/-- Coordinate of `plotkinWord u v` on `finSumEquivFinTwoMul n (Sum.inr j)`. -/
@[grind =]
theorem plotkinWord_inr {R : Type*} [Add R] {n : ℕ} (u v : Fin n → R) (j : Fin n) :
    plotkinWord u v (finSumEquivFinTwoMul n (Sum.inr j)) = u j + v j := by
  have hge : n ≤ (finSumEquivFinTwoMul n (Sum.inr j) : ℕ) := by simp
  rw [plotkinWord_apply_ge u v hge]
  have hidx : (⟨(finSumEquivFinTwoMul n (Sum.inr j) : ℕ) - n, by omega⟩ : Fin n) = j := by
    ext
    simp
  rw [hidx]

/-- Sum over `Fin (2 * n)` decomposed into the first $n$ coordinates and the last $n$ coordinates.
-/
theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (2 * n) → M) :
    ∑ i : Fin (2 * n), f i =
      (∑ j : Fin n, f (finSumEquivFinTwoMul n (Sum.inl j))) +
        (∑ j : Fin n, f (finSumEquivFinTwoMul n (Sum.inr j))) := by
  rw [← Fintype.sum_equiv (finSumEquivFinTwoMul n) _ f (fun _ ↦ rfl), Fintype.sum_sum_type]

/-- The $R$-linear map `(u, v) ↦ [u | u + v]` from `(Fin n → R) × (Fin n → R)` to
`Fin (2 * n) → R`. -/
def plotkinLinearMap (R : Type*) [Semiring R] (n : ℕ) :
    ((Fin n → R) × (Fin n → R)) →ₗ[R] (Fin (2 * n) → R) where
  toFun uv := plotkinWord uv.1 uv.2
  map_add' x y := by
    ext i
    by_cases hi : (i : ℕ) < n
    · simp [hi]
    · have hge : n ≤ (i : ℕ) := Nat.not_lt.mp hi
      simp [hge, add_add_add_comm]
  map_smul' c x := by
    ext i
    by_cases hi : (i : ℕ) < n
    · simp [hi]
    · have hge : n ≤ (i : ℕ) := Nat.not_lt.mp hi
      simp [hge, mul_add]

/-- Unfolding lemma for `plotkinLinearMap`. -/
@[simp, grind =]
theorem plotkinLinearMap_apply {R : Type*} [Semiring R] {n : ℕ}
    (uv : (Fin n → R) × (Fin n → R)) :
    plotkinLinearMap R n uv = plotkinWord uv.1 uv.2 := by rfl

/-- Over any ring $R$, the $[{\bf u} \mid {\bf u} + {\bf v}]$ map is a linear equivalence
`((Fin n → R) × (Fin n → R)) ≃ₗ[R] (Fin (2 * n) → R)`. -/
def plotkinLinearEquiv (R : Type*) [Ring R] (n : ℕ) :
    ((Fin n → R) × (Fin n → R)) ≃ₗ[R] (Fin (2 * n) → R) :=
  { plotkinLinearMap R n with
    invFun := fun w ↦
      (fun j ↦ w (finSumEquivFinTwoMul n (Sum.inl j)),
       fun j ↦ w (finSumEquivFinTwoMul n (Sum.inr j)) -
         w (finSumEquivFinTwoMul n (Sum.inl j)))
    left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun j ↦ by simp) (funext fun j ↦ by simp)
    right_inv := fun w ↦ by
      ext i
      change plotkinWord
        (fun j ↦ w (finSumEquivFinTwoMul n (Sum.inl j)))
        (fun j ↦ w (finSumEquivFinTwoMul n (Sum.inr j)) -
          w (finSumEquivFinTwoMul n (Sum.inl j))) i = w i
      by_cases hi : (i : ℕ) < n
      · rw [plotkinWord_apply_lt _ _ hi]
        congr 1
      · have hge : n ≤ (i : ℕ) := Nat.not_lt.mp hi
        rw [plotkinWord_apply_ge _ _ hge, add_sub_cancel]
        congr 1
        refine Fin.ext ?_
        simp [Nat.add_sub_of_le hge] }

/-- Coercion of `plotkinLinearEquiv` to `plotkinLinearMap`. -/
@[simp]
theorem plotkinLinearEquiv_toLinearMap (R : Type*) [Ring R] (n : ℕ) :
    (plotkinLinearEquiv R n).toLinearMap = plotkinLinearMap R n := by rfl

/-- Application of `plotkinLinearEquiv`. -/
@[simp, grind =]
theorem plotkinLinearEquiv_apply {R : Type*} [Ring R] {n : ℕ}
    (uv : (Fin n → R) × (Fin n → R)) :
    plotkinLinearEquiv R n uv = plotkinWord uv.1 uv.2 := by rfl

/-- Over any ring $R$, `plotkinWord u₁ v₁ = plotkinWord u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂`. -/
@[simp]
theorem plotkinWord_inj {R : Type*} [Ring R] {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n → R} :
    plotkinWord u₁ v₁ = plotkinWord u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  rw [← Prod.mk.injEq, ← (plotkinLinearEquiv R n).injective.eq_iff]
  rfl

/-- `plotkinWord u v = 0 ↔ u = 0 ∧ v = 0`. -/
@[simp]
theorem plotkinWord_eq_zero_iff {R : Type*} [Ring R] {n : ℕ} {u v : Fin n → R} :
    plotkinWord u v = 0 ↔ u = 0 ∧ v = 0 := by
  have h0 : plotkinWord (0 : Fin n → R) (0 : Fin n → R) = 0 :=
    (plotkinLinearMap R n).map_zero
  conv_lhs => rw [← h0]
  exact plotkinWord_inj

/-- The **$[{\bf u} \mid {\bf u} + {\bf v}]$ Plotkin code** constructed from two linear codes
${\bf C}_1, {\bf C}_2 \subseteq R^n$:
$${\bf C} = \{[{\bf u} \mid {\bf u} + {\bf v}] : {\bf u} \in {\bf C}_1, {\bf v} \in {\bf C}_2\}
  \subseteq R^{2n}$$
(`main.tex:79,85`). -/
def plotkinCode {R : Type*} [Semiring R] {n : ℕ}
    (C₁ C₂ : LinearCode R (Fin n)) : LinearCode R (Fin (2 * n)) :=
  (C₁.prod C₂).map (plotkinLinearMap R n)

/-- Unfolding lemma for `plotkinCode`. -/
theorem plotkinCode_def {R : Type*} [Semiring R] {n : ℕ}
    (C₁ C₂ : LinearCode R (Fin n)) :
    plotkinCode C₁ C₂ = (C₁.prod C₂).map (plotkinLinearMap R n) := by rfl

/-- Membership in `plotkinCode C₁ C₂`. -/
@[simp, grind =]
theorem mem_plotkinCode_iff {R : Type*} [Semiring R] {n : ℕ}
    {C₁ C₂ : LinearCode R (Fin n)} {w : Fin (2 * n) → R} :
    w ∈ plotkinCode C₁ C₂ ↔ ∃ u ∈ C₁, ∃ v ∈ C₂, plotkinWord u v = w := by
  simp only [plotkinCode, Submodule.mem_map, Submodule.mem_prod, Prod.exists,
    plotkinLinearMap_apply]
  tauto

/-- For $u \in C_1$ and $v \in C_2$, `plotkinWord u v ∈ plotkinCode C₁ C₂`. -/
theorem plotkinWord_mem_plotkinCode {R : Type*} [Semiring R] {n : ℕ}
    {C₁ C₂ : LinearCode R (Fin n)} {u v : Fin n → R} (hu : u ∈ C₁) (hv : v ∈ C₂) :
    plotkinWord u v ∈ plotkinCode C₁ C₂ :=
  mem_plotkinCode_iff.mpr ⟨u, hu, v, hv, rfl⟩

/-- **Dimension of the $[{\bf u} \mid {\bf u} + {\bf v}]$ code**:
$\dim({\bf C}) = \dim({\bf C}_1) + \dim({\bf C}_2)$
(`main.tex:81,94`). -/
theorem finrank_plotkinCode {F : Type*} [Field F] {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) :
    Module.finrank F (plotkinCode C₁ C₂) = Module.finrank F C₁ + Module.finrank F C₂ := by
  rw [plotkinCode, ← plotkinLinearEquiv_toLinearMap,
    LinearEquiv.finrank_map_eq (plotkinLinearEquiv F n),
    (Submodule.prodEquiv C₁ C₂).finrank_eq, Module.finrank_prod]

/-- **Euclidean inner product formula for $[{\bf u} \mid {\bf u} + {\bf v}]$ codewords**:
$$\langle [{\bf u}_1 \mid {\bf u}_1 + {\bf v}_1], [{\bf u}_2 \mid {\bf u}_2 + {\bf v}_2] \rangle
  = (1 + 1)\langle {\bf u}_1, {\bf u}_2 \rangle + \langle {\bf u}_1, {\bf v}_2 \rangle
    + \langle {\bf u}_2, {\bf v}_1 \rangle + \langle {\bf v}_1, {\bf v}_2 \rangle$$
(`main.tex:81`). -/
theorem dotProduct_plotkinWord {R : Type*} [CommSemiring R] {n : ℕ}
    (u₁ v₁ u₂ v₂ : Fin n → R) :
    plotkinWord u₁ v₁ ⬝ᵥ plotkinWord u₂ v₂ =
      (1 + 1 : R) * (u₁ ⬝ᵥ u₂) + (u₁ ⬝ᵥ v₂) + (u₂ ⬝ᵥ v₁) + (v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct, sum_fin_two_mul, plotkinWord_inl, plotkinWord_inr]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Hermitian inner product formula for $[{\bf u} \mid {\bf u} + {\bf v}]$ codewords** over
${\bf F}_{q^2}$:
$$\langle [{\bf u}_1 \mid {\bf u}_1 + {\bf v}_1], [{\bf u}_2 \mid {\bf u}_2 + {\bf v}_2] \rangle_H
  = (1 + 1)\langle {\bf u}_1, {\bf u}_2 \rangle_H + \langle {\bf u}_1, {\bf v}_2 \rangle_H
    + \langle {\bf v}_1, {\bf u}_2 \rangle_H + \langle {\bf v}_1, {\bf v}_2 \rangle_H$$
(`main.tex:81`). -/
theorem hermitianInner_plotkinWord {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → F) :
    CodingTheory.hermitianInner q (plotkinWord u₁ v₁) (plotkinWord u₂ v₂) =
      (1 + 1 : F) * CodingTheory.hermitianInner q u₁ u₂ +
        CodingTheory.hermitianInner q u₁ v₂ +
        CodingTheory.hermitianInner q v₁ u₂ +
        CodingTheory.hermitianInner q v₁ v₂ := by
  simp only [CodingTheory.hermitianInner_def, sum_fin_two_mul, plotkinWord_inl, plotkinWord_inr]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (u₁ j + v₁ j) ^ q = u₁ j ^ q + v₁ j ^ q := by
    simpa [FiniteField.qFrobeniusEquiv_apply hq] using
      map_add (FiniteField.qFrobeniusEquiv F q hq) (u₁ j) (v₁ j)
  rw [hpow]
  ring

/-- The Hamming weight of $[{\bf u} \mid {\bf u} + {\bf v}]$ equals
$\mathrm{wt}({\bf u}) + \mathrm{wt}({\bf u} + {\bf v})$. -/
theorem hammingNorm_plotkinWord_eq_add {R : Type*} [AddGroup R] [DecidableEq R] {n : ℕ}
    (u v : Fin n → R) :
    hammingNorm (plotkinWord u v) = hammingNorm u + hammingNorm (u + v) := by
  have hsum :
      hammingNorm (plotkinWord u v) =
        ∑ i : Fin (2 * n), if plotkinWord u v i ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  have hu : hammingNorm u = ∑ j : Fin n, if u j ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  have huv : hammingNorm (u + v) = ∑ j : Fin n, if (u + v) j ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  rw [hsum, sum_fin_two_mul, hu, huv]
  simp [Pi.add_apply]

/-- When ${\bf v} = 0$, $\mathrm{wt}([{\bf u} \mid {\bf u}]) = 2\,\mathrm{wt}({\bf u})$. -/
@[simp]
theorem hammingNorm_plotkinWord_zero_right {R : Type*} [AddGroup R] [DecidableEq R] {n : ℕ}
    (u : Fin n → R) :
    hammingNorm (plotkinWord u 0) = 2 * hammingNorm u := by
  rw [hammingNorm_plotkinWord_eq_add, add_zero, two_mul]

/-- Triangle-inequality lower bound:
$\mathrm{wt}({\bf v}) \le \mathrm{wt}([{\bf u} \mid {\bf u} + {\bf v}])$. -/
theorem le_hammingNorm_plotkinWord_right {R : Type*} [AddGroup R] [DecidableEq R] {n : ℕ}
    (u v : Fin n → R) :
    hammingNorm v ≤ hammingNorm (plotkinWord u v) := by
  rw [hammingNorm_plotkinWord_eq_add]
  have hv : hammingNorm v = ∑ j : Fin n, if v j ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  have hu : hammingNorm u = ∑ j : Fin n, if u j ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  have huv : hammingNorm (u + v) = ∑ j : Fin n, if u j + v j ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  rw [hv, hu, huv, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases huj : u j = 0
  · by_cases hvj : v j = 0 <;> simp [huj, hvj]
  · split_ifs <;> omega

end PlotkinConstruction

end Papers.arxiv_2306_14342
