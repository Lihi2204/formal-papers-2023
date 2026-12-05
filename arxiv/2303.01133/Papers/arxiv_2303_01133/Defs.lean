module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import PaperLib.Analysis.SignRegularity.Basic
public import PaperLib.FieldTheory.Finite.CyclotomicCoset
public import PaperLib.Geometry.Building.UnitaryTree
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Acceptability of Classical Groups

This module defines element-conjugate homomorphisms, globally conjugate homomorphisms,
acceptable and strongly acceptable groups, standard bilinear/quadratic forms for the classical
groups, and the polynomial and partition concepts from Section 3 of `arXiv:2303.01133`.

## Main declarations

- `IsElementConjugate`, `IsGloballyConjugate`: local and global conjugacy of group homomorphisms.
- `IsAcceptable`, `IsStronglyAcceptable`: Larsen's acceptability predicates, with universe-lifting
  (`IsAcceptable.isGloballyConjugate_of_finite`) and invariance under `MulEquiv`.
- `antiDiag`, `paperSymplecticMatrix`, `paperSymplecticGroup`: anti-diagonal matrix and
  symplectic form matching Section 3.3.
- `stdEvenQuadraticForm`, `stdOddQuadraticForm`, `evenOrthogonalMatrix`, `oddOrthogonalMatrix`:
  standard non-degenerate quadratic forms and symmetric bilinear form matrices for orthogonal
  groups.
- `twistedDual`, `IsTwistedSymmetric`, `IsTwistedIrreducible`: twisted dual polynomials
  (Section 3.2, Definition 3.1).
- `dualPoly`, `IsSelfReciprocal`, `IsStarIrreducible`, `IsMilnorType1`, `IsMilnorType2`,
  `IsMilnorType3`: reciprocal dual polynomials and Milnor's classification (Section 3.3,
  Definition 3.2).
- `IsSymplecticPartition`, `IsOrthogonalPartition`: symplectic and orthogonal partitions
  (Section 3.3, Definitions 3.3–3.4).

## Source correspondence

- `Introduction.tex:3-9`: definitions of element-conjugate, globally conjugate, acceptable, and
  strongly acceptable groups (`arXiv:2303.01133`).
- `conju.tex:10-66`: unitary, symplectic, and orthogonal form conventions; Definitions 3.1–3.4;
  Milnor's Type 1–3 classification of `∗`-irreducible polynomials.

## Formalization notes

None in the definitions themselves; see `Papers/arxiv-2303.01133/README.md` for discrepancies in
subsequent lemmas and the non-existence of nontrivial involutions on algebraically closed fields
of positive characteristic.
-/

public section

namespace Papers.arxiv_2303_01133

open scoped Matrix

universe u v w

@[expose]
def MonoidHom.IsElementConjugate {H : Type u} {Γ : Type v} [Group H] [Group Γ]
    (φ₁ φ₂ : H →* Γ) : Prop :=
  ∀ h : H, IsConj (φ₁ h) (φ₂ h)

@[expose]
def MonoidHom.IsConjugate {H : Type u} {Γ : Type v} [Group H] [Group Γ]
    (φ₁ φ₂ : H →* Γ) : Prop :=
  ∃ g : Γ, ∀ h : H, g * φ₁ h * g⁻¹ = φ₂ h

@[expose]
def Group.IsAcceptable (Γ : Type u) [Group Γ] : Prop :=
  ∀ (H : Type u) [Group H] (φ₁ φ₂ : H →* Γ),
    MonoidHom.IsElementConjugate φ₁ φ₂ → MonoidHom.IsConjugate φ₁ φ₂

section Conjugacy

variable {H : Type u} {Γ : Type v} [Group H] [Group Γ]

/-- Two group homomorphisms `φ₁, φ₂ : H →* Γ` are **element-conjugate** if for every `h : H`,
the images `φ₁ h` and `φ₂ h` are conjugate in `Γ`. -/
abbrev IsElementConjugate (φ₁ φ₂ : H →* Γ) : Prop :=
  MonoidHom.IsElementConjugate φ₁ φ₂

theorem isElementConjugate_def (φ₁ φ₂ : H →* Γ) :
    IsElementConjugate φ₁ φ₂ = ∀ h : H, IsConj (φ₁ h) (φ₂ h) :=
  rfl

@[simp]
theorem isElementConjugate_iff (φ₁ φ₂ : H →* Γ) :
    IsElementConjugate φ₁ φ₂ ↔ ∀ h : H, ∃ g : Γ, g * φ₁ h * g⁻¹ = φ₂ h := by
  simp only [IsElementConjugate, MonoidHom.IsElementConjugate, isConj_iff]

theorem IsElementConjugate.refl (φ : H →* Γ) : IsElementConjugate φ φ :=
  fun _ ↦ IsConj.refl _

theorem IsElementConjugate.symm {φ₁ φ₂ : H →* Γ} (h : IsElementConjugate φ₁ φ₂) :
    IsElementConjugate φ₂ φ₁ :=
  fun x ↦ (h x).symm

theorem IsElementConjugate.trans {φ₁ φ₂ φ₃ : H →* Γ}
    (h₁₂ : IsElementConjugate φ₁ φ₂) (h₂₃ : IsElementConjugate φ₂ φ₃) :
    IsElementConjugate φ₁ φ₃ :=
  fun x ↦ (h₁₂ x).trans (h₂₃ x)

theorem IsElementConjugate.comp {H' : Type w} [Group H'] {φ₁ φ₂ : H →* Γ}
    (h : IsElementConjugate φ₁ φ₂) (ψ : H' →* H) :
    IsElementConjugate (φ₁.comp ψ) (φ₂.comp ψ) := by
  rw [isElementConjugate_def] at h ⊢
  exact fun x ↦ h (ψ x)

theorem IsElementConjugate.map_comp {Γ' : Type w} [Group Γ'] {φ₁ φ₂ : H →* Γ}
    (h : IsElementConjugate φ₁ φ₂) (f : Γ →* Γ') :
    IsElementConjugate (f.comp φ₁) (f.comp φ₂) := by
  rw [isElementConjugate_iff] at h ⊢
  intro x
  obtain ⟨g, hg⟩ := h x
  refine ⟨f g, ?_⟩
  change f g * f (φ₁ x) * (f g)⁻¹ = f (φ₂ x)
  rw [← map_inv, ← map_mul, ← map_mul, hg]

/-- Two group homomorphisms `φ₁, φ₂ : H →* Γ` are **globally conjugate** if there exists a single
element `g : Γ` such that `g * φ₁ h * g⁻¹ = φ₂ h` for all `h : H`. -/
abbrev IsGloballyConjugate (φ₁ φ₂ : H →* Γ) : Prop :=
  MonoidHom.IsConjugate φ₁ φ₂

theorem isGloballyConjugate_def (φ₁ φ₂ : H →* Γ) :
    IsGloballyConjugate φ₁ φ₂ = ∃ g : Γ, ∀ h : H, g * φ₁ h * g⁻¹ = φ₂ h :=
  rfl

@[simp]
theorem isGloballyConjugate_iff (φ₁ φ₂ : H →* Γ) :
    IsGloballyConjugate φ₁ φ₂ ↔ ∃ g : Γ, ∀ h : H, g * φ₁ h * g⁻¹ = φ₂ h :=
  Iff.rfl

theorem IsGloballyConjugate.refl (φ : H →* Γ) : IsGloballyConjugate φ φ :=
  ⟨1, fun _ ↦ by simp⟩

theorem IsGloballyConjugate.symm {φ₁ φ₂ : H →* Γ} (h : IsGloballyConjugate φ₁ φ₂) :
    IsGloballyConjugate φ₂ φ₁ := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, fun x ↦ ?_⟩
  rw [← hg x, inv_inv]
  simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

theorem IsGloballyConjugate.trans {φ₁ φ₂ φ₃ : H →* Γ}
    (h₁₂ : IsGloballyConjugate φ₁ φ₂) (h₂₃ : IsGloballyConjugate φ₂ φ₃) :
    IsGloballyConjugate φ₁ φ₃ := by
  rcases h₁₂ with ⟨g₁, hg₁⟩
  rcases h₂₃ with ⟨g₂, hg₂⟩
  refine ⟨g₂ * g₁, fun x ↦ ?_⟩
  calc
    (g₂ * g₁) * φ₁ x * (g₂ * g₁)⁻¹ = g₂ * ((g₁ * φ₁ x * g₁⁻¹) * g₂⁻¹) := by
      simp only [mul_inv_rev, mul_assoc]
    _ = g₂ * (φ₂ x * g₂⁻¹) := by rw [hg₁ x]
    _ = φ₃ x := by rw [← mul_assoc, hg₂ x]

theorem IsGloballyConjugate.isElementConjugate {φ₁ φ₂ : H →* Γ}
    (h : IsGloballyConjugate φ₁ φ₂) : IsElementConjugate φ₁ φ₂ := by
  rcases h with ⟨g, hg⟩
  intro x
  rw [isConj_iff]
  exact ⟨g, hg x⟩

theorem IsGloballyConjugate.comp {H' : Type w} [Group H'] {φ₁ φ₂ : H →* Γ}
    (h : IsGloballyConjugate φ₁ φ₂) (ψ : H' →* H) :
    IsGloballyConjugate (φ₁.comp ψ) (φ₂.comp ψ) := by
  rw [isGloballyConjugate_iff] at h ⊢
  rcases h with ⟨g, hg⟩
  exact ⟨g, fun x ↦ hg (ψ x)⟩

theorem IsGloballyConjugate.map_comp {Γ' : Type w} [Group Γ'] {φ₁ φ₂ : H →* Γ}
    (h : IsGloballyConjugate φ₁ φ₂) (f : Γ →* Γ') :
    IsGloballyConjugate (f.comp φ₁) (f.comp φ₂) := by
  rw [isGloballyConjugate_iff] at h ⊢
  rcases h with ⟨g, hg⟩
  refine ⟨f g, fun x ↦ ?_⟩
  change f g * f (φ₁ x) * (f g)⁻¹ = f (φ₂ x)
  rw [← map_inv, ← map_mul, ← map_mul, hg x]

end Conjugacy

section Acceptability

/-- A group `Γ` is **acceptable** (due to M. Larsen) if for every finite group `H`, any two
element-conjugate homomorphisms `φ₁, φ₂ : H →* Γ` are globally conjugate. -/
def IsAcceptable (Γ : Type u) [Group Γ] : Prop :=
  ∀ (H : Type) [Group H] [Finite H] (φ₁ φ₂ : H →* Γ),
    IsElementConjugate φ₁ φ₂ → IsGloballyConjugate φ₁ φ₂

theorem isAcceptable_def (Γ : Type u) [Group Γ] :
    IsAcceptable Γ =
      ∀ (H : Type) [Group H] [Finite H] (φ₁ φ₂ : H →* Γ),
        IsElementConjugate φ₁ φ₂ → IsGloballyConjugate φ₁ φ₂ := by
  rfl

private structure FinCarrier (n : ℕ) : Type where
  val : Fin n

private theorem finite_finCarrier (n : ℕ) : Finite (FinCarrier n) :=
  Finite.of_equiv (Fin n) ⟨FinCarrier.mk, FinCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Universe-polymorphic elimination for `IsAcceptable`: acceptability implies global conjugacy
for element-conjugate homomorphisms from finite groups in any universe `w`. -/
theorem IsAcceptable.isGloballyConjugate_of_finite {Γ : Type u} [Group Γ]
    (hΓ : IsAcceptable Γ) {H : Type w} [Group H] [Finite H]
    {φ₁ φ₂ : H →* Γ} (h : IsElementConjugate φ₁ φ₂) :
    IsGloballyConjugate φ₁ φ₂ := by
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin H
  let e : H ≃ FinCarrier n := e₀.trans ⟨FinCarrier.mk, FinCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Group (FinCarrier n) := e.symm.group
  have _ : Finite (FinCarrier n) := finite_finCarrier n
  let ψ : FinCarrier n ≃* H :=
    { toEquiv := e.symm
      map_mul' := fun x y ↦ by
        change e.symm (e (e.symm x * e.symm y)) = e.symm x * e.symm y
        simp }
  have hec : IsElementConjugate (φ₁.comp ψ.toMonoidHom) (φ₂.comp ψ.toMonoidHom) :=
    h.comp ψ.toMonoidHom
  obtain ⟨g, hg⟩ := (isGloballyConjugate_iff _ _).mp
    (hΓ (FinCarrier n) (φ₁.comp ψ.toMonoidHom) (φ₂.comp ψ.toMonoidHom) hec)
  rw [isGloballyConjugate_iff]
  refine ⟨g, fun x ↦ ?_⟩
  have hx := hg (ψ.symm x)
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hx

/-- Acceptability is preserved under group isomorphisms (`MulEquiv`). -/
theorem isAcceptable_iff_of_mulEquiv {Γ₁ : Type u} {Γ₂ : Type v} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) : IsAcceptable Γ₁ ↔ IsAcceptable Γ₂ := by
  constructor
  · intro h₁ H _ _ φ₁ φ₂ hec
    have hec' : IsElementConjugate (e.symm.toMonoidHom.comp φ₁) (e.symm.toMonoidHom.comp φ₂) :=
      hec.map_comp e.symm.toMonoidHom
    obtain ⟨g, hg⟩ := (isGloballyConjugate_iff _ _).mp (h₁ H _ _ hec')
    rw [isGloballyConjugate_iff]
    refine ⟨e g, fun x ↦ ?_⟩
    have hx := congrArg e (hg x)
    simp only [map_mul, map_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] at hx
    exact hx
  · intro h₂ H _ _ φ₁ φ₂ hec
    have hec' : IsElementConjugate (e.toMonoidHom.comp φ₁) (e.toMonoidHom.comp φ₂) :=
      hec.map_comp e.toMonoidHom
    obtain ⟨g, hg⟩ := (isGloballyConjugate_iff _ _).mp (h₂ H _ _ hec')
    rw [isGloballyConjugate_iff]
    refine ⟨e.symm g, fun x ↦ ?_⟩
    have hx := congrArg e.symm (hg x)
    simp only [map_mul, map_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at hx
    exact hx

/-- Every abelian group is acceptable. -/
theorem isAcceptable_of_commGroup (Γ : Type u) [CommGroup Γ] : IsAcceptable Γ := by
  intro H _ _ φ₁ φ₂ hec
  rw [isGloballyConjugate_iff]
  refine ⟨1, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := (isElementConjugate_iff φ₁ φ₂).mp hec h
  simpa only [one_mul, inv_one, mul_one, mul_comm g (φ₁ h), mul_inv_cancel_right] using hg

/-- Every subsingleton (trivial) group is acceptable. -/
theorem isAcceptable_of_subsingleton (Γ : Type u) [Group Γ] [Subsingleton Γ] :
    IsAcceptable Γ := by
  intro H _ _ φ₁ φ₂ _
  exact (isGloballyConjugate_iff _ _).mpr ⟨1, fun _ ↦ Subsingleton.elim _ _⟩

/-- A group `Γ` is **strongly acceptable** (at universe `v`) if for every group `H : Type v`
(not necessarily finite), any two element-conjugate homomorphisms `φ₁, φ₂ : H →* Γ` are globally
conjugate. -/
def IsStronglyAcceptable (Γ : Type u) [Group Γ] : Prop :=
  ∀ (H : Type v) [Group H] (φ₁ φ₂ : H →* Γ),
    IsElementConjugate φ₁ φ₂ → IsGloballyConjugate φ₁ φ₂

theorem isStronglyAcceptable_def (Γ : Type u) [Group Γ] :
    IsStronglyAcceptable.{u, v} Γ =
      ∀ (H : Type v) [Group H] (φ₁ φ₂ : H →* Γ),
        IsElementConjugate φ₁ φ₂ → IsGloballyConjugate φ₁ φ₂ := by
  rfl

/-- Every strongly acceptable group (at universe `0`) is acceptable. -/
theorem IsStronglyAcceptable.isAcceptable {Γ : Type u} [Group Γ]
    (hΓ : IsStronglyAcceptable.{u, 0} Γ) : IsAcceptable Γ :=
  fun H _ _ φ₁ φ₂ hec ↦ hΓ H φ₁ φ₂ hec

/-- Every group satisfying `Group.IsAcceptable` is strongly acceptable at every universe `v`. -/
theorem isStronglyAcceptable_of_groupIsAcceptable {Γ : Type u} [Group Γ]
    (hΓ : Group.IsAcceptable Γ) : IsStronglyAcceptable.{u, v} Γ := by
  intro H _ φ₁ φ₂ hec
  let f : H →* Γ × Γ :=
    { toFun := fun h ↦ (φ₁ h, φ₂ h)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  let K := f.range
  let ψ₁ : K →* Γ :=
    { toFun := fun k ↦ k.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let ψ₂ : K →* Γ :=
    { toFun := fun k ↦ k.1.2
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hecK : MonoidHom.IsElementConjugate ψ₁ ψ₂ := by
    rintro ⟨_, ⟨h, rfl⟩⟩
    exact hec h
  obtain ⟨g, hg⟩ := hΓ K ψ₁ ψ₂ hecK
  refine ⟨g, fun h ↦ ?_⟩
  exact hg ⟨f h, ⟨h, rfl⟩⟩

/-- Strong acceptability at universe `u` coincides with `Group.IsAcceptable`. -/
theorem isStronglyAcceptable_iff_groupIsAcceptable (Γ : Type u) [Group Γ] :
    IsStronglyAcceptable.{u, u} Γ ↔ Group.IsAcceptable Γ :=
  Iff.rfl

end Acceptability

section ClassicalForms

/-- The `n × n` anti-diagonal (exchange) matrix `Λₙ` with `1`s on the anti-diagonal
`i.rev = j` and `0`s elsewhere, reusing `Matrix.exchangeMatrix`. -/
abbrev antiDiag (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.exchangeMatrix n R

theorem antiDiag_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    antiDiag R n = Matrix.of fun i j ↦ if i.rev = j then 1 else 0 := by
  ext i j
  simp [Matrix.exchangeMatrix_apply, eq_comm]

theorem antiDiag_apply {R : Type*} [Zero R] [One R] (n : ℕ) (i j : Fin n) :
    antiDiag R n i j = if i.rev = j then 1 else 0 := by
  simp [Matrix.exchangeMatrix_apply, eq_comm]

theorem antiDiag_transpose {R : Type*} [Zero R] [One R] (n : ℕ) :
    (antiDiag R n)ᵀ = antiDiag R n :=
  Matrix.exchangeMatrix_transpose n R

theorem antiDiag_mul_antiDiag {R : Type*} [Semiring R] (n : ℕ) :
    antiDiag R n * antiDiag R n = 1 :=
  Matrix.exchangeMatrix_mul_exchangeMatrix n R

theorem antiDiag_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (antiDiag R n).map f = antiDiag S n := by
  ext i j
  simp only [Matrix.map_apply, antiDiag_apply]
  split_ifs <;> simp

/-- The `2n × 2n` alternating form matrix `J = [[0, Λₙ], [-Λₙ, 0]]` used in Section 3.3
(`conju.tex:27-31`). -/
def paperSymplecticMatrix (R : Type*) [Ring R] (n : ℕ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦
    if i.1 + j.1 + 1 = 2 * n then
      if i.1 < n then 1 else -1
    else 0

theorem paperSymplecticMatrix_def (R : Type*) [Ring R] (n : ℕ) :
    paperSymplecticMatrix R n = Matrix.of fun i j ↦
      if i.1 + j.1 + 1 = 2 * n then
        if i.1 < n then 1 else -1
      else 0 := by
  rfl

@[simp]
theorem paperSymplecticMatrix_apply {R : Type*} [Ring R] (n : ℕ) (i j : Fin (2 * n)) :
    paperSymplecticMatrix R n i j =
      if i.1 + j.1 + 1 = 2 * n then
        if i.1 < n then 1 else -1
      else 0 := by
  rfl

/-- The symplectic group defined directly via `paperSymplecticMatrix` as
`{A ∈ GL (Fin (2 * n)) R | Aᵀ * J * A = J}` (`conju.tex:31`). -/
def paperSymplecticGroup (R : Type*) [CommRing R] (n : ℕ) :
    Subgroup (GL (Fin (2 * n)) R) :=
  BruhatTits.unitaryGroup (RingHom.id R) (paperSymplecticMatrix R n)

theorem paperSymplecticGroup_def (R : Type*) [CommRing R] (n : ℕ) :
    paperSymplecticGroup R n =
      BruhatTits.unitaryGroup (RingHom.id R) (paperSymplecticMatrix R n) := by
  rfl

@[simp]
theorem mem_paperSymplecticGroup_iff {R : Type*} [CommRing R] {n : ℕ}
    {g : GL (Fin (2 * n)) R} :
    g ∈ paperSymplecticGroup R n ↔
      (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)ᵀ * paperSymplecticMatrix R n *
        (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) = paperSymplecticMatrix R n := by
  rw [paperSymplecticGroup, BruhatTits.mem_unitaryGroup_iff]
  have hid : ((g : Matrix (Fin (2 * n)) (Fin (2 * n)) R).map (RingHom.id R)) =
      (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) := by
    ext i j
    rfl
  rw [hid]

/-- The symmetric bilinear form matrix `J_e = [[0, Λ_m], [Λ_m, 0]] = Λ_{2m}` for the even
orthogonal group `O(2m, K)` (`conju.tex:36`). -/
def evenOrthogonalMatrix (R : Type*) [Zero R] [One R] (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.exchangeMatrix (2 * m) R

theorem evenOrthogonalMatrix_def (R : Type*) [Zero R] [One R] (m : ℕ) :
    evenOrthogonalMatrix R m = antiDiag R (2 * m) := by
  rfl

/-- The symmetric bilinear form matrix `J_o = [[0, 0, Λ_m], [0, α, 0], [Λ_m, 0, 0]]` for the
odd orthogonal group `O(2m + 1, K)` (`conju.tex:35`). -/
def oddOrthogonalMatrix (R : Type*) [Zero R] [One R] (m : ℕ) (α : R) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R :=
  Matrix.of fun i j ↦
    if i.1 = m ∧ j.1 = m then α
    else if i.rev = j then 1 else 0

theorem oddOrthogonalMatrix_def (R : Type*) [Zero R] [One R] (m : ℕ) (α : R) :
    oddOrthogonalMatrix R m α = Matrix.of fun i j ↦
      if i.1 = m ∧ j.1 = m then α
      else if i.rev = j then 1 else 0 := by
  rfl

@[simp]
theorem oddOrthogonalMatrix_apply {R : Type*} [Zero R] [One R] (m : ℕ) (α : R)
    (i j : Fin (2 * m + 1)) :
    oddOrthogonalMatrix R m α i j =
      if i.1 = m ∧ j.1 = m then α
      else if i.rev = j then 1 else 0 := by
  rfl

/-- The standard hyperbolic quadratic form `Q_e(v) = ∑_{i < m} v_i * v_{2m - 1 - i}` on
`Fin (2 * m) → R`, whose polar bilinear form has matrix `evenOrthogonalMatrix R m` in all
characteristics. -/
def stdEvenQuadraticForm (R : Type*) [CommRing R] (m : ℕ) :
    QuadraticForm R (Fin (2 * m) → R) :=
  Matrix.toQuadraticForm' (Matrix.of fun i j : Fin (2 * m) ↦
    if i.1 < m ∧ i.rev = j then (1 : R) else 0)

theorem stdEvenQuadraticForm_def (R : Type*) [CommRing R] (m : ℕ) :
    stdEvenQuadraticForm R m =
      Matrix.toQuadraticForm' (Matrix.of fun i j : Fin (2 * m) ↦
        if i.1 < m ∧ i.rev = j then (1 : R) else 0) := by
  rfl

@[simp]
theorem stdEvenQuadraticForm_apply {R : Type*} [CommRing R] (m : ℕ)
    (v : Fin (2 * m) → R) :
    stdEvenQuadraticForm R m v =
      ∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨2 * m - 1 - i.1, by omega⟩ := by
  classical
  simp only [stdEvenQuadraticForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrow : ∀ i : Fin (2 * m),
      v i * ∑ j : Fin (2 * m), (if i.1 < m ∧ i.rev = j then (1 : R) else 0) * v j =
        if i.1 < m then v i * v i.rev else 0 := by
    intro i
    by_cases hi : i.1 < m
    · simp only [hi, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single i.rev]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro hmem
        exact absurd (Finset.mem_univ i.rev) hmem
    · simp [hi]
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  · intro j _
    refine ⟨⟨j.1, by omega⟩, ?_, by ext; rfl⟩
    simp [j.2]
  · intro i hi
    have hlt : i.1 < m := (Finset.mem_filter.mp hi).2
    have hrev : i.rev = ⟨2 * m - 1 - i.1, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hrev]

/-- The standard odd-dimensional quadratic form
`Q_o(v) = (∑_{i < m} v_i * v_{2m - i}) + α * (v_m)^2` on `Fin (2 * m + 1) → R`. -/
def stdOddQuadraticForm (R : Type*) [CommRing R] (m : ℕ) (α : R) :
    QuadraticForm R (Fin (2 * m + 1) → R) :=
  Matrix.toQuadraticForm' (Matrix.of fun i j : Fin (2 * m + 1) ↦
    if i.1 = m ∧ j.1 = m then α
    else if i.1 < m ∧ i.rev = j then (1 : R) else 0)

theorem stdOddQuadraticForm_def (R : Type*) [CommRing R] (m : ℕ) (α : R) :
    stdOddQuadraticForm R m α =
      Matrix.toQuadraticForm' (Matrix.of fun i j : Fin (2 * m + 1) ↦
        if i.1 = m ∧ j.1 = m then α
        else if i.1 < m ∧ i.rev = j then (1 : R) else 0) := by
  rfl

@[simp]
theorem stdOddQuadraticForm_apply {R : Type*} [CommRing R] (m : ℕ) (α : R)
    (v : Fin (2 * m + 1) → R) :
    stdOddQuadraticForm R m α v =
      (∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩) +
        α * v ⟨m, by omega⟩ * v ⟨m, by omega⟩ := by
  classical
  simp only [stdOddQuadraticForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrow : ∀ i : Fin (2 * m + 1),
      v i * ∑ j : Fin (2 * m + 1),
          (if i.1 = m ∧ j.1 = m then α else if i.1 < m ∧ i.rev = j then (1 : R) else 0) * v j =
        if i.1 = m then α * v i * v i
        else if i.1 < m then v i * v i.rev else 0 := by
    intro i
    by_cases hm : i.1 = m
    · simp only [hm, true_and, lt_irrefl, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (2 * m + 1))]
      · have hi : (⟨m, by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext hm.symm
        simp only [↓reduceIte, hi]
        ring
      · intro j _ hj
        have hjm : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
        simp [hjm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hm, false_and, ↓reduceIte]
      by_cases hlt : i.1 < m
      · simp only [hlt, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single i.rev]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · simp [hlt]
  simp_rw [hrow]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin (2 * m + 1) ↦
      if i.1 = m then α * v i * v i else if i.1 < m then v i * v i.rev else 0)
    (Finset.mem_univ (⟨m, by omega⟩ : Fin (2 * m + 1)))
  rw [← hsplit, add_comm]
  simp only [↓reduceIte]
  congr 1
  have herase :
      ∑ i ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1)),
        (if i.1 = m then α * v i * v i else if i.1 < m then v i * v i.rev else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) ↦ i.1 < m), v i * v i.rev := by
    rw [Finset.sum_filter]
    refine Finset.sum_subset_zero_on_sdiff (by intro x _; exact Finset.mem_univ x) ?_ ?_
    · intro i hi
      have hmem : i = ⟨m, by omega⟩ := by
        by_contra hc
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ i⟩)
      simp [hmem]
    · intro i hi
      have hne : i.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [hne]
  rw [herase]
  refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  · intro j _
    refine ⟨⟨j.1, by omega⟩, ?_, by ext; rfl⟩
    simp [j.2]
  · intro i hi
    have hrev : i.rev = ⟨2 * m - i.1, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hrev]

end ClassicalForms

section SectionThreeDefinitions

open Polynomial

variable {K : Type u} [Field K]

/-- The **twisted dual** of a polynomial `f ∈ K[X]` with respect to an endomorphism `σ : K →+* K`,
defined by `f̃(X) = σ(f(0))⁻¹ * X^(deg f) * (f.map σ)(X⁻¹)`
(`= C (σ (f.coeff 0))⁻¹ * (f.map σ).reverse`; `conju.tex:17-21`, Definition 3.1). -/
noncomputable def twistedDual (σ : K →+* K) (f : K[X]) : K[X] :=
  C (σ (f.coeff 0))⁻¹ * (f.map σ).reverse

theorem twistedDual_def (σ : K →+* K) (f : K[X]) :
    twistedDual σ f = C (σ (f.coeff 0))⁻¹ * (f.map σ).reverse := by
  rfl

/-- A monic polynomial `f ∈ K[X]` with `f(0) ≠ 0` is **`~`-symmetric** with respect to `σ`
if `twistedDual σ f = f` (`conju.tex:19`, Definition 3.1). -/
def IsTwistedSymmetric (σ : K →+* K) (f : K[X]) : Prop :=
  f.Monic ∧ f.coeff 0 ≠ 0 ∧ twistedDual σ f = f

theorem isTwistedSymmetric_def (σ : K →+* K) (f : K[X]) :
    IsTwistedSymmetric σ f = (f.Monic ∧ f.coeff 0 ≠ 0 ∧ twistedDual σ f = f) := by
  rfl

@[simp]
theorem isTwistedSymmetric_iff (σ : K →+* K) (f : K[X]) :
    IsTwistedSymmetric σ f ↔ f.Monic ∧ f.coeff 0 ≠ 0 ∧ twistedDual σ f = f := by
  rfl

/-- A monic polynomial `f ∈ K[X]` with `f(0) ≠ 0` and `f ≠ 1` is **`~`-irreducible** if it has
no proper `~`-symmetric monic divisor (`conju.tex:19-20`, Definition 3.1). -/
def IsTwistedIrreducible (σ : K →+* K) (f : K[X]) : Prop :=
  f.Monic ∧ f.coeff 0 ≠ 0 ∧ f ≠ 1 ∧
    ∀ g : K[X], g ∣ f → IsTwistedSymmetric σ g → g = 1 ∨ g = f

theorem isTwistedIrreducible_def (σ : K →+* K) (f : K[X]) :
    IsTwistedIrreducible σ f =
      (f.Monic ∧ f.coeff 0 ≠ 0 ∧ f ≠ 1 ∧
        ∀ g : K[X], g ∣ f → IsTwistedSymmetric σ g → g = 1 ∨ g = f) := by
  rfl

/-- `X + 1` is `~`-irreducible over any field `K` and any endomorphism `σ : K →+* K`. -/
theorem isTwistedIrreducible_X_add_one (σ : K →+* K) :
    IsTwistedIrreducible σ (X + 1 : K[X]) := by
  have hm : (X + 1 : K[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : K)
  have hc0 : (X + 1 : K[X]).coeff 0 ≠ 0 := by simp
  have hne1 : (X + 1 : K[X]) ≠ 1 := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    simp at hd
  refine ⟨hm, hc0, hne1, fun g hdvd hg ↦ ?_⟩
  have hgm : g.Monic := hg.1
  have hle : g.natDegree ≤ 1 := by
    have h := Polynomial.natDegree_le_of_dvd hdvd hm.ne_zero
    simpa using h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    have hlc : g.coeff 0 = 1 := by
      have := hgm.leadingCoeff
      rwa [Polynomial.leadingCoeff, h0] at this
    simp [hlc]
  · right
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun hq0 ↦ by
      simp only [hq0, mul_zero] at hq
      exact hm.ne_zero hq
    have hdeg_sum : (X + 1 : K[X]).natDegree = g.natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hgm.ne_zero hq_ne]
    have hq0 : q.natDegree = 0 := by
      have hdeg1 : (X + 1 : K[X]).natDegree = 1 := by
        simp
      omega
    have hqlc : q.leadingCoeff = 1 := by
      have hlc_mul : (g * q).leadingCoeff = g.leadingCoeff * q.leadingCoeff :=
        Polynomial.leadingCoeff_mul g q
      rw [← hq, hm.leadingCoeff, hgm.leadingCoeff, one_mul] at hlc_mul
      exact hlc_mul.symm
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0]
      have hc0q : q.coeff 0 = 1 := by rwa [Polynomial.leadingCoeff, hq0] at hqlc
      simp [hc0q]
    rw [hq, hq1, mul_one]

/-- The **dual** (reciprocal) of a polynomial `f ∈ K[X]`, defined by
`f*(X) = f(0)⁻¹ * X^(deg f) * f(X⁻¹) = C (f.coeff 0)⁻¹ * f.reverse`
(`conju.tex:45-49`, Definition 3.2), reusing `Polynomial.reciprocal`. -/
noncomputable abbrev dualPoly (f : K[X]) : K[X] :=
  f.reciprocal

theorem dualPoly_def (f : K[X]) :
    dualPoly f = C (f.coeff 0)⁻¹ * f.reverse :=
  Polynomial.reciprocal_def f

theorem twistedDual_id (f : K[X]) :
    twistedDual (RingHom.id K) f = dualPoly f := by
  rw [twistedDual_def, dualPoly_def]
  simp

/-- A monic polynomial `f ∈ K[X]` with `f(0) ≠ 0` is **self-reciprocal** if `dualPoly f = f`
(`conju.tex:47`, Definition 3.2), reusing `Polynomial.IsNormSelfReciprocal`. -/
abbrev IsSelfReciprocal (f : K[X]) : Prop :=
  f.IsNormSelfReciprocal

theorem isSelfReciprocal_iff (f : K[X]) :
    IsSelfReciprocal f ↔ f.Monic ∧ f.coeff 0 ≠ 0 ∧ dualPoly f = f := by
  constructor
  · intro h
    have hm : f.Monic := h.monic
    have h' := (Polynomial.isNormSelfReciprocal_iff (f := f)).mp h
    exact ⟨hm, h'.1, h'.2⟩
  · intro h
    exact (Polynomial.isNormSelfReciprocal_iff (f := f)).mpr ⟨h.2.1, h.2.2⟩

theorem isSelfReciprocal_def (f : K[X]) :
    IsSelfReciprocal f = (f.Monic ∧ f.coeff 0 ≠ 0 ∧ dualPoly f = f) :=
  propext (isSelfReciprocal_iff f)

theorem isTwistedSymmetric_id_iff (f : K[X]) :
    IsTwistedSymmetric (RingHom.id K) f ↔ IsSelfReciprocal f := by
  rw [isTwistedSymmetric_iff, isSelfReciprocal_iff, twistedDual_id]

/-- A monic polynomial `f ∈ K[X]` with `f(0) ≠ 0` and `f ≠ 1` is **`*`-irreducible** if it has
no proper self-reciprocal monic divisor (`conju.tex:47-48`, Definition 3.2). -/
def IsStarIrreducible (f : K[X]) : Prop :=
  f.Monic ∧ f.coeff 0 ≠ 0 ∧ f ≠ 1 ∧
    ∀ g : K[X], g ∣ f → IsSelfReciprocal g → g = 1 ∨ g = f

theorem isStarIrreducible_def (f : K[X]) :
    IsStarIrreducible f =
      (f.Monic ∧ f.coeff 0 ≠ 0 ∧ f ≠ 1 ∧
        ∀ g : K[X], g ∣ f → IsSelfReciprocal g → g = 1 ∨ g = f) := by
  rfl

/-- `X + 1` is `*`-irreducible over any field `K`. -/
theorem isStarIrreducible_X_add_one : IsStarIrreducible (X + 1 : K[X]) := by
  have h := isTwistedIrreducible_X_add_one (K := K) (RingHom.id K)
  refine ⟨h.1, h.2.1, h.2.2.1, fun g hdvd hg ↦ ?_⟩
  exact h.2.2.2 g hdvd ((isTwistedSymmetric_id_iff g).mpr hg)

/-- Milnor Type 1 `*`-irreducible polynomial: self-reciprocal, irreducible, and of even degree
(`conju.tex:62`). -/
def IsMilnorType1 (f : K[X]) : Prop :=
  IsSelfReciprocal f ∧ Irreducible f ∧ Even f.natDegree

theorem isMilnorType1_def (f : K[X]) :
    IsMilnorType1 f = (IsSelfReciprocal f ∧ Irreducible f ∧ Even f.natDegree) := by
  rfl

/-- Concrete rational witness for `IsMilnorType1`. -/
theorem isMilnorType1_rat_witness :
    IsMilnorType1 (X ^ 2 + 1 : ℚ[X]) := by
  let f : ℚ[X] := X ^ 2 + 1
  have hlt : (1 : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by simp
  have hdeg : f.natDegree = 2 := by
    rw [show f = X ^ 2 + 1 from rfl, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hc0 : f.coeff 0 = 1 := by simp [f]
  have hrev : f.reverse = f := by
    ext k
    rw [Polynomial.coeff_reverse]
    rcases k with _ | _ | _ | k <;> simp [f, hdeg, Polynomial.revAt, Polynomial.coeff_one]
  have hself : IsSelfReciprocal f := by
    rw [isSelfReciprocal_iff, dualPoly_def, hc0, inv_one, map_one, one_mul, hrev]
    have hm : f.Monic :=
      (Polynomial.monic_X_pow 2).add_of_left (by simp : (1 : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree)
    exact ⟨hm, by decide, rfl⟩
  have hirr : Irreducible f := by
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg
      omega
    refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hp0 : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hf_ne)
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hf_ne)
      have hsum : p.natDegree + q.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
      have hno_root : ∀ r : ℚ, p.eval r ≠ 0 := by
        intro r hr
        have hfr : f.eval r = 0 := by rw [hpq, Polynomial.eval_mul, hr, zero_mul]
        have hfr' : r ^ 2 + 1 = 0 := by simpa [f] using hfr
        nlinarith [sq_nonneg r]
      have hp_deg_ne1 : p.natDegree ≠ 1 := by
        intro hp1
        let c1 : ℚ := p.coeff 1
        let c0 : ℚ := p.coeff 0
        have hp_eq : p = C c1 * X + C c0 := by
          ext i
          rcases i with _ | _ | i
          · simp [c0]
          · simp [c1]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 2)]
        have hlc : c1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hp0
          rwa [Polynomial.leadingCoeff, hp1] at this
        apply hno_root (-c0 / c1)
        rw [hp_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hlc]
        ring
      have hq_deg_ne1 : q.natDegree ≠ 1 := by
        intro hq1
        let c1 : ℚ := q.coeff 1
        let c0 : ℚ := q.coeff 0
        have hq_eq : q = C c1 * X + C c0 := by
          ext i
          rcases i with _ | _ | i
          · simp [c0]
          · simp [c1]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 2)]
        have hlc : c1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hq0
          rwa [Polynomial.leadingCoeff, hq1] at this
        have hfr : f.eval (-c0 / c1) = 0 := by
          rw [hpq, Polynomial.eval_mul]
          have hqr : q.eval (-c0 / c1) = 0 := by
            rw [hq_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            field_simp [hlc]
            ring
          rw [hqr, mul_zero]
        have hfr' : (-c0 / c1) ^ 2 + 1 = 0 := by simpa [f] using hfr
        nlinarith [sq_nonneg (-c0 / c1)]
      rcases Nat.lt_trichotomy p.natDegree 1 with hp0_lt | hp1 | hp2_gt
      · have hp_deg0 : p.natDegree = 0 := by omega
        left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg0]
        exact Polynomial.isUnit_C.mpr (Ne.isUnit (by
          intro h
          apply hp0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg0, h, map_zero]))
      · exact absurd hp1 hp_deg_ne1
      · have hq_deg0 : q.natDegree = 0 := by omega
        right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg0]
        exact Polynomial.isUnit_C.mpr (Ne.isUnit (by
          intro h
          apply hq0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg0, h, map_zero]))
  exact ⟨hself, hirr, ⟨1, by omega⟩⟩

/-- Milnor Type 2 `*`-irreducible polynomial: `f = g * dualPoly g` for a monic irreducible `g`
with `g(0) ≠ 0` and `g ≠ dualPoly g` (`conju.tex:64`). -/
def IsMilnorType2 (f : K[X]) : Prop :=
  ∃ g : K[X], g.Monic ∧ g.coeff 0 ≠ 0 ∧ Irreducible g ∧ g ≠ dualPoly g ∧ f = g * dualPoly g

theorem isMilnorType2_def (f : K[X]) :
    IsMilnorType2 f =
      (∃ g : K[X], g.Monic ∧ g.coeff 0 ≠ 0 ∧ Irreducible g ∧ g ≠ dualPoly g ∧
        f = g * dualPoly g) := by
  rfl

/-- Concrete rational witness for `IsMilnorType2`. -/
theorem isMilnorType2_rat_witness :
    IsMilnorType2 ((X - C (2 : ℚ)) * dualPoly (X - C (2 : ℚ))) := by
  let g : ℚ[X] := X - C (2 : ℚ)
  have hm : g.Monic := Polynomial.monic_X_sub_C 2
  have hc0 : g.coeff 0 = -2 := by simp [g]
  have hc0_ne : g.coeff 0 ≠ 0 := by rw [hc0]; norm_num
  have hirr : Irreducible g := Polynomial.irreducible_X_sub_C 2
  have hrev : g.reverse.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_reverse, hm.leadingCoeff]
  have hne : g ≠ dualPoly g := by
    intro heq
    have hcoeff := congrArg (fun p ↦ p.coeff 0) heq
    rw [dualPoly_def, Polynomial.coeff_C_mul, hrev, hc0, mul_one] at hcoeff
    norm_num at hcoeff
  exact ⟨g, hm, hc0_ne, hirr, hne, rfl⟩

/-- Over any field `K` of characteristic zero, there exists a Milnor Type 2 polynomial. -/
theorem exists_isMilnorType2 [CharZero K] :
    ∃ f : K[X], IsMilnorType2 f := by
  let g : K[X] := X - C (2 : K)
  have hm : g.Monic := Polynomial.monic_X_sub_C 2
  have hc0 : g.coeff 0 = -2 := by simp [g]
  have hc0_ne : g.coeff 0 ≠ 0 := by
    rw [hc0, neg_ne_zero]
    exact two_ne_zero
  have hirr : Irreducible g := Polynomial.irreducible_X_sub_C 2
  have hrev : g.reverse.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_reverse, hm.leadingCoeff]
  have hdual_c0 : (dualPoly g).coeff 0 = (-2 : K)⁻¹ := by
    rw [dualPoly_def, Polynomial.coeff_C_mul, hrev, hc0, mul_one]
  have hne : g ≠ dualPoly g := by
    intro heq
    have hcoeff : g.coeff 0 = (dualPoly g).coeff 0 := congrArg (fun p ↦ p.coeff 0) heq
    rw [hc0, hdual_c0] at hcoeff
    have h4 : (-2 : K) * (-2 : K) = 1 := by
      calc (-2 : K) * (-2 : K) = (-2 : K) * (-2 : K)⁻¹ := by rw [← hcoeff]
      _ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr two_ne_zero)
    have h3 : (3 : K) = 0 := by
      have : (4 : K) = 1 := by linear_combination h4
      linear_combination this
    exact (Nat.cast_ne_zero (R := K)).mpr (by decide : 3 ≠ 0) h3
  exact ⟨g * dualPoly g, g, hm, hc0_ne, hirr, hne, rfl⟩

/-- Milnor Type 3 `*`-irreducible polynomial: `f = X - 1` or `f = X + 1` (`conju.tex:66`). -/
def IsMilnorType3 (f : K[X]) : Prop :=
  f = X - 1 ∨ f = X + 1

theorem isMilnorType3_def (f : K[X]) :
    IsMilnorType3 f = (f = X - 1 ∨ f = X + 1) := by
  rfl

/-- The dual of a monic polynomial with nonzero constant term is involutive
(reusing `Polynomial.reciprocal_reciprocal`). -/
theorem dualPoly_dualPoly {f : K[X]} (hm : f.Monic) (h0 : f.coeff 0 ≠ 0) :
    dualPoly (dualPoly f) = f :=
  Polynomial.reciprocal_reciprocal hm h0

/-- A **symplectic partition** of `k` is a partition of `k` in which every odd part occurs with
even multiplicity (`conju.tex:50-54`, Definition 3.3). -/
def IsSymplecticPartition {k : ℕ} (p : Nat.Partition k) : Prop :=
  ∀ a : ℕ, Odd a → Even (p.parts.count a)

theorem isSymplecticPartition_def {k : ℕ} (p : Nat.Partition k) :
    IsSymplecticPartition p = ∀ a : ℕ, Odd a → Even (p.parts.count a) := by
  rfl

@[simp]
theorem isSymplecticPartition_iff {k : ℕ} (p : Nat.Partition k) :
    IsSymplecticPartition p ↔ ∀ a : ℕ, Odd a → Even (p.parts.count a) := by
  rfl

/-- The partition `1 + 1 = 2` is a symplectic partition of `2`. -/
theorem isSymplecticPartition_two_ones :
    ∃ p : Nat.Partition 2, IsSymplecticPartition p := by
  refine ⟨⟨{1, 1}, by decide, by decide⟩, fun a _ ↦ ?_⟩
  by_cases ha : a = 1
  · subst ha
    decide
  · have hcount : ({1, 1} : Multiset ℕ).count a = 0 :=
      Multiset.count_eq_zero.mpr (by simp [ha])
    change Even (({1, 1} : Multiset ℕ).count a)
    rw [hcount]
    exact Even.zero

/-- An **orthogonal partition** of `k` is a partition of `k` in which every even part occurs with
even multiplicity (`conju.tex:55-58`, Definition 3.4). -/
def IsOrthogonalPartition {k : ℕ} (p : Nat.Partition k) : Prop :=
  ∀ a : ℕ, Even a → Even (p.parts.count a)

theorem isOrthogonalPartition_def {k : ℕ} (p : Nat.Partition k) :
    IsOrthogonalPartition p = ∀ a : ℕ, Even a → Even (p.parts.count a) := by
  rfl

@[simp]
theorem isOrthogonalPartition_iff {k : ℕ} (p : Nat.Partition k) :
    IsOrthogonalPartition p ↔ ∀ a : ℕ, Even a → Even (p.parts.count a) := by
  rfl

/-- The partition `1 + 1 = 2` is an orthogonal partition of `2`. -/
theorem isOrthogonalPartition_two_ones :
    ∃ p : Nat.Partition 2, IsOrthogonalPartition p := by
  refine ⟨⟨{1, 1}, by decide, by decide⟩, fun a ha ↦ ?_⟩
  have hne : a ≠ 1 := by
    rintro rfl
    exact Nat.not_even_one ha
  have hcount : ({1, 1} : Multiset ℕ).count a = 0 :=
    Multiset.count_eq_zero.mpr (by simp [hne])
  change Even (({1, 1} : Multiset ℕ).count a)
  rw [hcount]
  exact Even.zero

end SectionThreeDefinitions

end Papers.arxiv_2303_01133
