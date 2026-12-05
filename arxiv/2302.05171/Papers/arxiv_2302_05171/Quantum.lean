module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Bez, "The Coxeter symmetries of
   high-level general sequential computation in the invertible-digital and quantum domains",
   arXiv:2302.05171, https://arxiv.org/abs/2302.05171. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RepresentationTheory.Basic
public import Papers.arxiv_2302_05171.Defs
public import Papers.arxiv_2302_05171.NStep
public import Papers.arxiv_2302_05171.TwoStep

import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Quantum Sequential Processing and Unitary Representations

This module formalizes Section 6 of H. E. Bez (`arXiv:2302.05171`, `main.tex`, ):

* Canonical identification between the tensor-product qubit space `⨂^{p} ℂ²` (`QubitTensorSpace p`)
  and the computational-basis Hilbert space `Cslib.Quantum.Qubits p` (`qubitTensorEquiv`).
* The faithful unitary permutation representation `ψ ↦ U_ψ` of `G(𝔹^p)` into both
  `Cslib.Quantum.Gate p = Matrix.unitaryGroup (BitString p) ℂ` (`permUnitaryHom`) and
  `unitary (Cslib.Quantum.Qubits p →L[ℂ] Cslib.Quantum.Qubits p)` (`permUnitaryOpHom`), built
  directly on `Cslib.Quantum.Gate.ofPerm` and `Cslib.Quantum.unitaryEquiv`.
* Explicit basis actions of `U_φ`, `U_γ`, `U_{γ ∘ φ}`, …, `U_{γ ∘ (φ ∘ γ)}` on
  `|x⟩|y⟩|z⟩` (`main.tex:594–602`), the quantum evaluation formula
  `U_{γ ∘ φ} |x⟩|0⟩|0⟩ = |x⟩|f(x)⟩|g(f(x))⟩` (`main.tex:611`), measurement certainty
  (`measureProb_twoStep_output`), the composition identity `U_{γ ∘ φ} = U_γ U_φ` (`main.tex:620`),
  and the main Section 6 **Proposition** (`main.tex:625–627`) that `ψ ↦ U_ψ` is a (faithful)
  unitary representation of `G_{2s}` in the unitary group of `⨂^{n + m + k} ℂ²`.
* The `n`-step quantum generalization (`main.tex:629`): faithful unitary representation of `G_{ns}`,
  quantum evaluation of `fₙ ∘ ⋯ ∘ f₁(x)`, and induced unitary representation of the Coxeter group
  `(nStepCoxeterMatrix n).Group` (which is non-faithful for all `n ≥ 3`).

## Main definitions

* `Papers.arxiv_2302_05171.QubitTensorSpace`, `Papers.arxiv_2302_05171.qubitTensorEquiv`:
  literal `p`-fold tensor product `⨂^{p} ℂ²` and its equivalence with `Cslib.Quantum.Qubits p`.
* `Papers.arxiv_2302_05171.ket3`: 3-register computational basis ket `|x⟩|y⟩|z⟩`.
* `Papers.arxiv_2302_05171.permUnitaryHom`, `Papers.arxiv_2302_05171.permUnitaryOpHom`:
  unitary representations of `Equiv.Perm (BitString p)`.
* `Papers.arxiv_2302_05171.twoStepUnitaryRep`, `Papers.arxiv_2302_05171.twoStepUnitaryOpRep`,
  `Papers.arxiv_2302_05171.twoStepLinearRep`, `Papers.arxiv_2302_05171.twoStepTensorLinearRep`:
  unitary representations of `G_{2s}` (Section 6 Proposition).
* `Papers.arxiv_2302_05171.dihedralFourUnitaryRep`: induced unitary representation of `D₈`.
* `Papers.arxiv_2302_05171.nStepUnitaryRep`, `Papers.arxiv_2302_05171.nStepCoxeterUnitaryRep`:
  `n`-step quantum unitary representations.
-/

public section

namespace Papers.arxiv_2302_05171

open Cslib Cslib.Quantum

/-! ### Tensor-product qubit space `⨂^{p} ℂ²` and computational basis -/

/-- The `p`-fold tensor-product qubit space `⨂^{p} ℂ²` (`main.tex`, Section 6). -/
abbrev QubitTensorSpace (p : ℕ) : Type :=
  PiTensorProduct ℂ (fun _ : Fin p ↦ EuclideanSpace ℂ Bool)

/-- Canonical `ℂ`-linear equivalence between the literal `p`-fold tensor product
`⨂^{p} ℂ²` and `Cslib.Quantum.Qubits p = EuclideanSpace ℂ (BitString p)`, identifying each pure
product ket `⨂ᵢ |xᵢ⟩` with `Cslib.Quantum.ket x`. -/
noncomputable def qubitTensorEquiv (p : ℕ) : QubitTensorSpace p ≃ₗ[ℂ] Qubits p :=
  (Basis.piTensorProduct (fun _ : Fin p ↦ (EuclideanSpace.basisFun Bool ℂ).toBasis)).equiv
    (EuclideanSpace.basisFun (BitString p) ℂ).toBasis (Equiv.refl (BitString p))

/-- `qubitTensorEquiv p` maps the pure tensor product `⨂ᵢ |xᵢ⟩` to `Cslib.Quantum.ket x`. -/
@[simp]
theorem qubitTensorEquiv_tprod_ket (p : ℕ) (x : BitString p) :
    qubitTensorEquiv p (PiTensorProduct.tprod ℂ (fun i : Fin p ↦ ket (x i))) = ket x := by
  have hsingle : ∀ (b : Bool), (EuclideanSpace.basisFun Bool ℂ).toBasis b = ket b := by
    intro b
    ext c
    simp [EuclideanSpace.basisFun_apply, ket]
  have hbasis : (EuclideanSpace.basisFun (BitString p) ℂ).toBasis x = ket x := by
    ext v
    simp [EuclideanSpace.basisFun_apply, ket]
  have hlhs :
      Basis.piTensorProduct (fun _ : Fin p ↦ (EuclideanSpace.basisFun Bool ℂ).toBasis) x =
        PiTensorProduct.tprod ℂ (fun i : Fin p ↦ ket (x i)) := by
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext i
    exact hsingle (x i)
  rw [← hlhs, qubitTensorEquiv, Module.Basis.equiv_apply, Equiv.refl_apply, hbasis]

/-- The 3-register computational basis ket `|x⟩|y⟩|z⟩ ∈ ℂ^{2^{n + m + k}}` (`main.tex:588`). -/
noncomputable def ket3 {n m k : ℕ} (x : BitString n) (y : BitString m) (z : BitString k) :
    Qubits (n + m + k) :=
  ket (concat3 x y z)

/-! ### Unitary permutation representation of `G(𝔹^p)` -/

/-- `Cslib.Quantum.Gate.ofPerm` is a multiplicative homomorphism `G(𝔹^p) →* Gate p`
(sending `ψ ↦ U_ψ` with `U_ψ |v⟩ = |ψ(v)⟩`). -/
noncomputable def permUnitaryHom (p : ℕ) : Equiv.Perm (BitString p) →* Gate p where
  toFun := Gate.ofPerm
  map_one' := by
    apply Subtype.ext
    ext y x
    simp only [Submonoid.coe_one, Gate.ofPerm_apply, Equiv.Perm.one_apply, Matrix.one_apply]
    by_cases h : y = x <;> simp [h]
  map_mul' σ τ := by
    apply Subtype.ext
    ext z x
    change (Gate.ofPerm (σ * τ) : Matrix (BitString p) (BitString p) ℂ) z x =
      ((Gate.ofPerm σ : Matrix (BitString p) (BitString p) ℂ) *
        (Gate.ofPerm τ : Matrix (BitString p) (BitString p) ℂ)) z x
    rw [Gate.ofPerm_apply, Matrix.mul_apply]
    simp only [Gate.ofPerm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Equiv.Perm.mul_apply]
    by_cases h : z = σ (τ x) <;> simp [h]

@[simp]
theorem permUnitaryHom_apply (p : ℕ) (ψ : Equiv.Perm (BitString p)) :
    permUnitaryHom p ψ = Gate.ofPerm ψ := by
  rfl

/-- Applying the unitary operator `U_ψ` to a computational basis ket `|v⟩` yields `|ψ(v)⟩`. -/
theorem unitaryEquiv_permUnitaryHom_ket (p : ℕ) (ψ : Equiv.Perm (BitString p)) (v : BitString p) :
    unitaryEquiv (permUnitaryHom p ψ) (ket v) = ket (ψ v) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, permUnitaryHom_apply, ket_apply]
  simp only [Gate.ofPerm_apply, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- The permutation representation `permUnitaryHom p : G(𝔹^p) →* Gate p` is faithful. -/
theorem permUnitaryHom_injective (p : ℕ) : Function.Injective (permUnitaryHom p) := by
  intro σ τ h
  ext1 v
  have hket : ket (σ v) = ket (τ v) := by
    rw [← unitaryEquiv_permUnitaryHom_ket p σ v, ← unitaryEquiv_permUnitaryHom_ket p τ v, h]
  have hval := congrArg (fun ψ : Qubits p ↦ ψ.ofLp (σ v)) hket
  simp only [ket_apply, ↓reduceIte] at hval
  by_contra hne
  simp only [hne, ↓reduceIte] at hval
  exact one_ne_zero hval

/-- Unitary representation of `G(𝔹^p)` directly into the operator unitary group
`unitary (Qubits p →L[ℂ] Qubits p)`. -/
noncomputable def permUnitaryOpHom (p : ℕ) :
    Equiv.Perm (BitString p) →* unitary (Qubits p →L[ℂ] Qubits p) where
  toFun ψ := Unitary.linearIsometryEquiv.symm (unitaryEquiv (permUnitaryHom p ψ))
  map_one' := by
    apply Unitary.linearIsometryEquiv.injective
    rw [MulEquiv.apply_symm_apply, MulEquiv.map_one, map_one]
    ext v
    simp
  map_mul' σ τ := by
    apply Unitary.linearIsometryEquiv.injective
    rw [MulEquiv.apply_symm_apply, MulEquiv.map_mul, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, map_mul]
    ext v
    simp [unitaryEquiv_mul]

/-- The operator-valued unitary representation `permUnitaryOpHom p` acts on basis kets as
`U_ψ |v⟩ = |ψ(v)⟩`. -/
@[simp]
theorem permUnitaryOpHom_apply_ket (p : ℕ) (ψ : Equiv.Perm (BitString p)) (v : BitString p) :
    ((permUnitaryOpHom p ψ : Qubits p →L[ℂ] Qubits p) (ket v)) = ket (ψ v) := by
  change (Unitary.linearIsometryEquiv (permUnitaryOpHom p ψ)) (ket v) = ket (ψ v)
  rw [permUnitaryOpHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply,
    unitaryEquiv_permUnitaryHom_ket]

/-- The operator-valued unitary representation `permUnitaryOpHom p` is faithful. -/
theorem permUnitaryOpHom_injective (p : ℕ) : Function.Injective (permUnitaryOpHom p) := by
  intro σ τ h
  ext1 v
  have hket : ket (σ v) = ket (τ v) := by
    rw [← permUnitaryOpHom_apply_ket p σ v, ← permUnitaryOpHom_apply_ket p τ v, h]
  have hval := congrArg (fun ψ : Qubits p ↦ ψ.ofLp (σ v)) hket
  simp only [ket_apply, ↓reduceIte] at hval
  by_contra hne
  simp only [hne, ↓reduceIte] at hval
  exact one_ne_zero hval

/-! ### Section 6.1: Unitary representation of `G_{2s}` (Proposition, `main.tex:625–627`) -/

section TwoStepQuantum

variable {n m k : ℕ} (f : BitString n → BitString m) (g : BitString m → BitString k)

/-- **Section 6 Proposition (`main.tex:625–627`, matrix unitary form)**: the mapping `ψ ↦ U_ψ` is a
unitary representation of `G_{2s}` in `Gate (n + m + k)` (`Matrix.unitaryGroup`). -/
noncomputable def twoStepUnitaryRep : twoStepGroup f g →* Gate (n + m + k) :=
  (permUnitaryHom (n + m + k)).comp (twoStepGroup f g).subtype

/-- **Section 6 Proposition (`main.tex:625–627`, operator unitary form)**: the mapping `ψ ↦ U_ψ`
is a unitary representation of `G_{2s}` in `unitary (Qubits (n + m + k) →L[ℂ] _)`. -/
noncomputable def twoStepUnitaryOpRep :
    twoStepGroup f g →* unitary (Qubits (n + m + k) →L[ℂ] Qubits (n + m + k)) :=
  (permUnitaryOpHom (n + m + k)).comp (twoStepGroup f g).subtype

/-- The linear representation `Representation ℂ G_{2s} (Qubits (n + m + k))` underlying
`twoStepUnitaryOpRep`. -/
noncomputable def twoStepLinearRep :
    Representation ℂ (twoStepGroup f g) (Qubits (n + m + k)) where
  toFun ψ := ((twoStepUnitaryOpRep f g ψ : Qubits (n + m + k) →L[ℂ] Qubits (n + m + k)) :
    Qubits (n + m + k) →ₗ[ℂ] Qubits (n + m + k))
  map_one' := by
    ext v
    simp [twoStepUnitaryOpRep]
  map_mul' ψ₁ ψ₂ := by
    ext v
    simp [twoStepUnitaryOpRep]

/-- The linear representation of `G_{2s}` transported directly onto the literal tensor-product space
`⨂^{n + m + k} ℂ²` (`QubitTensorSpace (n + m + k)`). -/
noncomputable def twoStepTensorLinearRep :
    Representation ℂ (twoStepGroup f g) (QubitTensorSpace (n + m + k)) where
  toFun ψ :=
    (qubitTensorEquiv (n + m + k)).symm.toLinearMap.comp
      ((twoStepLinearRep f g ψ).comp (qubitTensorEquiv (n + m + k)).toLinearMap)
  map_one' := by
    ext v
    simp
  map_mul' ψ₁ ψ₂ := by
    ext v
    simp [LinearMap.comp_apply, map_mul]

/-- The unitary representation `twoStepUnitaryRep f g` of `G_{2s}` is faithful. -/
theorem twoStepUnitaryRep_injective : Function.Injective (twoStepUnitaryRep f g) := by
  exact (permUnitaryHom_injective (n + m + k)).comp Subtype.val_injective

/-- The operator unitary representation `twoStepUnitaryOpRep f g` of `G_{2s}` is faithful. -/
theorem twoStepUnitaryOpRep_injective : Function.Injective (twoStepUnitaryOpRep f g) := by
  exact (permUnitaryOpHom_injective (n + m + k)).comp Subtype.val_injective

/-- Explicit basis action `U_φ |x⟩|y⟩|z⟩ = |x⟩|y ⊕ f(x)⟩|z⟩` (`main.tex:594`). -/
theorem twoStepUnitary_phi_ket3 (x : BitString n) (y : BitString m) (z : BitString k) :
    unitaryEquiv (permUnitaryHom (n + m + k) (phi f k)) (ket3 x y z) =
      ket3 x (y + f x) z := by
  rw [ket3, unitaryEquiv_permUnitaryHom_ket, phi_concat3, ket3]

/-- Explicit basis action `U_γ |x⟩|y⟩|z⟩ = |x⟩|y⟩|z ⊕ g(y)⟩` (`main.tex:596`). -/
theorem twoStepUnitary_gamma_ket3 (x : BitString n) (y : BitString m) (z : BitString k) :
    unitaryEquiv (permUnitaryHom (n + m + k) (gamma n g)) (ket3 x y z) =
      ket3 x y (z + g y) := by
  rw [ket3, unitaryEquiv_permUnitaryHom_ket, gamma_concat3, ket3]

/-- Explicit basis action
`U_{γ ∘ φ} |x⟩|y⟩|z⟩ = |x⟩|y ⊕ f(x)⟩|z ⊕ g(y ⊕ f(x))⟩` (`main.tex:598`). -/
theorem twoStepUnitary_gamma_mul_phi_ket3 (x : BitString n) (y : BitString m) (z : BitString k) :
    unitaryEquiv (permUnitaryHom (n + m + k) (gamma n g * phi f k)) (ket3 x y z) =
      ket3 x (y + f x) (z + g (y + f x)) := by
  rw [ket3, unitaryEquiv_permUnitaryHom_ket, gamma_mul_phi_concat3, ket3]

/-- Explicit basis action of `U_{γ ∘ (φ ∘ γ)}` (`main.tex:602`). -/
theorem twoStepUnitary_gamma_mul_phi_mul_gamma_ket3
    (x : BitString n) (y : BitString m) (z : BitString k) :
    unitaryEquiv (permUnitaryHom (n + m + k) (gamma n g * (phi f k * gamma n g))) (ket3 x y z) =
      ket3 x (y + f x) ((z + g y) + g (y + f x)) := by
  rw [ket3, unitaryEquiv_permUnitaryHom_ket, gamma_mul_phi_mul_gamma_concat3, ket3]

/-- **Quantum implementation of `g(f(x))` (`main.tex:611`)**:
`U_{γ ∘ φ} |x⟩|0⟩|0⟩ = |x⟩|f(x)⟩|g(f(x))⟩`. -/
theorem twoStepUnitary_gamma_mul_phi_zero_ket3 (x : BitString n) :
    unitaryEquiv (permUnitaryHom (n + m + k) (gamma n g * phi f k)) (ket3 x 0 0) =
      ket3 x (f x) (g (f x)) := by
  rw [twoStepUnitary_gamma_mul_phi_ket3, zero_add, zero_add]

/-- Measuring the output state `U_{γ ∘ φ} |x⟩|0⟩|0⟩` in the computational basis yields
`(x, f(x), g(f(x)))` with probability `1` (`main.tex:614`). -/
theorem measureProb_twoStep_output (x : BitString n) :
    measureProb
        (unitaryEquiv (permUnitaryHom (n + m + k) (gamma n g * phi f k)) (ket3 x 0 0))
        {concat3 x (f x) (g (f x))} = 1 := by
  rw [twoStepUnitary_gamma_mul_phi_zero_ket3, ket3, measureProb_ket]
  simp

/-- **Composition identity (`main.tex:620`)**: `U_{γ ∘ φ} = U_γ U_φ`. -/
theorem twoStepUnitary_gamma_mul_phi_eq :
    permUnitaryHom (n + m + k) (gamma n g * phi f k) =
      permUnitaryHom (n + m + k) (gamma n g) * permUnitaryHom (n + m + k) (phi f k) :=
  map_mul (permUnitaryHom (n + m + k)) (gamma n g) (phi f k)

/-- Induced unitary representation of the dihedral group `D₈` (`DihedralGroup 4`) in
`Gate (n + m + k)` (`main.tex`, Section 1 & Section 6). -/
noncomputable def dihedralFourUnitaryRep : DihedralGroup 4 →* Gate (n + m + k) :=
  (twoStepUnitaryRep f g).comp (dihedralFourToTwoStep f g)

/-- The induced unitary representation of `D₈` is faithful if and only if
`IsNonDegenerateTwoStep f g`. -/
theorem dihedralFourUnitaryRep_injective_iff :
    Function.Injective (dihedralFourUnitaryRep f g) ↔ IsNonDegenerateTwoStep f g := by
  rw [← dihedralFourToTwoStep_injective_iff f g]
  constructor
  · intro hinj a b hab
    exact hinj (by simp [dihedralFourUnitaryRep, hab])
  · intro hinj
    exact (twoStepUnitaryRep_injective f g).comp hinj

end TwoStepQuantum

/-! ### Section 6 (`main.tex:629`): `n`-step quantum generalization -/

section NStepQuantum

variable {n : ℕ} {d : Fin (n + 1) → ℕ}
variable (F : (i : Fin n) → BitString (d i.castSucc) → BitString (d i.succ))

/-- Transporting `nStepGroup F` into `G(𝔹^{∑ d_j})` via `nStepStateEquiv d`. -/
def nStepGroupToBitStringPerm :
    nStepGroup F →* Equiv.Perm (BitString (∑ j : Fin (n + 1), d j)) where
  toFun σ := Equiv.permCongr (nStepStateEquiv d) σ.1
  map_one' := by
    ext1 v
    simp [Equiv.permCongr_apply]
  map_mul' σ τ := by
    ext1 v
    simp [Equiv.permCongr_apply]

/-- **Section 6 (`main.tex:629`), `n`-step unitary representation**: the mapping `ψ ↦ U_ψ` is a
unitary representation of `G_{ns}` in `Gate (∑ j, d j)`. -/
noncomputable def nStepUnitaryRep : nStepGroup F →* Gate (∑ j : Fin (n + 1), d j) :=
  (permUnitaryHom (∑ j : Fin (n + 1), d j)).comp (nStepGroupToBitStringPerm F)

/-- The unitary representation `nStepUnitaryRep F` of `G_{ns}` is faithful. -/
theorem nStepUnitaryRep_injective : Function.Injective (nStepUnitaryRep F) := by
  have hto : Function.Injective (nStepGroupToBitStringPerm F) :=
    (Equiv.permCongr (nStepStateEquiv d)).injective.comp Subtype.val_injective
  exact (permUnitaryHom_injective _).comp hto

/-- `n`-step quantum computation of `(fₙ ∘ ⋯ ∘ f₁)(x)` on the initial basis ket `|x, 0, …, 0⟩`. -/
theorem nStepUnitary_fullProd_init_ket (x : BitString (d 0)) :
    unitaryEquiv
        (permUnitaryHom (∑ j : Fin (n + 1), d j)
          (Equiv.permCongr (nStepStateEquiv d) (nStepFullProd F)))
        (ket (nStepStateEquiv d (nStepInitState x))) =
      ket (nStepStateEquiv d (fun j : Fin (n + 1) ↦
        nStepSeqValue F x j.val (Nat.le_of_lt_succ j.isLt))) := by
  rw [unitaryEquiv_permUnitaryHom_ket]
  congr 1
  change (nStepStateEquiv d) (nStepFullProd F ((nStepStateEquiv d).symm
      (nStepStateEquiv d (nStepInitState x)))) = _
  rw [(nStepStateEquiv d).symm_apply_apply]
  congr 1
  funext j
  exact nStepFullProd_initState F x j

/-- Induced unitary representation of the Coxeter group `(nStepCoxeterMatrix n).Group` in
`Gate (∑ j, d j)`. -/
noncomputable def nStepCoxeterUnitaryRep :
    (nStepCoxeterMatrix n).Group →* Gate (∑ j : Fin (n + 1), d j) :=
  (nStepUnitaryRep F).comp (nStepCoxeterToGroup F)

/-- For every `n ≥ 3`, the induced unitary representation of the infinite Coxeter group
`(nStepCoxeterMatrix n).Group` into the finite-image subgroup `nStepUnitaryRep F` is never
faithful. -/
theorem not_injective_nStepCoxeterUnitaryRep (hn : 3 ≤ n) :
    ¬ Function.Injective (nStepCoxeterUnitaryRep F) := by
  intro hinj
  exact not_injective_nStepCoxeterToGroup hn F (fun a b hab ↦ hinj (by
    simp [nStepCoxeterUnitaryRep, hab]))

end NStepQuantum

end Papers.arxiv_2302_05171
