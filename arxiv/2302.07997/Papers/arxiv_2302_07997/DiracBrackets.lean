module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.PhaseSpaceAndBrackets

/-!
# Primary Constraints, Constraint Matrix, and Dirac Brackets (`eq19`–`eq30`)

This module formalizes the primary constraints (`eq19`), computes the non-involutive bracket sector
`Λ_{(3)}, Λ^{(4)}` (`eq20`), constructs the constraint matrix `Δ` and its inverse `Δ⁻¹`
(`eq22`–`eq24`), defines the generalized (Dirac) bracket `diracBracketGrad` (`eq21`), proves that
`Λ_{(3)}` and `Λ^{(4)}` decouple strongly under `diracBracketGrad`, and establishes the Dirac
bracket algebra (`eq25`–`eq30`).

## Main declarations

- `Papers.arxiv_2302_07997.omega0Field`–`omega4Field`, `gradOmega0`–`gradOmega4`: primary
  constraints (`eq19`) and their variational gradients.
- `Papers.arxiv_2302_07997.poissonBracket_omega3_omega4`: non-involutive primary constraint
  bracket (`eq20`).
- `Papers.arxiv_2302_07997.deltaSymOp`, `deltaSymOpInv`, `diracBracketGrad`: constraint matrix,
  its inverse (`eq22`–`eq24`), and generalized (Dirac) bracket (`eq21`).
- `Papers.arxiv_2302_07997.diracBracket_K_Pi`, `diracBracket_h_pi`, `diracBracket_h0_pi0`,
  `diracBracket_h00_pi00`, `diracBracket_upsilon_lam`, `diracBracket_h_lam`: Dirac brackets
  (`eq25`–`eq30`).

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 125–160):
- `\label{eq19}`–`\label{eq20}`: `omega0Field`–`omega4Field`, `poissonBracket_omega3_omega4`.
- `\label{eq21}`–`\label{eq24}`: `deltaSymOp`, `deltaSymOpInv`, `diracBracketGrad`.
- `\label{eq25}`–`\label{eq30}`: `diracBracket_K_Pi`, `diracBracket_h_pi`, `diracBracket_h0_pi0`,
  `diracBracket_h00_pi00`, `diracBracket_upsilon_lam`, `diracBracket_h_lam`.

## Formalization Notes

None. (`eq21` writes `d^2 y d^2 z` and `eq24` writes `\delta^2(y-z)` as typographical slips for
3D spatial integrals and `δ^3(y-z)`; the formalization integrates over `Space3`.)
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Primary Constraints (`eq19`) and Non-Involutive Sector (`eq20`) -/

/-- Primary tracelessness constraint field `Ω_{(0)} = Π_i^i = tr Π` (`eq19`). -/
def omega0Field (z : PhaseSpace) : 𝓢(Space3, ℝ) := z.2.k.trace
/-- Primary constraint field `Ω_{(1)} = π^{00}` (`eq19`). -/
def omega1Field (z : PhaseSpace) : 𝓢(Space3, ℝ) := z.2.h00
/-- Primary constraint field `Ω_{(2)}^{0i} = π^{0i}` (`eq19`). -/
def omega2Field (z : PhaseSpace) (i : Fin 3) : 𝓢(Space3, ℝ) := z.2.h0 i
/-- Primary non-involutive constraint field `Λ_{(3)}^{ij} = Ω_{(3)}^{ij} = -2 π^{ij} + λ^{ij}`
(`eq19`). -/
def omega3Field (z : PhaseSpace) : SymTensor3Field := (-2 : ℝ) • z.2.h + z.1.lam
/-- Primary non-involutive constraint field `Λ^{(4)}_{ij} = Ω^{(4)}_{ij} = Υ_{ij}` (`eq19`). -/
def omega4Field (z : PhaseSpace) : SymTensor3Field := z.2.lam

lemma omega0Field_def (z : PhaseSpace) : omega0Field z = z.2.k.trace := by rfl
lemma omega1Field_def (z : PhaseSpace) : omega1Field z = z.2.h00 := by rfl
lemma omega2Field_def (z : PhaseSpace) (i : Fin 3) : omega2Field z i = z.2.h0 i := by rfl
lemma omega3Field_def (z : PhaseSpace) :
    omega3Field z = (-2 : ℝ) • z.2.h + z.1.lam := by rfl
lemma omega4Field_def (z : PhaseSpace) : omega4Field z = z.2.lam := by rfl

@[simp] theorem omega0Field_apply (z : PhaseSpace) : omega0Field z = z.2.k.trace := by rfl
@[simp] theorem omega1Field_apply (z : PhaseSpace) : omega1Field z = z.2.h00 := by rfl
@[simp] theorem omega2Field_apply (z : PhaseSpace) (i : Fin 3) :
    omega2Field z i = z.2.h0 i := by rfl
@[simp] theorem omega3Field_entry (z : PhaseSpace) (i j : Fin 3) :
    (omega3Field z).entry i j = (-2 : ℝ) • z.2.h.entry i j + z.1.lam.entry i j := by rfl
@[simp] theorem omega4Field_entry (z : PhaseSpace) (i j : Fin 3) :
    (omega4Field z).entry i j = z.2.lam.entry i j := by rfl

/-- Variational gradient of smeared `Ω_{(0)}[φ]`. -/
def gradOmega0 (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨SymTensor3Field.idSmul φ, 0, 0, 0, 0⟩)
/-- Variational gradient of smeared `Ω_{(1)}[φ]`. -/
def gradOmega1 (φ : 𝓢(Space3, ℝ)) : PhaseSpace := gradPiH00 φ
/-- Variational gradient of smeared `Ω_{(2)}^{0i}[φ]`. -/
def gradOmega2 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace := gradPiH0 i φ
/-- Variational gradient of smeared `Λ_{(3)}^{ij}[φ] = Ω_{(3)}^{ij}[φ]`. -/
def gradOmega3 (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (⟨0, 0, 0, 0, SymTensor3Field.symBasis i j φ⟩,
    ⟨0, (-2 : ℝ) • SymTensor3Field.symBasis i j φ, 0, 0, 0⟩)
/-- Variational gradient of smeared `Λ^{(4)}_{ij}[φ] = Ω^{(4)}_{ij}[φ]`. -/
def gradOmega4 (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace := gradUpsilon i j φ

lemma gradOmega0_def (φ : 𝓢(Space3, ℝ)) :
    gradOmega0 φ = (0, ⟨SymTensor3Field.idSmul φ, 0, 0, 0, 0⟩) := by rfl
lemma gradOmega1_def (φ : 𝓢(Space3, ℝ)) : gradOmega1 φ = gradPiH00 φ := by rfl
lemma gradOmega2_def (i : Fin 3) (φ : 𝓢(Space3, ℝ)) : gradOmega2 i φ = gradPiH0 i φ := by rfl
lemma gradOmega3_def (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradOmega3 i j φ = (⟨0, 0, 0, 0, SymTensor3Field.symBasis i j φ⟩,
      ⟨0, (-2 : ℝ) • SymTensor3Field.symBasis i j φ, 0, 0, 0⟩) := by rfl
lemma gradOmega4_def (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradOmega4 i j φ = gradUpsilon i j φ := by rfl

theorem evalGrad_gradOmega0 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega0 φ) z = l2Inner3 φ (omega0Field z) := by
  simp [evalGrad_def, gradOmega0_def, l2InnerFieldConfig3_def, l2InnerSym3_idSmul_left]

theorem evalGrad_gradOmega1 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega1 φ) z = l2Inner3 φ (omega1Field z) := by
  simp [gradOmega1_def]

theorem evalGrad_gradOmega2 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega2 i φ) z = l2Inner3 φ (omega2Field z i) := by
  simp [gradOmega2_def]

theorem evalGrad_gradOmega3 (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega3 i j φ) z = l2Inner3 φ ((omega3Field z).entry i j) := by
  simp only [evalGrad_def, gradOmega3_def, l2InnerFieldConfig3_def, Pi.zero_apply,
    l2InnerSym3_zero_left, l2Inner3_zero_left, Finset.sum_const_zero, zero_add, add_zero,
    l2InnerSym3_smul_left, l2InnerSym3_symBasis_left, omega3Field_entry, l2Inner3_add_right,
    l2Inner3_smul_right]
  ring

theorem evalGrad_gradOmega4 (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega4 i j φ) z = l2Inner3 φ ((omega4Field z).entry i j) := by
  simp [gradOmega4_def]

/-- Non-trivial Poisson bracket `{Ω_{(3)}^{ij}(x), Ω^{(4)}_{ab}(y)}` (`eq20`). -/
theorem poissonBracket_omega3_omega4 (i j a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradOmega3 i j φ) (gradOmega4 a b ψ) =
      (1 / 2 : ℝ) * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) +
        (if j = a then 1 else 0) * (if i = b then 1 else 0)) * l2Inner3 φ ψ := by
  simp [poissonBracketGrad_def, gradOmega3_def, gradOmega4_def, gradUpsilon_def,
    l2InnerFieldConfig3_def, l2InnerSym3_symBasis_symBasis]

theorem poissonBracket_omega3_omega3 (i j a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradOmega3 i j φ) (gradOmega3 a b ψ) = 0 := by
  simp [poissonBracketGrad_def, gradOmega3_def, l2InnerFieldConfig3_def]

theorem poissonBracket_omega4_omega4 (i j a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradOmega4 i j φ) (gradOmega4 a b ψ) = 0 := by
  simp [gradOmega4_def, gradUpsilon_def, poissonBracketGrad_p_p]

theorem poissonBracket_omega0_anyP (φ : 𝓢(Space3, ℝ)) (P : FieldConfig3) :
    poissonBracketGrad (gradOmega0 φ) (0, P) = 0 := by
  rw [gradOmega0_def]; exact poissonBracketGrad_p_p _ P

theorem poissonBracket_omega0_omega3 (φ ψ : 𝓢(Space3, ℝ)) (a b : Fin 3) :
    poissonBracketGrad (gradOmega0 φ) (gradOmega3 a b ψ) = 0 := by
  simp [poissonBracketGrad_def, gradOmega0_def, gradOmega3_def, l2InnerFieldConfig3_def]

theorem poissonBracket_omega1_omega3 (φ ψ : 𝓢(Space3, ℝ)) (a b : Fin 3) :
    poissonBracketGrad (gradOmega1 φ) (gradOmega3 a b ψ) = 0 := by
  simp [poissonBracketGrad_def, gradOmega1_def, gradPiH00_def, gradOmega3_def,
    l2InnerFieldConfig3_def]

theorem poissonBracket_omega2_omega3 (i a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradOmega2 i φ) (gradOmega3 a b ψ) = 0 := by
  simp [poissonBracketGrad_def, gradOmega2_def, gradPiH0_def, gradOmega3_def,
    l2InnerFieldConfig3_def]

/-! ### 2. Constraint Matrix (`eq22`–`eq24`) and Generalized Bracket (`eq21`, `eq25`–`eq30`) -/

/-- Constraint bracket matrix operator `Δ = [[0, I], [-I, 0]]` on `(Λ_{(3)}, Λ^{(4)})`
(`eq22`–`eq23`). -/
def deltaSymOp : (SymTensor3Field × SymTensor3Field) →ₗ[ℝ]
    (SymTensor3Field × SymTensor3Field) where
  toFun p := (p.2, -p.1)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp

/-- Inverse constraint matrix operator `Δ⁻¹ = [[0, -I], [I, 0]]` (`eq24`). -/
def deltaSymOpInv : (SymTensor3Field × SymTensor3Field) →ₗ[ℝ]
    (SymTensor3Field × SymTensor3Field) where
  toFun p := (-p.2, p.1)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp

lemma deltaSymOp_def (p : SymTensor3Field × SymTensor3Field) :
    deltaSymOp p = (p.2, -p.1) := by rfl
lemma deltaSymOpInv_def (p : SymTensor3Field × SymTensor3Field) :
    deltaSymOpInv p = (-p.2, p.1) := by rfl

@[simp] theorem deltaSymOp_apply (p : SymTensor3Field × SymTensor3Field) :
    deltaSymOp p = (p.2, -p.1) := by rfl
@[simp] theorem deltaSymOpInv_apply (p : SymTensor3Field × SymTensor3Field) :
    deltaSymOpInv p = (-p.2, p.1) := by rfl

theorem deltaSymOp_comp_inv : deltaSymOp.comp deltaSymOpInv = LinearMap.id := by
  ext p <;> simp
theorem deltaSymOpInv_comp : deltaSymOpInv.comp deltaSymOp = LinearMap.id := by
  ext p <;> simp

theorem deltaSymOp_deltaSymOpInv (p : SymTensor3Field × SymTensor3Field) :
    deltaSymOp (deltaSymOpInv p) = p := by ext <;> simp
theorem deltaSymOpInv_deltaSymOp (p : SymTensor3Field × SymTensor3Field) :
    deltaSymOpInv (deltaSymOp p) = p := by ext <;> simp

theorem deltaSymOp_eq_constraintMatrix (A₁ A₂ B₁ B₂ : SymTensor3Field) :
    l2InnerSym3 A₁ (deltaSymOp (B₁, B₂)).1 + l2InnerSym3 A₂ (deltaSymOp (B₁, B₂)).2 =
      l2InnerSym3 A₁ B₂ - l2InnerSym3 A₂ B₁ := by
  simp [l2InnerSym3_neg_right, sub_eq_add_neg]

/-- Spatial field representing `{F, Λ_{(3)}(x)}` for variational gradient `gF`. -/
def bracketWithLambda3 (gF : PhaseSpace) : SymTensor3Field := (-2 : ℝ) • gF.1.h - gF.2.lam
/-- Spatial field representing `{F, Λ^{(4)}(x)}` for variational gradient `gF`. -/
def bracketWithLambda4 (gF : PhaseSpace) : SymTensor3Field := gF.1.lam

lemma bracketWithLambda3_def (gF : PhaseSpace) :
    bracketWithLambda3 gF = (-2 : ℝ) • gF.1.h - gF.2.lam := by rfl
lemma bracketWithLambda4_def (gF : PhaseSpace) :
    bracketWithLambda4 gF = gF.1.lam := by rfl

theorem poissonBracketGrad_gradOmega3_right (gF : PhaseSpace) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad gF (gradOmega3 i j φ) =
      l2Inner3 φ ((bracketWithLambda3 gF).entry i j) := by
  simp only [poissonBracketGrad_def, gradOmega3_def, l2InnerFieldConfig3_def, Pi.zero_apply,
    l2InnerSym3_zero_right, l2Inner3_zero_right, Finset.sum_const_zero, zero_add, add_zero,
    l2InnerSym3_smul_right, l2InnerSym3_symBasis_right, bracketWithLambda3_def,
    SymTensor3Field.sub_entry, SymTensor3Field.smul_entry, l2Inner3_sub_right,
    l2Inner3_smul_right, l2Inner3_comm _ φ]

theorem poissonBracketGrad_gradOmega4_right (gF : PhaseSpace) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad gF (gradOmega4 i j φ) =
      l2Inner3 φ ((bracketWithLambda4 gF).entry i j) := by
  simp only [poissonBracketGrad_def, gradOmega4_def, gradUpsilon_def, l2InnerFieldConfig3_def,
    FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00,
    FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_right, l2Inner3_zero_right,
    Finset.sum_const_zero, zero_add, add_zero, sub_zero, l2InnerSym3_symBasis_right,
    bracketWithLambda4_def, l2Inner3_comm _ φ]

/-- Generalized (Dirac) bracket `{F, G}^*` (`eq21`) obtained by eliminating `(Λ_{(3)}, Λ^{(4)})`
via `Δ⁻¹`. -/
def diracBracketGrad (gF gG : PhaseSpace) : ℝ :=
  let vG := deltaSymOpInv (-bracketWithLambda3 gG, -bracketWithLambda4 gG)
  poissonBracketGrad gF gG -
    (l2InnerSym3 (bracketWithLambda3 gF) vG.1 + l2InnerSym3 (bracketWithLambda4 gF) vG.2)

lemma diracBracketGrad_def (gF gG : PhaseSpace) :
    diracBracketGrad gF gG =
      poissonBracketGrad gF gG -
        (l2InnerSym3 (bracketWithLambda3 gF)
            (deltaSymOpInv (-bracketWithLambda3 gG, -bracketWithLambda4 gG)).1 +
          l2InnerSym3 (bracketWithLambda4 gF)
            (deltaSymOpInv (-bracketWithLambda3 gG, -bracketWithLambda4 gG)).2) := by rfl

theorem diracBracketGrad_eq (gF gG : PhaseSpace) :
    diracBracketGrad gF gG = poissonBracketGrad gF gG -
      (l2InnerSym3 (bracketWithLambda3 gF) (bracketWithLambda4 gG) -
        l2InnerSym3 (bracketWithLambda4 gF) (bracketWithLambda3 gG)) := by
  simp only [diracBracketGrad_def, deltaSymOpInv_apply, neg_neg, l2InnerSym3_neg_right,
    sub_eq_add_neg]

theorem diracBracketGrad_antisymm (gF gG : PhaseSpace) :
    diracBracketGrad gG gF = -diracBracketGrad gF gG := by
  simp only [diracBracketGrad_eq, poissonBracketGrad_antisymm gF gG,
    l2InnerSym3_comm (bracketWithLambda4 gG), l2InnerSym3_comm (bracketWithLambda3 gG)]
  ring

@[simp] theorem diracBracketGrad_self (gF : PhaseSpace) : diracBracketGrad gF gF = 0 := by
  simp [diracBracketGrad_eq, l2InnerSym3_comm]

@[simp] theorem diracBracketGrad_zero_left (gG : PhaseSpace) :
    diracBracketGrad 0 gG = 0 := by
  simp [diracBracketGrad_eq, bracketWithLambda3_def, bracketWithLambda4_def]

@[simp] theorem diracBracketGrad_zero_right (gF : PhaseSpace) :
    diracBracketGrad gF 0 = 0 := by
  simp [diracBracketGrad_eq, bracketWithLambda3_def, bracketWithLambda4_def]

private lemma bracketWithLambda3_add (gF₁ gF₂ : PhaseSpace) :
    bracketWithLambda3 (gF₁ + gF₂) = bracketWithLambda3 gF₁ + bracketWithLambda3 gF₂ := by
  simp only [bracketWithLambda3_def, Prod.fst_add, Prod.snd_add, FieldConfig3.add_h,
    FieldConfig3.add_lam, smul_add]
  abel

private lemma bracketWithLambda4_add (gF₁ gF₂ : PhaseSpace) :
    bracketWithLambda4 (gF₁ + gF₂) = bracketWithLambda4 gF₁ + bracketWithLambda4 gF₂ := by
  simp [bracketWithLambda4_def]

private lemma bracketWithLambda3_smul (c : ℝ) (gF : PhaseSpace) :
    bracketWithLambda3 (c • gF) = c • bracketWithLambda3 gF := by
  simp only [bracketWithLambda3_def, Prod.smul_fst, Prod.smul_snd, FieldConfig3.smul_h,
    FieldConfig3.smul_lam, smul_sub, smul_comm c (-2 : ℝ)]

private lemma bracketWithLambda4_smul (c : ℝ) (gF : PhaseSpace) :
    bracketWithLambda4 (c • gF) = c • bracketWithLambda4 gF := by
  simp [bracketWithLambda4_def]

theorem diracBracketGrad_add_left (gF₁ gF₂ gG : PhaseSpace) :
    diracBracketGrad (gF₁ + gF₂) gG = diracBracketGrad gF₁ gG + diracBracketGrad gF₂ gG := by
  simp only [diracBracketGrad_eq, poissonBracketGrad_add_left, bracketWithLambda3_add,
    bracketWithLambda4_add, l2InnerSym3_add_left]
  ring

theorem diracBracketGrad_add_right (gF gG₁ gG₂ : PhaseSpace) :
    diracBracketGrad gF (gG₁ + gG₂) = diracBracketGrad gF gG₁ + diracBracketGrad gF gG₂ := by
  rw [diracBracketGrad_antisymm, diracBracketGrad_add_left, diracBracketGrad_antisymm gF gG₁,
    diracBracketGrad_antisymm gF gG₂]
  ring

theorem diracBracketGrad_smul_left (c : ℝ) (gF gG : PhaseSpace) :
    diracBracketGrad (c • gF) gG = c * diracBracketGrad gF gG := by
  simp only [diracBracketGrad_eq, poissonBracketGrad_smul_left, bracketWithLambda3_smul,
    bracketWithLambda4_smul, l2InnerSym3_smul_left]
  ring

theorem diracBracketGrad_smul_right (c : ℝ) (gF gG : PhaseSpace) :
    diracBracketGrad gF (c • gG) = c * diracBracketGrad gF gG := by
  rw [diracBracketGrad_antisymm, diracBracketGrad_smul_left, diracBracketGrad_antisymm gF gG]
  ring

theorem diracBracketGrad_neg_left (gF gG : PhaseSpace) :
    diracBracketGrad (-gF) gG = -diracBracketGrad gF gG := by
  rw [← neg_one_smul ℝ gF, diracBracketGrad_smul_left]; ring

theorem diracBracketGrad_neg_right (gF gG : PhaseSpace) :
    diracBracketGrad gF (-gG) = -diracBracketGrad gF gG := by
  rw [← neg_one_smul ℝ gG, diracBracketGrad_smul_right]; ring

theorem diracBracketGrad_sub_left (gF₁ gF₂ gG : PhaseSpace) :
    diracBracketGrad (gF₁ - gF₂) gG = diracBracketGrad gF₁ gG - diracBracketGrad gF₂ gG := by
  simp only [sub_eq_add_neg, diracBracketGrad_add_left, diracBracketGrad_neg_left]

theorem diracBracketGrad_sub_right (gF gG₁ gG₂ : PhaseSpace) :
    diracBracketGrad gF (gG₁ - gG₂) = diracBracketGrad gF gG₁ - diracBracketGrad gF gG₂ := by
  simp only [sub_eq_add_neg, diracBracketGrad_add_right, diracBracketGrad_neg_right]

@[simp] theorem diracBracketGrad_omega3_right (gF : PhaseSpace) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    diracBracketGrad gF (gradOmega3 i j φ) = 0 := by
  rw [diracBracketGrad_eq, poissonBracketGrad_gradOmega3_right]
  have hb3 : bracketWithLambda3 (gradOmega3 i j φ) = 0 := by
    simp [bracketWithLambda3_def, gradOmega3_def]
  have hb4 : bracketWithLambda4 (gradOmega3 i j φ) = SymTensor3Field.symBasis i j φ := by
    simp [bracketWithLambda4_def, gradOmega3_def]
  rw [hb3, hb4, l2InnerSym3_zero_right, l2InnerSym3_symBasis_right, l2Inner3_comm, sub_zero,
    sub_self]

@[simp] theorem diracBracketGrad_omega4_right (gF : PhaseSpace) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    diracBracketGrad gF (gradOmega4 i j φ) = 0 := by
  rw [diracBracketGrad_eq, poissonBracketGrad_gradOmega4_right]
  have hb3 : bracketWithLambda3 (gradOmega4 i j φ) = -SymTensor3Field.symBasis i j φ := by
    simp [bracketWithLambda3_def, gradOmega4_def, gradUpsilon_def]
  have hb4 : bracketWithLambda4 (gradOmega4 i j φ) = 0 := by
    simp [bracketWithLambda4_def, gradOmega4_def, gradUpsilon_def]
  rw [hb3, hb4, l2InnerSym3_zero_right, zero_sub, l2InnerSym3_neg_right, sub_neg_eq_add,
    l2InnerSym3_symBasis_right, add_neg_eq_zero]
  exact l2Inner3_comm _ _

@[simp] theorem diracBracketGrad_omega3_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    diracBracketGrad (gradOmega3 i j φ) gG = 0 := by
  rw [diracBracketGrad_antisymm, diracBracketGrad_omega3_right, neg_zero]

@[simp] theorem diracBracketGrad_omega4_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    diracBracketGrad (gradOmega4 i j φ) gG = 0 := by
  rw [diracBracketGrad_antisymm, diracBracketGrad_omega4_right, neg_zero]

@[simp] theorem diracBracketGrad_upsilon_right (gF : PhaseSpace) (i j : Fin 3)
    (φ : 𝓢(Space3, ℝ)) : diracBracketGrad gF (gradUpsilon i j φ) = 0 :=
  diracBracketGrad_omega4_right gF i j φ

@[simp] theorem diracBracketGrad_upsilon_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ))
    (gG : PhaseSpace) : diracBracketGrad (gradUpsilon i j φ) gG = 0 :=
  diracBracketGrad_omega4_left i j φ gG

theorem diracBracketGrad_lam_right (gF : PhaseSpace) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    diracBracketGrad gF (gradLam i j φ) = 2 * l2Inner3 φ (gF.1.h.entry i j) := by
  rw [diracBracketGrad_eq]
  have hp : poissonBracketGrad gF (gradLam i j φ) = -l2Inner3 φ (gF.2.lam.entry i j) := by
    simp [poissonBracketGrad_def, gradLam_def, l2InnerFieldConfig3_def,
      l2InnerSym3_symBasis_right, l2Inner3_comm _ φ]
  have hb3 : bracketWithLambda3 (gradLam i j φ) = 0 := by
    simp [bracketWithLambda3_def, gradLam_def]
  have hb4 : bracketWithLambda4 (gradLam i j φ) = SymTensor3Field.symBasis i j φ := by
    simp [bracketWithLambda4_def, gradLam_def]
  rw [hp, hb3, hb4, l2InnerSym3_zero_right, sub_zero, l2InnerSym3_symBasis_right,
    bracketWithLambda3_def, SymTensor3Field.sub_entry, SymTensor3Field.smul_entry,
    l2Inner3_sub_left, l2Inner3_smul_left, l2Inner3_comm _ φ, l2Inner3_comm _ φ]
  ring

theorem diracBracketGrad_lam_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    diracBracketGrad (gradLam i j φ) gG = -2 * l2Inner3 φ (gG.1.h.entry i j) := by
  rw [diracBracketGrad_antisymm, diracBracketGrad_lam_right]; ring

theorem diracBracketGrad_eq_poisson_of_no_lam {gF gG : PhaseSpace}
    (hF : gF.1.lam = 0) (hG : gG.1.lam = 0) :
    diracBracketGrad gF gG = poissonBracketGrad gF gG := by
  simp [diracBracketGrad_eq, bracketWithLambda4_def, hF, hG]

/-- Generalized bracket `{K_{ij}(x), Π^{kl}(x')}^*` (`eq25`). -/
theorem diracBracket_K_Pi (i j k l : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradK i j φ) (gradPiK k l ψ) =
      (1 / 2 : ℝ) * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) * l2Inner3 φ ψ := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradK_def]) (by simp [gradPiK_def]),
    poissonBracket_K_Pi]
  congr 2; ring_nf

/-- Generalized bracket `{h_{ij}(x), π^{kl}(x')}^*` (`eq26`). -/
theorem diracBracket_h_pi (i j k l : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradH i j φ) (gradPiH k l ψ) =
      (1 / 2 : ℝ) * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) * l2Inner3 φ ψ := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradH_def]) (by simp [gradPiH_def]),
    poissonBracket_h_pi]
  congr 2; ring_nf

/-- Generalized bracket `{h_{0i}(x), π^{0k}(x')}^*` (`eq27`). -/
theorem diracBracket_h0_pi0 (i k : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradH0 i φ) (gradPiH0 k ψ) =
      (if i = k then (1 : ℝ) else 0) * l2Inner3 φ ψ := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradH0_def]) (by simp [gradPiH0_def]),
    poissonBracket_h0_pi0]

/-- Generalized bracket `{h_{00}(x), π^{00}(x')}^*` (`eq28`). -/
theorem diracBracket_h00_pi00 (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradH00 φ) (gradPiH00 ψ) = l2Inner3 φ ψ := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradH00_def]) (by simp [gradPiH00_def]),
    poissonBracket_h00_pi00]

/-- Generalized bracket `{Υ_{ij}(x), λ^{kl}(x')}^* = 0` (`eq29`). -/
theorem diracBracket_upsilon_lam (i j k l : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradUpsilon i j φ) (gradLam k l ψ) = 0 :=
  diracBracketGrad_upsilon_left i j φ _

/-- Generalized bracket `{h_{ij}(x), λ^{kl}(x')}^* = (δ_i^k δ_j^l + δ_i^l δ_j^k) δ^3(x - x')`
(`eq30`). -/
theorem diracBracket_h_lam (i j k l : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradH i j φ) (gradLam k l ψ) =
      ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) * l2Inner3 φ ψ := by
  rw [diracBracketGrad_lam_right, gradH_def]
  have hsub : (SymTensor3Field.symBasis i j φ).entry k l =
      ((1 / 2 : ℝ) * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0))) • φ := by
    simp only [SymTensor3Field.symBasis_entry, eq_comm (a := i) (b := k),
      eq_comm (a := j) (b := l), eq_comm (a := j) (b := k), eq_comm (a := i) (b := l)]
    congr 1; ring
  change 2 * l2Inner3 ψ ((SymTensor3Field.symBasis i j φ).entry k l) = _
  rw [hsub, l2Inner3_smul_right, l2Inner3_comm ψ φ]
  ring

@[simp] theorem diracBracket_K_lam (i j k l : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradK i j φ) (gradLam k l ψ) = 0 := by
  simp [diracBracketGrad_lam_right, gradK_def]

@[simp] theorem diracBracket_lam_pi (i j k l : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradLam i j φ) (gradPiH k l ψ) = 0 := by
  simp [diracBracketGrad_lam_left, gradPiH_def]

@[simp] theorem diracBracket_lam_lam (i j k l : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    diracBracketGrad (gradLam i j φ) (gradLam k l ψ) = 0 := by
  rw [diracBracketGrad_lam_right]; simp [gradLam_def]

theorem diracBracketGrad_eq_poisson_of_right_no_lam {gF gG : PhaseSpace}
    (h1 : gG.1.h = 0) (h2 : gG.2.lam = 0) (h3 : gG.1.lam = 0) :
    diracBracketGrad gF gG = poissonBracketGrad gF gG := by
  simp [diracBracketGrad_eq, bracketWithLambda3_def, bracketWithLambda4_def, h1, h2, h3]

theorem diracBracketGrad_piH_right (gF : PhaseSpace) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    diracBracketGrad gF (gradPiH i j φ) = l2Inner3 φ (gF.1.h.entry i j) := by
  rw [diracBracketGrad_eq_poisson_of_right_no_lam
    (by simp [gradPiH_def]) (by simp [gradPiH_def]) (by simp [gradPiH_def])]
  simp [poissonBracketGrad_def, gradPiH_def, l2InnerFieldConfig3_def,
    l2InnerSym3_symBasis_right, l2Inner3_comm _ φ]

end

end Papers.arxiv_2302_07997

end
