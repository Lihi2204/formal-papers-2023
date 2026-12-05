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

public import Papers.arxiv_2302_07997.DiracBrackets

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Canonical Hamiltonian, Frobenius Integrability, and Constraint Involution (`eq18`, `eq32`–`eq39`)

This module constructs the canonical Hamiltonian functional `canonicalHamVal` (`eq18`) together with
its variational gradient `gradHamC` (verified via the exact Gâteaux derivative
`hasDerivAt_canonicalHamVal`), formalizes both stages of Frobenius integrability (`eq32`–`eq39`)
under `diracBracketGrad`, proves the 3D contracted Bianchi identity eliminating
`{Ω_{(8)}^{0i}, H_c}^*` (`eq39`), proves complete mutual Dirac involution of all six constraint
families (`eq36`), and establishes non-vacuity of the full constraint surface on a non-zero
phase-space point.

## Main declarations

- `Papers.arxiv_2302_07997.hessField3`, `divField3`, `divDivField3`, `spatialRicci3`,
  `spatialRicciAdjoint3`: 3D tensor differential operators, integration-by-parts identities, and
  contracted Bianchi identity `div_spatialRicciAdjoint3`.
- `Papers.arxiv_2302_07997.canonicalHamVal`, `gradHamC`, `hasDerivAt_canonicalHamVal`: canonical
  Hamiltonian (`eq18`) and its verified variational gradient.
- `Papers.arxiv_2302_07997.omega6Field`, `omega7Field`, `omega8Field`, `gradOmega6`–`gradOmega8`:
  secondary constraints (`eq36`) and their gradients.
- `Papers.arxiv_2302_07997.diracBracket_omega0_hamC`–`diracBracket_omega8_hamC`: Frobenius
  integrability Stage 1 (`eq33`–`eq35`) and Stage 2 (`eq37`–`eq39`).
- `Papers.arxiv_2302_07997.isFirstClassSurface`, `exists_nontrivial_constraintSurface`: complete
  involution surface and non-vacuity witness.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 95–179):
- `\label{eq18}`: `canonicalHamVal`, `gradHamC`, `hasDerivAt_canonicalHamVal`.
- `\label{eq32}`–`\label{eq35}`: `diracBracket_omega0_hamC`–`diracBracket_omega2_hamC`.
- `\label{eq36}`–`\label{eq39}`: `omega6Field`–`omega8Field`,
  `diracBracket_omega6_hamC`–`diracBracket_omega8_hamC`, mutual Dirac involution lemmas.

## Formalization Notes

- `\label{eq37}` prints `(1/2) ∇² Ω_{(0)} + (1/2) Ω_{(6)} = 0`; the exact Dirac bracket
  (`diracBracket_omega6_hamC`) gives `(1/2) (∇² Ω_{(0)} + Ω_{(7)})`, with `Ω_{(7)}` rather than
  `Ω_{(6)}`.
- `\label{eq38}` prints `+2 ∂_i Ω_{(7)}^{0i} = 0`, and `\label{eq39}` prints `Ω_{(7)}^{0i}`; the
  exact Dirac brackets (`diracBracket_omega7_hamC`, `diracBracket_omega8_hamC`) give
  `-2 ∑ i, ∂_i Ω_{(8)}^{0i}` and `0` respectively, where `Ω_{(8)}^{0i} = ∂_j π^{ij}`.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. 3D Tensor Differential Operators and Contracted Bianchi Identity -/

/-- Spatial Hessian symmetric tensor field `(∂_i ∂_j φ)` of `φ : 𝓢(Space3, ℝ)`. -/
def hessField3 (φ : 𝓢(Space3, ℝ)) : SymTensor3Field where
  entry i j := partial3 i (partial3 j φ)
  symm i j := partial3_comm i j φ

lemma hessField3_def (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    (hessField3 φ).entry i j = partial3 i (partial3 j φ) := by rfl

@[simp]
theorem hessField3_entry (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    (hessField3 φ).entry i j = partial3 i (partial3 j φ) := by rfl

theorem hessField3_trace (φ : 𝓢(Space3, ℝ)) : (hessField3 φ).trace = laplacian3 φ := by
  simp [SymTensor3Field.trace_apply, laplacian3_def]

/-- Spatial divergence `divField3 A j = ∑ i, ∂_i A_{ij}` of `A : SymTensor3Field`. -/
def divField3 (A : SymTensor3Field) (j : Fin 3) : 𝓢(Space3, ℝ) :=
  ∑ i : Fin 3, partial3 i (A.entry i j)

lemma divField3_def (A : SymTensor3Field) (j : Fin 3) :
    divField3 A j = ∑ i : Fin 3, partial3 i (A.entry i j) := by rfl

@[simp] theorem divField3_add (A B : SymTensor3Field) (j : Fin 3) :
    divField3 (A + B) j = divField3 A j + divField3 B j := by
  simp [divField3_def, Finset.sum_add_distrib]

@[simp] theorem divField3_smul (c : ℝ) (A : SymTensor3Field) (j : Fin 3) :
    divField3 (c • A) j = c • divField3 A j := by
  simp [divField3_def, Finset.smul_sum]

@[simp] theorem divField3_neg (A : SymTensor3Field) (j : Fin 3) :
    divField3 (-A) j = -divField3 A j := by
  simp [divField3_def, Finset.sum_neg_distrib]

@[simp] theorem divField3_sub (A B : SymTensor3Field) (j : Fin 3) :
    divField3 (A - B) j = divField3 A j - divField3 B j := by
  simp [divField3_def, Finset.sum_sub_distrib]

@[simp] theorem divField3_zero (j : Fin 3) : divField3 0 j = 0 := by
  simp [divField3_def]

/-- Spatial double divergence `divDivField3 A = ∑ i j, ∂_i ∂_j A_{ij}`. -/
def divDivField3 (A : SymTensor3Field) : 𝓢(Space3, ℝ) :=
  ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j (A.entry i j))

lemma divDivField3_def (A : SymTensor3Field) :
    divDivField3 A =
      ∑ i : Fin 3, ∑ j : Fin 3, partial3 i (partial3 j (A.entry i j)) := by rfl

theorem divDivField3_eq_sum_divField3 (A : SymTensor3Field) :
    divDivField3 A = ∑ i : Fin 3, partial3 i (divField3 A i) := by
  rw [divDivField3_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [divField3_def, partial3_sum]
  exact Finset.sum_congr rfl fun i _ ↦ partial3_comm i j _

@[simp] theorem divDivField3_add (A B : SymTensor3Field) :
    divDivField3 (A + B) = divDivField3 A + divDivField3 B := by
  simp [divDivField3_eq_sum_divField3, Finset.sum_add_distrib]

@[simp] theorem divDivField3_smul (c : ℝ) (A : SymTensor3Field) :
    divDivField3 (c • A) = c • divDivField3 A := by
  simp [divDivField3_eq_sum_divField3, Finset.smul_sum]

@[simp] theorem divDivField3_neg (A : SymTensor3Field) :
    divDivField3 (-A) = -divDivField3 A := by
  simp [divDivField3_eq_sum_divField3, Finset.sum_neg_distrib]

@[simp] theorem divDivField3_sub (A B : SymTensor3Field) :
    divDivField3 (A - B) = divDivField3 A - divDivField3 B := by
  simp [divDivField3_eq_sum_divField3, Finset.sum_sub_distrib]

@[simp] theorem divDivField3_zero : divDivField3 0 = 0 := by
  simp [divDivField3_eq_sum_divField3]

@[simp] theorem divDivField3_laplacianOp (A : SymTensor3Field) :
    divDivField3 A.laplacianOp = laplacian3 (divDivField3 A) := by
  simp only [divDivField3_def, SymTensor3Field.laplacianOp_entry, laplacian3_sum,
    partial3_laplacian3]

@[simp] theorem divDivField3_hessField3 (φ : 𝓢(Space3, ℝ)) :
    divDivField3 (hessField3 φ) = laplacian3 (laplacian3 φ) := by
  simp only [divDivField3_def, hessField3_entry]
  have step (i : Fin 3) :
      (∑ j : Fin 3, partial3 i (partial3 j (partial3 i (partial3 j φ)))) =
        partial3 i (partial3 i (laplacian3 φ)) := by
    simp only [laplacian3_def, partial3_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partial3_comm j i (partial3 j φ)]
  simp_rw [step]
  rw [← laplacian3_def]

@[simp] theorem divDivField3_idSmul (φ : 𝓢(Space3, ℝ)) :
    divDivField3 (SymTensor3Field.idSmul φ) = laplacian3 φ := by
  simp only [divDivField3_def, SymTensor3Field.idSmul_entry, laplacian3_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Symmetrized vector gradient `(symGradVec3 v)_{ij} = (1/2)(∂_i v_j + ∂_j v_i)`. -/
def symGradVec3 (v : Fin 3 → 𝓢(Space3, ℝ)) : SymTensor3Field where
  entry i j := (1 / 2 : ℝ) • (partial3 i (v j) + partial3 j (v i))
  symm i j := by rw [add_comm]

@[simp] theorem symGradVec3_entry (v : Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    (symGradVec3 v).entry i j = (1 / 2 : ℝ) • (partial3 i (v j) + partial3 j (v i)) := by rfl

/-- Symmetrized divergence gradient `(symGradDivField3 A)_{ij} = ∂_i div_j A + ∂_j div_i A`. -/
def symGradDivField3 (A : SymTensor3Field) : SymTensor3Field where
  entry i j := partial3 i (divField3 A j) + partial3 j (divField3 A i)
  symm i j := by rw [add_comm]

@[simp] theorem symGradDivField3_entry (A : SymTensor3Field) (i j : Fin 3) :
    (symGradDivField3 A).entry i j =
      partial3 i (divField3 A j) + partial3 j (divField3 A i) := by rfl

theorem trace_symGradDivField3 (A : SymTensor3Field) :
    (symGradDivField3 A).trace = (2 : ℝ) • divDivField3 A := by
  simp only [SymTensor3Field.trace_apply, symGradDivField3_entry, divDivField3_eq_sum_divField3,
    Finset.sum_add_distrib]
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

@[simp] theorem divDivField3_symGradDivField3 (A : SymTensor3Field) :
    divDivField3 (symGradDivField3 A) = (2 : ℝ) • laplacian3 (divDivField3 A) := by
  rw [divDivField3_eq_sum_divField3]
  have step (i : Fin 3) :
      partial3 i (divField3 (symGradDivField3 A) i) =
        partial3 i (laplacian3 (divField3 A i)) + partial3 i (partial3 i (divDivField3 A)) := by
    rw [divField3_def, partial3_sum]
    simp only [symGradDivField3_entry, partial3_add, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin 3, partial3 i (partial3 j (partial3 j (divField3 A i)))) =
        partial3 i (laplacian3 (divField3 A i)) := by
      rw [laplacian3_def, partial3_sum]
    have h2 : (∑ j : Fin 3, partial3 i (partial3 j (partial3 i (divField3 A j)))) =
        partial3 i (partial3 i (divDivField3 A)) := by
      rw [divDivField3_eq_sum_divField3, partial3_sum, partial3_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partial3_comm j i]
    rw [h1, h2]
  simp_rw [step, Finset.sum_add_distrib]
  have ha : (∑ i : Fin 3, partial3 i (laplacian3 (divField3 A i))) =
      laplacian3 (divDivField3 A) := by
    simp_rw [partial3_laplacian3, ← laplacian3_sum, ← divDivField3_eq_sum_divField3]
  have hb : (∑ i : Fin 3, partial3 i (partial3 i (divDivField3 A))) =
      laplacian3 (divDivField3 A) := by rw [← laplacian3_def]
  rw [ha, hb]
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Basis test tensor `(symBasisVec3 i φ)_{rs} = -(1/2)(δ_r^i ∂_s φ + δ_s^i ∂_r φ)` for
smearing spatial divergences. -/
def symBasisVec3 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) : SymTensor3Field where
  entry r s :=
    -(1 / 2 : ℝ) • ((if r = i then partial3 s φ else 0) + (if s = i then partial3 r φ else 0))
  symm r s := by rw [add_comm]

@[simp] theorem symBasisVec3_entry (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (r s : Fin 3) :
    (symBasisVec3 i φ).entry r s =
      -(1 / 2 : ℝ) • ((if r = i then partial3 s φ else 0) +
        (if s = i then partial3 r φ else 0)) := by rfl

/-- Three-dimensional linearized spatial Ricci tensor `\tilde{R}_{ij}(A)`. -/
def spatialRicci3 (A : SymTensor3Field) : SymTensor3Field where
  entry i j :=
    (1 / 2 : ℝ) • (partial3 i (divField3 A j) + partial3 j (divField3 A i) -
      laplacian3 (A.entry i j) - partial3 i (partial3 j A.trace))
  symm i j := by rw [add_comm (partial3 i (divField3 A j)), partial3_comm i j A.trace, A.symm i j]

@[simp] theorem spatialRicci3_entry (A : SymTensor3Field) (i j : Fin 3) :
    (spatialRicci3 A).entry i j =
      (1 / 2 : ℝ) • (partial3 i (divField3 A j) + partial3 j (divField3 A i) -
        laplacian3 (A.entry i j) - partial3 i (partial3 j A.trace)) := by rfl

theorem spatialRicci3_eq (A : SymTensor3Field) :
    spatialRicci3 A =
      (1 / 2 : ℝ) • (symGradDivField3 A - A.laplacianOp - hessField3 A.trace) := by
  ext i j x
  simp only [spatialRicci3_entry, SymTensor3Field.smul_entry, SymTensor3Field.sub_entry,
    symGradDivField3_entry, SymTensor3Field.laplacianOp_entry, hessField3_entry,
    smul_apply, sub_apply, smul_eq_mul]

/-- `L²` adjoint of `spatialRicci3`:
`\tilde{R}^*_{ij}(Π) = (1/2)(∂_i div_j Π + ∂_j div_i Π - ∇² Π_{ij} - δ_{ij} divDiv Π)`. -/
def spatialRicciAdjoint3 (A : SymTensor3Field) : SymTensor3Field where
  entry i j :=
    (1 / 2 : ℝ) • (partial3 i (divField3 A j) + partial3 j (divField3 A i) -
      laplacian3 (A.entry i j) - (if i = j then divDivField3 A else 0))
  symm i j := by
    simp only [add_comm (partial3 i (divField3 A j)), A.symm i j, eq_comm (a := i) (b := j)]

@[simp] theorem spatialRicciAdjoint3_entry (A : SymTensor3Field) (i j : Fin 3) :
    (spatialRicciAdjoint3 A).entry i j =
      (1 / 2 : ℝ) • (partial3 i (divField3 A j) + partial3 j (divField3 A i) -
        laplacian3 (A.entry i j) - (if i = j then divDivField3 A else 0)) := by rfl

theorem spatialRicciAdjoint3_eq (A : SymTensor3Field) :
    spatialRicciAdjoint3 A =
      (1 / 2 : ℝ) • (symGradDivField3 A - A.laplacianOp -
        SymTensor3Field.idSmul (divDivField3 A)) := by
  ext i j x
  simp only [spatialRicciAdjoint3_entry, SymTensor3Field.smul_entry, SymTensor3Field.sub_entry,
    symGradDivField3_entry, SymTensor3Field.laplacianOp_entry, SymTensor3Field.idSmul_entry,
    smul_apply, sub_apply, smul_eq_mul]

/-- 3D contracted Bianchi identity: `∑ j, ∂_j \tilde{R}^*_{ji}(A) = 0` identically. -/
theorem div_spatialRicciAdjoint3 (A : SymTensor3Field) (i : Fin 3) :
    divField3 (spatialRicciAdjoint3 A) i = 0 := by
  rw [divField3_def]
  simp only [spatialRicciAdjoint3_entry, partial3_smul, partial3_sub, partial3_add,
    ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 :
      (∑ j : Fin 3, partial3 j (partial3 j (divField3 A i))) = laplacian3 (divField3 A i) := by
    rw [← laplacian3_def]
  have h2 : (∑ j : Fin 3, partial3 j (partial3 i (divField3 A j))) =
      partial3 i (divDivField3 A) := by
    rw [divDivField3_eq_sum_divField3, partial3_sum]
    exact Finset.sum_congr rfl fun j _ ↦ partial3_comm j i _
  have h3 : (∑ j : Fin 3, partial3 j (laplacian3 (A.entry j i))) = laplacian3 (divField3 A i) := by
    simp_rw [partial3_laplacian3, ← laplacian3_sum, ← divField3_def]
  have h4 : (∑ j : Fin 3, partial3 j (if j = i then divDivField3 A else 0)) =
      partial3 i (divDivField3 A) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [h1, h2, h3, h4]
  ext x
  simp only [smul_apply, add_apply, sub_apply, zero_apply, smul_eq_mul]
  ring

/-- Trace identity `tr \tilde{R}^*(Π) = -(1/2)(∇² tr Π + divDiv Π)`. -/
theorem trace_spatialRicciAdjoint3 (A : SymTensor3Field) :
    (spatialRicciAdjoint3 A).trace = -(1 / 2 : ℝ) • (laplacian3 A.trace + divDivField3 A) := by
  rw [SymTensor3Field.trace_def]
  simp only [spatialRicciAdjoint3_entry, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, reduceIte]
  have hdiv : (∑ i : Fin 3, partial3 i (divField3 A i)) = divDivField3 A :=
    (divDivField3_eq_sum_divField3 A).symm
  have hlap : (∑ i : Fin 3, laplacian3 (A.entry i i)) = laplacian3 A.trace := by
    rw [SymTensor3Field.trace_def, laplacian3_sum]
  rw [hdiv, hlap]
  ext x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    smul_apply, add_apply, sub_apply, neg_smul, neg_apply, smul_eq_mul]
  ring

theorem l2InnerSym3_hessField3 (φ : 𝓢(Space3, ℝ)) (A : SymTensor3Field) :
    l2InnerSym3 (hessField3 φ) A = l2Inner3 φ (divDivField3 A) := by
  simp only [l2InnerSym3_def, hessField3_entry, divDivField3_def, l2Inner3_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [l2Inner3_partial3_left, l2Inner3_partial3_left, neg_neg, partial3_comm j i]

theorem l2InnerSym3_symGradVec3 (A : SymTensor3Field) (v : Fin 3 → 𝓢(Space3, ℝ)) :
    l2InnerSym3 A (symGradVec3 v) =
      ∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (A.entry i j) (partial3 j (v i)) := by
  simp only [l2InnerSym3_def, symGradVec3_entry, l2Inner3_smul_right, l2Inner3_add_right, mul_add,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : (∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (A.entry i j) (partial3 i (v j))) =
      ∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (A.entry i j) (partial3 j (v i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [A.symm j i]
  rw [hswap]
  ring

theorem l2InnerSym3_symGradVec3_neg_div (A : SymTensor3Field) (v : Fin 3 → 𝓢(Space3, ℝ)) :
    l2InnerSym3 A (symGradVec3 v) = -∑ i : Fin 3, l2Inner3 (divField3 A i) (v i) := by
  rw [l2InnerSym3_symGradVec3, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [divField3_def, l2Inner3_sum_left (Finset.univ) (fun k ↦ partial3 k (A.entry k i)) (v i)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [A.symm i j, l2Inner3_partial3_right]

theorem l2InnerSym3_symBasisVec3 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (A : SymTensor3Field) :
    l2InnerSym3 (symBasisVec3 i φ) A = l2Inner3 φ (divField3 A i) := by
  simp only [l2InnerSym3_def, symBasisVec3_entry, neg_smul, l2Inner3_neg_left,
    l2Inner3_smul_left, l2Inner3_add_left, mul_add, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hf1 : (∑ r : Fin 3, ∑ s : Fin 3,
      l2Inner3 (if r = i then partial3 s φ else 0) (A.entry r s)) =
      -l2Inner3 φ (divField3 A i) := by
    rw [Finset.sum_eq_single i]
    · simp only [reduceIte, l2Inner3_partial3_left, Finset.sum_neg_distrib, divField3_def,
        l2Inner3_sum_right]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by rw [A.symm i s]
    · intro r _ hr
      exact Finset.sum_eq_zero fun s _ ↦ by simp [hr]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  have hf2 : (∑ r : Fin 3, ∑ s : Fin 3,
      l2Inner3 (if s = i then partial3 r φ else 0) (A.entry r s)) =
      -l2Inner3 φ (divField3 A i) := by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp only [reduceIte, l2Inner3_partial3_left, Finset.sum_neg_distrib, divField3_def,
        l2Inner3_sum_right]
    · intro s _ hs
      exact Finset.sum_eq_zero fun r _ ↦ by simp [hs]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [hf1, hf2]
  ring

theorem l2InnerSym3_symGradDivField3 (A B : SymTensor3Field) :
    l2InnerSym3 A (symGradDivField3 B) =
      -2 * ∑ j : Fin 3, l2Inner3 (divField3 A j) (divField3 B j) := by
  have hf1 : (∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (A.entry i j) (partial3 i (divField3 B j))) =
      -∑ j : Fin 3, l2Inner3 (divField3 A j) (divField3 B j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [divField3_def A j, l2Inner3_sum_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ l2Inner3_partial3_right _ _ _
  have hf2 : (∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (A.entry i j) (partial3 j (divField3 B i))) =
      -∑ i : Fin 3, l2Inner3 (divField3 A i) (divField3 B i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [divField3_def A i, l2Inner3_sum_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [l2Inner3_partial3_right, A.symm i j]
  simp only [l2InnerSym3_def, symGradDivField3_entry, l2Inner3_add_right, Finset.sum_add_distrib]
  rw [hf1, hf2]
  ring

theorem l2InnerSym3_spatialRicci3 (A B : SymTensor3Field) :
    l2InnerSym3 A (spatialRicci3 B) = l2InnerSym3 (spatialRicciAdjoint3 A) B := by
  rw [spatialRicci3_eq, spatialRicciAdjoint3_eq, l2InnerSym3_smul_right, l2InnerSym3_smul_left,
    l2InnerSym3_sub_right, l2InnerSym3_sub_right, l2InnerSym3_sub_left, l2InnerSym3_sub_left,
    l2InnerSym3_symGradDivField3, l2InnerSym3_comm _ B, l2InnerSym3_symGradDivField3,
    l2InnerSym3_laplacianOp_right, l2InnerSym3_comm A (hessField3 B.trace),
    l2InnerSym3_hessField3, l2InnerSym3_idSmul_left, l2Inner3_comm B.trace]
  have hdiv : (∑ j : Fin 3, l2Inner3 (divField3 B j) (divField3 A j)) =
      ∑ j : Fin 3, l2Inner3 (divField3 A j) (divField3 B j) :=
    Finset.sum_congr rfl fun j _ ↦ l2Inner3_comm _ _
  rw [hdiv]

/-! ### 2. Canonical Hamiltonian Functional (`eq18`) and Variational Gradient -/

/-- Symmetrized bilinear form whose diagonal is `canonicalHamVal` (`eq18`). -/
def canonicalHamBilin (z₁ z₂ : PhaseSpace) : ℝ :=
  (1 / 2 : ℝ) * l2InnerSym3 z₁.2.k z₂.2.k -
    (1 / 4 : ℝ) * (l2InnerSym3 z₁.2.k (hessField3 z₂.1.h00) +
      l2InnerSym3 z₂.2.k (hessField3 z₁.1.h00)) +
    (1 / 2 : ℝ) * (l2InnerSym3 z₁.2.k (spatialRicci3 z₂.1.h) +
      l2InnerSym3 z₂.2.k (spatialRicci3 z₁.1.h)) +
    2 * ∑ j : Fin 3,
      l2InnerSym3 (SymTensor3Field.partial3Op j z₁.1.k) (SymTensor3Field.partial3Op j z₂.1.k) -
    3 * ∑ j : Fin 3, l2Inner3 (divField3 z₁.1.k j) (divField3 z₂.1.k j) +
    (∑ i : Fin 3, l2Inner3 (partial3 i z₁.1.k.trace) (divField3 z₂.1.k i) +
      ∑ i : Fin 3, l2Inner3 (partial3 i z₂.1.k.trace) (divField3 z₁.1.k i)) -
    ∑ i : Fin 3, l2Inner3 (partial3 i z₁.1.k.trace) (partial3 i z₂.1.k.trace) +
    (l2InnerSym3 z₁.2.h (z₂.1.k + symGradVec3 z₂.1.h0) +
      l2InnerSym3 z₂.2.h (z₁.1.k + symGradVec3 z₁.1.h0))

/-- Canonical Hamiltonian functional `H_c = ∫ ℋ_c d³x` (`eq18`). -/
def canonicalHamVal (z : PhaseSpace) : ℝ :=
  (1 / 2 : ℝ) * l2InnerSym3 z.2.k z.2.k -
    (1 / 2 : ℝ) * l2InnerSym3 z.2.k (hessField3 z.1.h00) +
    l2InnerSym3 z.2.k (spatialRicci3 z.1.h) +
    2 * ∑ j : Fin 3,
      l2InnerSym3 (SymTensor3Field.partial3Op j z.1.k) (SymTensor3Field.partial3Op j z.1.k) -
    3 * ∑ j : Fin 3, l2Inner3 (divField3 z.1.k j) (divField3 z.1.k j) +
    2 * ∑ i : Fin 3, l2Inner3 (partial3 i z.1.k.trace) (divField3 z.1.k i) -
    ∑ i : Fin 3, l2Inner3 (partial3 i z.1.k.trace) (partial3 i z.1.k.trace) +
    2 * (l2InnerSym3 z.2.h z.1.k +
      ∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (z.2.h.entry i j) (partial3 j (z.1.h0 i)))

theorem canonicalHamVal_eq_bilin (z : PhaseSpace) :
    canonicalHamVal z = canonicalHamBilin z z := by
  simp only [canonicalHamVal, canonicalHamBilin, l2InnerSym3_add_right, l2InnerSym3_symGradVec3]
  ring

private lemma canonicalHamBilin_symm (z₁ z₂ : PhaseSpace) :
    canonicalHamBilin z₁ z₂ = canonicalHamBilin z₂ z₁ := by
  simp only [canonicalHamBilin, l2InnerSym3_comm z₂.2.k z₁.2.k, l2Inner3_comm]
  have hp : (∑ j : Fin 3,
      l2InnerSym3 (SymTensor3Field.partial3Op j z₂.1.k) (SymTensor3Field.partial3Op j z₁.1.k)) =
      ∑ j : Fin 3, l2InnerSym3 (SymTensor3Field.partial3Op j z₁.1.k)
        (SymTensor3Field.partial3Op j z₂.1.k) :=
    Finset.sum_congr rfl fun j _ ↦ l2InnerSym3_comm _ _
  rw [hp]
  ring

private lemma canonicalHamBilin_add_left (z₁ z₂ w : PhaseSpace) :
    canonicalHamBilin (z₁ + z₂) w = canonicalHamBilin z₁ w + canonicalHamBilin z₂ w := by
  have ht : (z₁ + z₂).1.k.trace = z₁.1.k.trace + z₂.1.k.trace :=
    map_add SymTensor3Field.trace z₁.1.k z₂.1.k
  have hr : spatialRicci3 (z₁ + z₂).1.h = spatialRicci3 z₁.1.h + spatialRicci3 z₂.1.h := by
    ext i j x
    simp [map_add SymTensor3Field.trace]
    ring
  have hh : hessField3 (z₁ + z₂).1.h00 = hessField3 z₁.1.h00 + hessField3 z₂.1.h00 := by
    ext i j x; simp
  have hv : symGradVec3 (z₁ + z₂).1.h0 = symGradVec3 z₁.1.h0 + symGradVec3 z₂.1.h0 := by
    ext i j x; simp; ring
  have hp (j : Fin 3) : SymTensor3Field.partial3Op j (z₁ + z₂).1.k =
      SymTensor3Field.partial3Op j z₁.1.k + SymTensor3Field.partial3Op j z₂.1.k :=
    map_add (SymTensor3Field.partial3Op j) z₁.1.k z₂.1.k
  dsimp only [canonicalHamBilin]
  simp only [Prod.fst_add, Prod.snd_add, FieldConfig3.add_k, FieldConfig3.add_h,
    FieldConfig3.add_h0, FieldConfig3.add_h00, divField3_add]
  rw [show (z₁.1.k + z₂.1.k).trace = z₁.1.k.trace + z₂.1.k.trace from
      map_add SymTensor3Field.trace z₁.1.k z₂.1.k,
    show spatialRicci3 (z₁.1.h + z₂.1.h) = spatialRicci3 z₁.1.h + spatialRicci3 z₂.1.h from hr,
    show hessField3 (z₁.1.h00 + z₂.1.h00) = hessField3 z₁.1.h00 + hessField3 z₂.1.h00 from hh,
    show symGradVec3 (z₁.1.h0 + z₂.1.h0) = symGradVec3 z₁.1.h0 + symGradVec3 z₂.1.h0 from hv]
  have hp' (j : Fin 3) : SymTensor3Field.partial3Op j (z₁.1.k + z₂.1.k) =
      SymTensor3Field.partial3Op j z₁.1.k + SymTensor3Field.partial3Op j z₂.1.k := hp j
  simp_rw [hp', partial3_add, add_assoc]
  simp only [l2InnerSym3_add_left, l2InnerSym3_add_right, l2Inner3_add_left, l2Inner3_add_right,
    Finset.sum_add_distrib]
  ring

private lemma canonicalHamBilin_smul_left (t : ℝ) (z w : PhaseSpace) :
    canonicalHamBilin (t • z) w = t * canonicalHamBilin z w := by
  have ht : (t • z).1.k.trace = t • z.1.k.trace :=
    map_smul SymTensor3Field.trace t z.1.k
  have hr : spatialRicci3 (t • z).1.h = t • spatialRicci3 z.1.h := by
    ext i j x
    simp [smul_eq_mul]
    ring
  have hh : hessField3 (t • z).1.h00 = t • hessField3 z.1.h00 := by
    ext i j x; simp
  have hv : symGradVec3 (t • z).1.h0 = t • symGradVec3 z.1.h0 := by
    ext i j x; simp [smul_eq_mul]; ring
  have hp (j : Fin 3) : SymTensor3Field.partial3Op j (t • z).1.k =
      t • SymTensor3Field.partial3Op j z.1.k :=
    map_smul (SymTensor3Field.partial3Op j) t z.1.k
  dsimp only [canonicalHamBilin]
  simp only [Prod.smul_fst, Prod.smul_snd, FieldConfig3.smul_k, FieldConfig3.smul_h,
    FieldConfig3.smul_h0, FieldConfig3.smul_h00, divField3_smul]
  rw [show (t • z.1.k).trace = t • z.1.k.trace from map_smul SymTensor3Field.trace t z.1.k,
    show spatialRicci3 (t • z.1.h) = t • spatialRicci3 z.1.h from hr,
    show hessField3 (t • z.1.h00) = t • hessField3 z.1.h00 from hh,
    show symGradVec3 (t • z.1.h0) = t • symGradVec3 z.1.h0 from hv]
  have hp' (j : Fin 3) : SymTensor3Field.partial3Op j (t • z.1.k) =
      t • SymTensor3Field.partial3Op j z.1.k := hp j
  simp_rw [hp', partial3_smul]
  simp only [l2InnerSym3_add_right, l2InnerSym3_smul_left, l2InnerSym3_smul_right,
    l2Inner3_smul_left, l2Inner3_smul_right, ← Finset.mul_sum]
  ring

/-- `δH_c/δK` component of the variational gradient of `canonicalHamVal` (`eq18`). -/
def gradHamCK (z : PhaseSpace) : SymTensor3Field :=
  (-4 : ℝ) • z.1.k.laplacianOp + (3 : ℝ) • symGradDivField3 z.1.k -
    (2 : ℝ) • hessField3 z.1.k.trace - (2 : ℝ) • SymTensor3Field.idSmul (divDivField3 z.1.k) +
    (2 : ℝ) • SymTensor3Field.idSmul (laplacian3 z.1.k.trace) + (2 : ℝ) • z.2.h

lemma gradHamCK_def (z : PhaseSpace) :
    gradHamCK z =
      (-4 : ℝ) • z.1.k.laplacianOp + (3 : ℝ) • symGradDivField3 z.1.k -
        (2 : ℝ) • hessField3 z.1.k.trace - (2 : ℝ) • SymTensor3Field.idSmul (divDivField3 z.1.k) +
        (2 : ℝ) • SymTensor3Field.idSmul (laplacian3 z.1.k.trace) + (2 : ℝ) • z.2.h := by rfl

/-- Exact variational gradient `(δH_c/δ𝒬, δH_c/δ𝒫)` of `canonicalHamVal` (`eq18`). -/
def gradHamC (z : PhaseSpace) : PhaseSpace :=
  (⟨gradHamCK z,
      spatialRicciAdjoint3 z.2.k,
      fun i ↦ (-2 : ℝ) • divField3 z.2.h i,
      -(1 / 2 : ℝ) • divDivField3 z.2.k,
      0⟩,
    ⟨z.2.k - (1 / 2 : ℝ) • hessField3 z.1.h00 + spatialRicci3 z.1.h,
      (2 : ℝ) • z.1.k + (2 : ℝ) • symGradVec3 z.1.h0,
      0,
      0,
      0⟩)

lemma gradHamC_def (z : PhaseSpace) :
    gradHamC z =
      (⟨gradHamCK z,
          spatialRicciAdjoint3 z.2.k,
          fun i ↦ (-2 : ℝ) • divField3 z.2.h i,
          -(1 / 2 : ℝ) • divDivField3 z.2.k,
          0⟩,
        ⟨z.2.k - (1 / 2 : ℝ) • hessField3 z.1.h00 + spatialRicci3 z.1.h,
          (2 : ℝ) • z.1.k + (2 : ℝ) • symGradVec3 z.1.h0,
          0,
          0,
          0⟩) := by rfl

@[simp] theorem gradHamC_fst_lam (z : PhaseSpace) : (gradHamC z).1.lam = 0 := by rfl
@[simp] theorem gradHamC_snd_lam (z : PhaseSpace) : (gradHamC z).2.lam = 0 := by rfl
@[simp] theorem gradHamC_fst_h (z : PhaseSpace) :
    (gradHamC z).1.h = spatialRicciAdjoint3 z.2.k := by rfl

theorem evalGrad_gradHamC_eq_two_bilin (z δz : PhaseSpace) :
    evalGrad (gradHamC z) δz = 2 * canonicalHamBilin z δz := by
  have hk_lap :
      (∑ j : Fin 3, l2InnerSym3 (SymTensor3Field.partial3Op j z.1.k)
        (SymTensor3Field.partial3Op j δz.1.k)) = -l2InnerSym3 z.1.k.laplacianOp δz.1.k := by
    rw [l2InnerSym3_def]
    simp only [SymTensor3Field.laplacianOp_entry, laplacian3_def, l2Inner3_sum_left]
    have hinner (a b : Fin 3) :
        (∑ j : Fin 3, l2Inner3 (partial3 j (partial3 j (z.1.k.entry a b))) (δz.1.k.entry a b)) =
          -∑ j : Fin 3, l2Inner3 (partial3 j (z.1.k.entry a b))
            (partial3 j (δz.1.k.entry a b)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ l2Inner3_partial3_left _ _ _
    simp_rw [hinner, Finset.sum_neg_distrib, neg_neg]
    conv_rhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [l2InnerSym3_def, SymTensor3Field.partial3Op_entry]
  have htr_div1 :
      (∑ i : Fin 3, l2Inner3 (partial3 i z.1.k.trace) (divField3 δz.1.k i)) =
        -l2InnerSym3 (hessField3 z.1.k.trace) δz.1.k := by
    rw [l2InnerSym3_hessField3, divDivField3_eq_sum_divField3, l2Inner3_sum_right,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ l2Inner3_partial3_left _ _ _
  have htr_div2 :
      (∑ i : Fin 3, l2Inner3 (partial3 i δz.1.k.trace) (divField3 z.1.k i)) =
        -l2InnerSym3 (SymTensor3Field.idSmul (divDivField3 z.1.k)) δz.1.k := by
    rw [l2InnerSym3_idSmul_left, l2Inner3_comm, divDivField3_eq_sum_divField3, l2Inner3_sum_right,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [l2Inner3_partial3_left, l2Inner3_comm]
  have htr_tr :
      (∑ i : Fin 3, l2Inner3 (partial3 i z.1.k.trace) (partial3 i δz.1.k.trace)) =
        -l2InnerSym3 (SymTensor3Field.idSmul (laplacian3 z.1.k.trace)) δz.1.k := by
    rw [l2InnerSym3_idSmul_left, laplacian3_def, l2Inner3_sum_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ l2Inner3_partial3_right _ _ _
  have hdiv_K :
      (∑ j : Fin 3, l2Inner3 (divField3 z.1.k j) (divField3 δz.1.k j)) =
        -(1 / 2 : ℝ) * l2InnerSym3 (symGradDivField3 z.1.k) δz.1.k := by
    rw [l2InnerSym3_comm, l2InnerSym3_symGradDivField3]
    have hcomm : (∑ j : Fin 3, l2Inner3 (divField3 δz.1.k j) (divField3 z.1.k j)) =
        ∑ j : Fin 3, l2Inner3 (divField3 z.1.k j) (divField3 δz.1.k j) :=
      Finset.sum_congr rfl fun j _ ↦ l2Inner3_comm _ _
    rw [hcomm]
    ring
  have h_h00 : l2InnerSym3 z.2.k (hessField3 δz.1.h00) =
      l2Inner3 (divDivField3 z.2.k) δz.1.h00 := by
    rw [l2InnerSym3_comm, l2InnerSym3_hessField3, l2Inner3_comm]
  rw [canonicalHamBilin, hk_lap, htr_div1, htr_div2, htr_tr, hdiv_K, h_h00,
    l2InnerSym3_spatialRicci3 z.2.k δz.1.h, l2InnerSym3_add_right,
    l2InnerSym3_symGradVec3_neg_div z.2.h δz.1.h0]
  simp only [evalGrad_def, gradHamC_def, gradHamCK_def, l2InnerFieldConfig3_def, Pi.zero_apply,
    l2InnerSym3_zero_left, l2Inner3_zero_left, Finset.sum_const_zero, add_zero,
    l2InnerSym3_add_left, l2InnerSym3_sub_left, l2InnerSym3_smul_left, l2Inner3_smul_left,
    l2Inner3_neg_left, neg_smul, l2InnerSym3_comm δz.2.k, l2InnerSym3_comm δz.2.h,
    Finset.sum_neg_distrib]
  simp only [l2InnerSym3_neg_left, l2InnerSym3_smul_left]
  rw [← Finset.mul_sum]
  ring

/-- Exact Gâteaux derivative verifying `gradHamC z` is the variational gradient of `canonicalHamVal`
(`eq18`). -/
theorem hasDerivAt_canonicalHamVal (z δz : PhaseSpace) :
    HasDerivAt (fun t : ℝ ↦ canonicalHamVal (z + t • δz)) (evalGrad (gradHamC z) δz) 0 := by
  have hpoly : (fun t : ℝ ↦ canonicalHamVal (z + t • δz)) =
      fun t : ℝ ↦ canonicalHamVal z + evalGrad (gradHamC z) δz * t +
        canonicalHamVal δz * t ^ 2 := by
    ext t
    rw [canonicalHamVal_eq_bilin (z + t • δz), canonicalHamBilin_add_left z (t • δz) (z + t • δz),
      canonicalHamBilin_symm z (z + t • δz), canonicalHamBilin_add_left z (t • δz) z,
      canonicalHamBilin_symm (t • δz) (z + t • δz), canonicalHamBilin_add_left z (t • δz) (t • δz),
      canonicalHamBilin_smul_left t δz z, canonicalHamBilin_smul_left t δz (t • δz),
      canonicalHamBilin_symm z (t • δz), canonicalHamBilin_smul_left t δz z,
      canonicalHamBilin_symm δz (t • δz), canonicalHamBilin_smul_left t δz δz,
      canonicalHamBilin_symm δz z,
      ← canonicalHamVal_eq_bilin z, ← canonicalHamVal_eq_bilin δz,
      evalGrad_gradHamC_eq_two_bilin]
    ring
  rw [hpoly]
  have hd1 := ((hasDerivAt_const (0 : ℝ) (canonicalHamVal z)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (evalGrad (gradHamC z) δz))).add
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (canonicalHamVal δz)))
  convert hd1 using 1
  · ext t; simp
  · simp

/-! ### 3. Frobenius Integrability (`eq32`–`eq39`) and Complete Involution (`eq36`) -/

/-- Secondary constraint field `Ω_{(6)} = \tilde{π} = tr π` (`eq36`). -/
def omega6Field (z : PhaseSpace) : 𝓢(Space3, ℝ) := z.2.h.trace
/-- Secondary constraint field `Ω_{(7)} = ∂_i ∂_j Π^{ij}` (`eq36`). -/
def omega7Field (z : PhaseSpace) : 𝓢(Space3, ℝ) := divDivField3 z.2.k
/-- Secondary constraint field `Ω_{(8)}^{0i} = ∂_j π^{ij}` (`eq36`). -/
def omega8Field (z : PhaseSpace) (i : Fin 3) : 𝓢(Space3, ℝ) := divField3 z.2.h i

@[simp] theorem omega6Field_apply (z : PhaseSpace) : omega6Field z = z.2.h.trace := by rfl
@[simp] theorem omega7Field_apply (z : PhaseSpace) : omega7Field z = divDivField3 z.2.k := by rfl
@[simp] theorem omega8Field_apply (z : PhaseSpace) (i : Fin 3) :
    omega8Field z i = divField3 z.2.h i := by rfl

/-- Variational gradient of smeared `Ω_{(6)}[φ]`. -/
def gradOmega6 (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨0, SymTensor3Field.idSmul φ, 0, 0, 0⟩)
/-- Variational gradient of smeared `Ω_{(7)}[φ]`. -/
def gradOmega7 (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨hessField3 φ, 0, 0, 0, 0⟩)
/-- Variational gradient of smeared `Ω_{(8)}^{0i}[φ]`. -/
def gradOmega8 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨0, symBasisVec3 i φ, 0, 0, 0⟩)

lemma gradOmega6_def (φ : 𝓢(Space3, ℝ)) :
    gradOmega6 φ = (0, ⟨0, SymTensor3Field.idSmul φ, 0, 0, 0⟩) := by rfl
lemma gradOmega7_def (φ : 𝓢(Space3, ℝ)) :
    gradOmega7 φ = (0, ⟨hessField3 φ, 0, 0, 0, 0⟩) := by rfl
lemma gradOmega8_def (i : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradOmega8 i φ = (0, ⟨0, symBasisVec3 i φ, 0, 0, 0⟩) := by rfl

theorem evalGrad_gradOmega6 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega6 φ) z = l2Inner3 φ (omega6Field z) := by
  simp [evalGrad_def, gradOmega6_def, l2InnerFieldConfig3_def, l2InnerSym3_idSmul_left]

theorem evalGrad_gradOmega7 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega7 φ) z = l2Inner3 φ (omega7Field z) := by
  simp [evalGrad_def, gradOmega7_def, l2InnerFieldConfig3_def, l2InnerSym3_hessField3]

theorem evalGrad_gradOmega8 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega8 i φ) z = l2Inner3 φ (omega8Field z i) := by
  simp [evalGrad_def, gradOmega8_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasisVec3]

/-- Stage 1 Frobenius bracket `{Ω_{(0)}[φ], H_c}^* = -2 Ω_{(6)}[φ]` (`eq33`). -/
theorem diracBracket_omega0_hamC (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    diracBracketGrad (gradOmega0 φ) (gradHamC z) = -2 * l2Inner3 φ (omega6Field z) := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradOmega0_def]) (by simp [gradHamC_def])]
  have htr : (gradHamCK z).trace = (2 : ℝ) • z.2.h.trace := by
    simp only [gradHamCK_def, map_add, map_sub, map_smul, hessField3_trace,
      trace_symGradDivField3, SymTensor3Field.trace_idSmul]
    have hlap_tr : z.1.k.laplacianOp.trace = laplacian3 z.1.k.trace := by
      simp [SymTensor3Field.trace_apply, laplacian3_sum]
    rw [hlap_tr]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  simp only [poissonBracketGrad_def, gradOmega0_def, gradHamC_def, l2InnerFieldConfig3_def,
    FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00,
    FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_left, l2Inner3_zero_left,
    Finset.sum_const_zero, add_zero, l2InnerSym3_idSmul_left, htr, l2Inner3_smul_right,
    omega6Field_apply]
  ring

/-- Stage 1 Frobenius bracket `{Ω_{(1)}[φ], H_c}^* = (1/2) Ω_{(7)}[φ]` (`eq34`). -/
theorem diracBracket_omega1_hamC (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    diracBracketGrad (gradOmega1 φ) (gradHamC z) = (1 / 2 : ℝ) * l2Inner3 φ (omega7Field z) := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradOmega1_def, gradPiH00_def])
    (by simp [gradHamC_def])]
  simp only [poissonBracketGrad_def, gradOmega1_def, gradPiH00_def, gradHamC_def,
    l2InnerFieldConfig3_def, FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0,
    FieldConfig3.zero_h00, FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_left,
    l2Inner3_zero_left, Finset.sum_const_zero, add_zero, zero_add, zero_sub,
    l2Inner3_smul_right, omega7Field_apply]
  ring

/-- Stage 1 Frobenius bracket `{Ω_{(2)}^{0i}[φ], H_c}^* = 2 Ω_{(8)}^{0i}[φ]` (`eq35`). -/
theorem diracBracket_omega2_hamC (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    diracBracketGrad (gradOmega2 i φ) (gradHamC z) = 2 * l2Inner3 φ (omega8Field z i) := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradOmega2_def, gradPiH0_def])
    (by simp [gradHamC_def])]
  simp only [poissonBracketGrad_def, gradOmega2_def, gradPiH0_def, gradHamC_def,
    l2InnerFieldConfig3_def, FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0,
    FieldConfig3.zero_h00, FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_left,
    l2Inner3_zero_left, Finset.sum_const_zero, add_zero, zero_add, zero_sub]
  rw [Finset.sum_eq_single i]
  · simp [neg_smul, l2Inner3_neg_right, l2Inner3_smul_right, omega8Field_apply]
  · intro r _ hr; simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Exact Stage 2 Frobenius bracket `{Ω_{(6)}[φ], H_c}^* = (1/2)(∇² Ω_{(0)} + Ω_{(7)})[φ]`
(correcting `Ω_{(6)}` to `Ω_{(7)}` in `eq37`). -/
theorem diracBracket_omega6_hamC (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    diracBracketGrad (gradOmega6 φ) (gradHamC z) =
      (1 / 2 : ℝ) * l2Inner3 φ (laplacian3 (omega0Field z) + omega7Field z) := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradOmega6_def]) (by simp [gradHamC_def])]
  simp only [poissonBracketGrad_def, gradOmega6_def, gradHamC_def, l2InnerFieldConfig3_def,
    FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00,
    FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_left, l2Inner3_zero_left,
    add_zero, zero_add, l2InnerSym3_idSmul_left,
    trace_spatialRicciAdjoint3, neg_smul, l2Inner3_neg_right, l2Inner3_smul_right,
    omega0Field_apply, omega7Field_apply]
  ring

/-- Exact Stage 2 Frobenius bracket `{Ω_{(7)}[φ], H_c}^* = -2 ∑ i, ∂_i Ω_{(8)}^{0i}[φ]`
(correcting the sign `+2` and index `(7)` in `eq38`). -/
theorem diracBracket_omega7_hamC (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    diracBracketGrad (gradOmega7 φ) (gradHamC z) =
      -2 * l2Inner3 φ (∑ i : Fin 3, partial3 i (omega8Field z i)) := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradOmega7_def]) (by simp [gradHamC_def])]
  have hdd : divDivField3 (gradHamCK z) = (2 : ℝ) • ∑ i : Fin 3, partial3 i (omega8Field z i) := by
    simp only [gradHamCK_def, divDivField3_add, divDivField3_sub, divDivField3_smul,
      divDivField3_laplacianOp, divDivField3_symGradDivField3, divDivField3_hessField3,
      divDivField3_idSmul, omega8Field_apply, ← divDivField3_eq_sum_divField3]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  simp only [poissonBracketGrad_def, gradOmega7_def, gradHamC_def, l2InnerFieldConfig3_def,
    FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00,
    FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_left, l2Inner3_zero_left,
    Finset.sum_const_zero, add_zero, l2InnerSym3_hessField3, hdd, l2Inner3_smul_right]
  ring

/-- Exact Stage 2 Frobenius bracket `{Ω_{(8)}^{0i}[φ], H_c}^* = 0` identically by the 3D
contracted Bianchi identity (`eq39`, correcting index `(7)` to `(8)`). -/
@[simp]
theorem diracBracket_omega8_hamC (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    diracBracketGrad (gradOmega8 i φ) (gradHamC z) = 0 := by
  rw [diracBracketGrad_eq_poisson_of_no_lam (by simp [gradOmega8_def]) (by simp [gradHamC_def])]
  simp only [poissonBracketGrad_def, gradOmega8_def, gradHamC_def, l2InnerFieldConfig3_def,
    FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00,
    FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_left, l2Inner3_zero_left,
    Finset.sum_const_zero, add_zero, zero_sub, l2InnerSym3_symBasisVec3,
    div_spatialRicciAdjoint3, l2Inner3_zero_right, neg_zero]

theorem diracBracketGrad_eq_zero_of_pureMom {gF gG : PhaseSpace}
    (hF : gF.1 = 0) (hG : gG.1 = 0) :
    diracBracketGrad gF gG = 0 := by
  simp [diracBracketGrad_eq, poissonBracketGrad_def, bracketWithLambda4_def, hF, hG]

/-- Complete involution surface where all six first-class constraint families vanish (`eq36`). -/
def isFirstClassSurface (z : PhaseSpace) : Prop :=
  omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i : Fin 3, omega2Field z i = 0) ∧
    omega6Field z = 0 ∧ omega7Field z = 0 ∧ (∀ i : Fin 3, omega8Field z i = 0)

/-- Weak closure of Frobenius Stage 1 and Stage 2 on `isFirstClassSurface`: all Dirac brackets
between the six constraint families (`eq36`) and `H_c` vanish, and all mutual Dirac brackets
among the six constraint families vanish identically off-shell. -/
theorem frobenius_involution_closed {z : PhaseSpace} (hz : isFirstClassSurface z) :
    (∀ φ, diracBracketGrad (gradOmega0 φ) (gradHamC z) = 0) ∧
    (∀ φ, diracBracketGrad (gradOmega1 φ) (gradHamC z) = 0) ∧
    (∀ i φ, diracBracketGrad (gradOmega2 i φ) (gradHamC z) = 0) ∧
    (∀ φ, diracBracketGrad (gradOmega6 φ) (gradHamC z) = 0) ∧
    (∀ φ, diracBracketGrad (gradOmega7 φ) (gradHamC z) = 0) ∧
    (∀ i φ, diracBracketGrad (gradOmega8 i φ) (gradHamC z) = 0) := by
  rcases hz with ⟨h0, h1, h2, h6, h7, h8⟩
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_, fun i φ ↦ ?_, fun φ ↦ ?_, fun φ ↦ ?_, fun i φ ↦ ?_⟩
  · rw [diracBracket_omega0_hamC, h6]; simp
  · rw [diracBracket_omega1_hamC, h7]; simp
  · rw [diracBracket_omega2_hamC, h8 i]; simp
  · rw [diracBracket_omega6_hamC, h0, h7]; simp
  · rw [diracBracket_omega7_hamC]
    simp only [h8, partial3_zero, Finset.sum_const_zero, l2Inner3_zero_right, mul_zero]
  · exact diracBracket_omega8_hamC i φ z

/-- All 6 constraint families (`gradOmega0`, `gradOmega1`, `gradOmega2`, `gradOmega6`, `gradOmega7`,
`gradOmega8`) are pure momentum gradients (`g.1 = 0`), hence any pair of them has strongly zero
Dirac bracket. -/
theorem constraints_pureMom (φ : 𝓢(Space3, ℝ)) (i : Fin 3) :
    (gradOmega0 φ).1 = 0 ∧ (gradOmega1 φ).1 = 0 ∧ (gradOmega2 i φ).1 = 0 ∧
      (gradOmega6 φ).1 = 0 ∧ (gradOmega7 φ).1 = 0 ∧ (gradOmega8 i φ).1 = 0 := by
  rw [gradOmega0_def, gradOmega1_def, gradOmega2_def, gradOmega6_def, gradOmega7_def,
    gradOmega8_def, gradPiH0_def, gradPiH00_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def realGaussian3 : 𝓢(Space3, ℝ) :=
  (SchwartzMap.gaussian (V := Space3) (b := (1 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

private lemma realGaussian3_apply (x : Space3) :
    realGaussian3 x = Real.exp (-‖x‖ ^ 2) := by
  simp only [realGaussian3, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    neg_mul, one_mul, Complex.reCLM_apply]
  have hof : -(‖x‖ ^ 2 : ℂ) = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hof, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma partial3_2_realGaussian3_basis2 :
    partial3 2 realGaussian3 (space3Basis 2) = -2 * Real.exp (-1) := by
  have hline : partial3 2 realGaussian3 (space3Basis 2) =
      fderiv ℝ (realGaussian3 : Space3 → ℝ) (space3Basis 2) (space3Basis 2) := by
    rw [partial3_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hnorm : ∀ t : ℝ, ‖t • space3Basis 2‖ ^ 2 = t ^ 2 := by
    intro t
    have h1 : ‖space3Basis 2‖ = 1 := by
      simp [space3Basis_def, EuclideanSpace.basisFun_apply]
    rw [norm_smul, h1, Real.norm_eq_abs, mul_one, sq_abs]
  have hcomp : (fun t : ℝ ↦ realGaussian3 (t • space3Basis 2)) =
      fun t : ℝ ↦ Real.exp (-t ^ 2) := by
    ext t
    rw [realGaussian3_apply, hnorm]
  have hd_f : HasDerivAt (fun t : ℝ ↦ realGaussian3 (t • space3Basis 2))
      (fderiv ℝ (realGaussian3 : Space3 → ℝ) (space3Basis 2) (space3Basis 2)) 1 := by
    have hf : HasFDerivAt (⇑realGaussian3)
        (fderiv ℝ (⇑realGaussian3) (space3Basis 2)) ((1 : ℝ) • space3Basis 2) := by
      rw [one_smul]
      exact (realGaussian3.differentiableAt (x := space3Basis 2)).hasFDerivAt
    have hg : HasDerivAt (fun t : ℝ ↦ t • space3Basis 2) (space3Basis 2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (space3Basis 2)
    simpa [Function.comp_def] using hf.comp_hasDerivAt 1 hg
  have hd_e : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * Real.exp (-1)) 1 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * (1 : ℝ) ^ (2 - 1))) 1 :=
      (hasDerivAt_pow 2 (1 : ℝ)).neg
    convert hsq.exp using 1
    ring
  rw [hcomp] at hd_f
  rw [hline, hd_f.unique hd_e]

/-- Non-vacuity of the full primary and secondary constraint surface (`eq19`, `eq36`): there
exists a non-zero phase-space configuration (`z.1.h ≠ 0` and `z.2.k ≠ 0`) satisfying both
`Λ_{(3)} = 0`, `Λ^{(4)} = 0`, and all six first-class constraints `isFirstClassSurface z`. -/
theorem exists_nontrivial_constraintSurface :
    ∃ z : PhaseSpace, z.1.h ≠ 0 ∧ z.2.k ≠ 0 ∧
      omega3Field z = 0 ∧ omega4Field z = 0 ∧ isFirstClassSurface z := by
  let piK : SymTensor3Field :=
    ⟨fun i j ↦ if i = 0 ∧ j = 1 then partial3 2 realGaussian3
        else if i = 1 ∧ j = 0 then partial3 2 realGaussian3
        else if i = 0 ∧ j = 2 then -partial3 1 realGaussian3
        else if i = 2 ∧ j = 0 then -partial3 1 realGaussian3
        else 0,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  let z : PhaseSpace :=
    (⟨0, SymTensor3Field.symBasis 0 0 realGaussian3, 0, 0, 0⟩, ⟨piK, 0, 0, 0, 0⟩)
  have hpi_tr : piK.trace = 0 := by
    simp [SymTensor3Field.trace_apply, Fin.sum_univ_three, piK]
  have hpi_dd : divDivField3 piK = 0 := by
    simp only [divDivField3_def, Fin.sum_univ_three]
    dsimp only [piK]
    ext x
    simp only [Fin.isValue, zero_apply, partial3_zero, add_zero, zero_add, partial3_neg,
      neg_apply, add_apply, and_self, ↓reduceIte, Fin.reduceEq, false_and, and_false]
    rw [partial3_comm 1 0, partial3_comm 2 0, partial3_comm 1 2]
    ring
  have hh_ne : z.1.h ≠ 0 := by
    intro hzero
    have h00 := congrArg (fun A : SymTensor3Field ↦ A.entry 0 0 0) hzero
    simp only [z, SymTensor3Field.symBasis_entry, smul_apply, smul_eq_mul, reduceIte,
      SymTensor3Field.zero_entry, zero_apply, realGaussian3_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero] at h00
    norm_num at h00
  have hpi_ne : z.2.k ≠ 0 := by
    intro hzero
    have h01 := congrArg (fun A : SymTensor3Field ↦ A.entry 0 1 (space3Basis 2)) hzero
    have hval : piK.entry 0 1 (space3Basis 2) = -2 * Real.exp (-1) := by
      dsimp only [piK]
      simp only [Fin.isValue, and_self, ↓reduceIte]
      exact partial3_2_realGaussian3_basis2
    simp only [z, SymTensor3Field.zero_entry, zero_apply, hval] at h01
    have hexp : Real.exp (-1) > 0 := Real.exp_pos (-1)
    linarith
  refine ⟨z, hh_ne, hpi_ne, ?_, ?_, ?_⟩
  · ext i j x; simp [z, omega3Field_entry]
  · simp [z, omega4Field_def]
  · change omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i : Fin 3, omega2Field z i = 0) ∧
      omega6Field z = 0 ∧ omega7Field z = 0 ∧ (∀ i : Fin 3, omega8Field z i = 0)
    rw [omega0Field_apply, omega1Field_apply, omega6Field_apply, omega7Field_apply]
    simp_rw [omega2Field_apply]
    refine ⟨hpi_tr, rfl, fun _ ↦ rfl, map_zero SymTensor3Field.trace, hpi_dd, fun _ ↦ ?_⟩
    simp [z, divField3_def]

end

end Papers.arxiv_2302_07997

end
