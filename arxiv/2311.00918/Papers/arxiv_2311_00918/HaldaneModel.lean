module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Haldane Model, 2D Fourier Transform, and Dirac Cone Estimates

This module formalizes the real-space Haldane bulk and edge Hamiltonians on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^2)$ from Section 5 of Drouot–Zhu, their block-kernel and
short-range bounds (including the $\nu = 1$ disproof and uniform rescaling for $\nu \in (0, 1]$),
the unitary 2D Fourier equivalence onto $L^2(\mathbb{T}^2)^2$, the exact $2 \times 2$ Fourier
symbol matrix, and the Dirac cone / spectral gap bounds under standard Lean axioms.

## Main declarations

- Real-space ops: `e1Vec`, `e2Vec`, `eAB`, `eBA`, `sigmaZ`, `fiberMulOp`, `haldaneH0`,
  `haldaneS`, `haldaneHPos`, `haldaneHNeg`, `haldaneHe`, self-adjointness, and `opBlock` formulas.
- Short-range & scaling: `isShortRange_haldane{HPos,HNeg,He}`, `assumption2_haldaneHe`,
  `not_isShortRange_one_haldaneHPos_one`, `not_assumption2_one_haldaneHe_one`, `haldaneScale`,
  `isShortRange_smul_haldane{HPos,HNeg}`, `assumption2_smul_haldaneHe`.
- Fourier transform & symbol: `TorusL2`, `FourierSpace`, `mFourierLpVol`, `haldaneFourierEquiv`,
  `haldaneOmega`, `haldaneEta`, `haldaneLambda`, `haldaneSymbolMatrix`, `haldaneTorusSymbol`,
  `haldaneFourierSymbolOp`, `haldaneSymbol_sign_check`, Hermitian/determinant/square identities.
- Dirac cone & gaps: `diracPointPlus`, `diracPointMinus`, `haldaneOmega_eq_zero_iff`,
  `exists_pos_haldaneLambda_ge`, `exists_pos_haldaneOmega_ge_dist`, `isSpectralGap_haldane*`,
  `isUnit_haldane*`, `notMem_spectrum_zero_haldane*`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`, Section 5):
`main2.tex:719-736` ($H_0, S, H_\pm$), `main2.tex:754-770` (Fourier symbol),
`main2.tex:777-785` ($H_e$, Assumption 2), `main2.tex:800-868` (`lower_bound_of_lambda`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace lp Matrix

/-! ### 1. Lattice Vectors, Fiber Operators, and Real-Space Haldane Operators -/

/-- Horizontal unit lattice vector $e_1 = (1, 0) \in \mathbb{Z}^2$. -/
def e1Vec : ℤ × ℤ := (1, 0)

theorem e1Vec_def : e1Vec = (1, 0) := by rfl

/-- Vertical unit lattice vector $e_2 = (0, 1) \in \mathbb{Z}^2$. -/
def e2Vec : ℤ × ℤ := (0, 1)

theorem e2Vec_def : e2Vec = (0, 1) := by rfl

/-- Sublattice raising operator $e_{AB} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ on
$\mathbb{C}^2$. -/
def eAB : FiberSpace 2 →L[ℂ] FiberSpace 2 :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 0, 0]

theorem eAB_def : eAB = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 0, 0] := by rfl

private lemma adjoint_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) : adjoint (A * B) = adjoint B * adjoint A := by
  rw [ContinuousLinearMap.mul_def, adjoint_comp, ← ContinuousLinearMap.mul_def]

@[simp] theorem eAB_apply_zero (v : FiberSpace 2) : (eAB v) 0 = v 1 := by
  simp [eAB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem eAB_apply_one (v : FiberSpace 2) : (eAB v) 1 = 0 := by
  simp [eAB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Sublattice lowering operator $e_{BA} = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ on
$\mathbb{C}^2$. -/
def eBA : FiberSpace 2 →L[ℂ] FiberSpace 2 :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 0; 1, 0]

theorem eBA_def : eBA = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 0; 1, 0] := by rfl

@[simp] theorem eBA_apply_zero (v : FiberSpace 2) : (eBA v) 0 = 0 := by
  simp [eBA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem eBA_apply_one (v : FiberSpace 2) : (eBA v) 1 = v 0 := by
  simp [eBA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Pauli matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ on $\mathbb{C}^2$. -/
def sigmaZ : FiberSpace 2 →L[ℂ] FiberSpace 2 :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]

theorem sigmaZ_def :
    sigmaZ = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1] := by rfl

@[simp] theorem sigmaZ_apply_zero (v : FiberSpace 2) : (sigmaZ v) 0 = v 0 := by
  simp [sigmaZ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem sigmaZ_apply_one (v : FiberSpace 2) : (sigmaZ v) 1 = -v 1 := by
  simp [sigmaZ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem adjoint_eAB : adjoint eAB = eBA := by
  rw [eAB_def, eBA_def, ← star_eq_adjoint, ← map_star]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem adjoint_eBA : adjoint eBA = eAB := by rw [← adjoint_eAB, adjoint_adjoint]

theorem isSelfAdjoint_sigmaZ : IsSelfAdjoint sigmaZ := by
  rw [sigmaZ_def, isSelfAdjoint_iff, ← map_star]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma one_le_norm_of_unit_basis (T : FiberSpace 2 →L[ℂ] FiberSpace 2) (j : Fin 2)
    (himg : ‖T (EuclideanSpace.basisFun (Fin 2) ℂ j)‖ ^ 2 = 1) : 1 ≤ ‖T‖ := by
  have h1 : 1 ≤ ‖T (EuclideanSpace.basisFun (Fin 2) ℂ j)‖ :=
    (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by rw [one_pow, himg])
  simpa [(EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one j] using
    h1.trans (T.le_opNorm _)

private lemma fiber_opNorm_le_one (T : FiberSpace 2 →L[ℂ] FiberSpace 2)
    (h : ∀ v : FiberSpace 2, ‖T v 0‖ ^ 2 + ‖T v 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) : ‖T‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simpa only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using h v

theorem norm_eAB : ‖eAB‖ = 1 :=
  le_antisymm (fiber_opNorm_le_one eAB fun _ ↦ by simp)
    (one_le_norm_of_unit_basis eAB 1 <| by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp)

theorem norm_eBA : ‖eBA‖ = 1 := by rw [← adjoint_eAB, LinearIsometryEquiv.norm_map, norm_eAB]

theorem norm_sigmaZ : ‖sigmaZ‖ = 1 :=
  le_antisymm (fiber_opNorm_le_one sigmaZ fun _ ↦ by simp)
    (one_le_norm_of_unit_basis sigmaZ 0 <| by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp)

private theorem norm_eAB_add_eBA_le : ‖eAB + eBA‖ ≤ 1 :=
  fiber_opNorm_le_one (eAB + eBA) fun _ ↦ by simp [add_comm]

/-- Site-constant fiber operator acting on $\ell^2(\mathbb{Z}^2, \mathbb{C}^2)$ by applying
$T : \mathbb{C}^2 \to \mathbb{C}^2$ at each lattice site. -/
def fiberMulOp (T : FiberSpace 2 →L[ℂ] FiberSpace 2) : LatticeL2 2 →L[ℂ] LatticeL2 2 :=
  lp.mapCLM 2 (fun _ : ℤ × ℤ ↦ T) (norm_nonneg T) (fun _ ↦ le_rfl)

theorem fiberMulOp_def (T : FiberSpace 2 →L[ℂ] FiberSpace 2) :
    fiberMulOp T = lp.mapCLM 2 (fun _ : ℤ × ℤ ↦ T) (norm_nonneg T) (fun _ ↦ le_rfl) := by rfl

@[simp] theorem fiberMulOp_apply (T : FiberSpace 2 →L[ℂ] FiberSpace 2) (u : LatticeL2 2)
    (x : ℤ × ℤ) : fiberMulOp T u x = T (u x) := by rfl

@[simp] theorem fiberMulOp_single (T : FiberSpace 2 →L[ℂ] FiberSpace 2) (y : ℤ × ℤ)
    (v : FiberSpace 2) : fiberMulOp T (lp.single 2 y v) = lp.single 2 y (T v) :=
  fiberMulOp_def T ▸ lp.mapCLM_single _ (norm_nonneg T) (fun _ ↦ le_rfl) y v

@[simp] theorem adjoint_fiberMulOp (T : FiberSpace 2 →L[ℂ] FiberSpace 2) :
    adjoint (fiberMulOp T) = fiberMulOp (adjoint T) := by
  rw [fiberMulOp_def, fiberMulOp_def]; exact lp.adjoint_mapCLM _ _ _ _ _

theorem norm_fiberMulOp (T : FiberSpace 2 →L[ℂ] FiberSpace 2) : ‖fiberMulOp T‖ = ‖T‖ := by
  rw [fiberMulOp_def, lp.norm_mapCLM, ciSup_const]

theorem commute_translateOp_fiberMulOp (m : ℤ × ℤ) (T : FiberSpace 2 →L[ℂ] FiberSpace 2) :
    translateOp 2 m * fiberMulOp T = fiberMulOp T * translateOp 2 m := by
  ext1 u; refine lp.ext (funext fun x ↦ ?_); simp [ContinuousLinearMap.mul_def, translateOp_apply]

/-- Nearest-neighbor Wallace Hamiltonian $H_0$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^2)$. -/
def haldaneH0 : LatticeL2 2 →L[ℂ] LatticeL2 2 :=
  (1 + translateOp 2 e1Vec + translateOp 2 e2Vec) * fiberMulOp eAB +
    (1 + translateOp 2 (-e1Vec) + translateOp 2 (-e2Vec)) * fiberMulOp eBA

theorem haldaneH0_def :
    haldaneH0 = (1 + translateOp 2 e1Vec + translateOp 2 e2Vec) * fiberMulOp eAB +
      (1 + translateOp 2 (-e1Vec) + translateOp 2 (-e2Vec)) * fiberMulOp eBA := by rfl

@[simp] theorem haldaneH0_apply_zero (ψ : LatticeL2 2) (n : ℤ × ℤ) :
    (haldaneH0 ψ n) 0 = ψ n 1 + ψ (n - e1Vec) 1 + ψ (n - e2Vec) 1 := by
  rw [haldaneH0_def]; simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]

@[simp] theorem haldaneH0_apply_one (ψ : LatticeL2 2) (n : ℤ × ℤ) :
    (haldaneH0 ψ n) 1 = ψ n 0 + ψ (n + e1Vec) 0 + ψ (n + e2Vec) 0 := by
  rw [haldaneH0_def]
  simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def, sub_neg_eq_add]

/-- Next-nearest-neighbor Haldane complex-hopping operator $S(s)$ on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^2)$. -/
def haldaneS (s : ℝ) : LatticeL2 2 →L[ℂ] LatticeL2 2 :=
  ((s : ℂ) * Complex.I) •
    ((translateOp 2 (-e1Vec) - translateOp 2 e1Vec + translateOp 2 e2Vec -
        translateOp 2 (-e2Vec) + translateOp 2 (e1Vec - e2Vec) -
        translateOp 2 (e2Vec - e1Vec)) * fiberMulOp sigmaZ)

theorem haldaneS_def (s : ℝ) :
    haldaneS s = ((s : ℂ) * Complex.I) •
      ((translateOp 2 (-e1Vec) - translateOp 2 e1Vec + translateOp 2 e2Vec -
          translateOp 2 (-e2Vec) + translateOp 2 (e1Vec - e2Vec) -
          translateOp 2 (e2Vec - e1Vec)) * fiberMulOp sigmaZ) := by rfl

private lemma sub_sub_swap (a b c : ℤ × ℤ) : a - (b - c) = a + c - b := by abel

@[simp] theorem haldaneS_apply_zero (s : ℝ) (ψ : LatticeL2 2) (n : ℤ × ℤ) :
    (haldaneS s ψ n) 0 = ((s : ℂ) * Complex.I) * (ψ (n + e1Vec) 0 - ψ (n - e1Vec) 0 +
      ψ (n - e2Vec) 0 - ψ (n + e2Vec) 0 + ψ (n + e2Vec - e1Vec) 0 -
      ψ (n + e1Vec - e2Vec) 0) := by
  rw [haldaneS_def, smul_apply, lp.coeFn_smul, Pi.smul_apply]
  simp [ContinuousLinearMap.mul_def, sub_neg_eq_add, sub_sub_swap]

@[simp] theorem haldaneS_apply_one (s : ℝ) (ψ : LatticeL2 2) (n : ℤ × ℤ) :
    (haldaneS s ψ n) 1 = ((s : ℂ) * Complex.I) * (-ψ (n + e1Vec) 1 + ψ (n - e1Vec) 1 -
      ψ (n - e2Vec) 1 + ψ (n + e2Vec) 1 - ψ (n + e2Vec - e1Vec) 1 +
      ψ (n + e1Vec - e2Vec) 1) := by
  rw [haldaneS_def, smul_apply, lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1; simp [ContinuousLinearMap.mul_def, sub_neg_eq_add, sub_sub_swap]; ring

/-- Interior bulk Haldane Hamiltonian $H_+ = H_0 + S(s)$. -/
def haldaneHPos (s : ℝ) : LatticeL2 2 →L[ℂ] LatticeL2 2 := haldaneH0 + haldaneS s

theorem haldaneHPos_def (s : ℝ) : haldaneHPos s = haldaneH0 + haldaneS s := by rfl

/-- Exterior bulk Haldane Hamiltonian $H_- = H_0 - S(s)$. -/
def haldaneHNeg (s : ℝ) : LatticeL2 2 →L[ℂ] LatticeL2 2 := haldaneH0 - haldaneS s

theorem haldaneHNeg_def (s : ℝ) : haldaneHNeg s = haldaneH0 - haldaneS s := by rfl

/-- Haldane interface operator $H_e = H_+ - 2\,\mathbf{1}_{\Omega^c} S(s) \mathbf{1}_{\Omega^c}$
agreeing with $H_+$ on $\Omega$ and $H_-$ on $\Omega^c$. -/
def haldaneHe (s : ℝ) (Ω : Set (ℤ × ℤ)) : LatticeL2 2 →L[ℂ] LatticeL2 2 :=
  haldaneHPos s - (2 : ℂ) • (indOp 2 Ωᶜ * haldaneS s * indOp 2 Ωᶜ)

theorem haldaneHe_def (s : ℝ) (Ω : Set (ℤ × ℤ)) :
    haldaneHe s Ω = haldaneHPos s - (2 : ℂ) • (indOp 2 Ωᶜ * haldaneS s * indOp 2 Ωᶜ) := by rfl

theorem isSelfAdjoint_haldaneH0 : IsSelfAdjoint haldaneH0 := by
  rw [isSelfAdjoint_iff', haldaneH0_def, map_add, adjoint_mul, adjoint_mul, adjoint_fiberMulOp,
    adjoint_fiberMulOp, adjoint_eAB, adjoint_eBA]
  simp only [map_add, adjoint_one, adjoint_translateOp, neg_neg, mul_add, add_mul, one_mul,
    mul_one, ← commute_translateOp_fiberMulOp]; abel

theorem isSelfAdjoint_haldaneS (s : ℝ) : IsSelfAdjoint (haldaneS s) := by
  rw [isSelfAdjoint_iff', haldaneS_def, map_smulₛₗ, adjoint_mul, adjoint_fiberMulOp,
    isSelfAdjoint_iff'.1 isSelfAdjoint_sigmaZ]
  simp only [map_add, map_sub, adjoint_translateOp, neg_neg, neg_sub, mul_sub, mul_add, sub_mul,
    add_mul, ← commute_translateOp_fiberMulOp]
  rw [show starRingEnd ℂ ((s : ℂ) * Complex.I) = -((s : ℂ) * Complex.I) by
    simp [map_mul, Complex.conj_ofReal], neg_smul, ← smul_neg]
  congr 1; abel

theorem isSelfAdjoint_haldaneHPos (s : ℝ) : IsSelfAdjoint (haldaneHPos s) := by
  rw [isSelfAdjoint_iff', haldaneHPos_def, map_add, isSelfAdjoint_iff'.1 isSelfAdjoint_haldaneH0,
    isSelfAdjoint_iff'.1 (isSelfAdjoint_haldaneS s)]

theorem isSelfAdjoint_haldaneHNeg (s : ℝ) : IsSelfAdjoint (haldaneHNeg s) := by
  rw [isSelfAdjoint_iff', haldaneHNeg_def, map_sub, isSelfAdjoint_iff'.1 isSelfAdjoint_haldaneH0,
    isSelfAdjoint_iff'.1 (isSelfAdjoint_haldaneS s)]

theorem isSelfAdjoint_haldaneHe (s : ℝ) (Ω : Set (ℤ × ℤ)) : IsSelfAdjoint (haldaneHe s Ω) := by
  rw [isSelfAdjoint_iff', haldaneHe_def, map_sub,
    isSelfAdjoint_iff'.1 (isSelfAdjoint_haldaneHPos s), map_smulₛₗ, adjoint_mul, adjoint_mul,
    isSelfAdjoint_iff'.1 (isStarProjection_indOp 2 Ωᶜ).isSelfAdjoint,
    isSelfAdjoint_iff'.1 (isSelfAdjoint_haldaneS s), mul_assoc, map_ofNat]

theorem norm_haldaneS_le (s : ℝ) : ‖haldaneS s‖ ≤ 6 * |s| := by
  have hT (m : ℤ × ℤ) : ‖translateOp 2 m‖ ≤ 1 :=
    translateOp_def 2 m ▸ LinearIsometry.norm_toContinuousLinearMap_le _
  rw [haldaneS_def, norm_smul, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, mul_comm 6 |s|]
  refine mul_le_mul_of_nonneg_left ((opNorm_comp_le _ (fiberMulOp sigmaZ)).trans ?_)
    (abs_nonneg s)
  rw [norm_fiberMulOp, norm_sigmaZ, mul_one]
  exact ((norm_sub_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
    ((norm_sub_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
      ((norm_sub_le _ _).trans <| add_le_add (hT _) (hT _)) (hT _)) (hT _)) (hT _))
    (hT _)).trans_eq (by norm_num)

theorem opBlock_fiberMulOp (T : FiberSpace 2 →L[ℂ] FiberSpace 2) (x y : ℤ × ℤ) :
    opBlock (fiberMulOp T) x y = if x = y then T else 0 := by
  ext1 v; rw [opBlock_apply, fiberMulOp_single]; split_ifs with h
  · rw [h, lp.single_apply_self]
  · rw [lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace 2) 2 y (T v) h, zero_apply]

theorem opBlock_translateOp_mul_fiberMulOp (m : ℤ × ℤ)
    (T : FiberSpace 2 →L[ℂ] FiberSpace 2) (x y : ℤ × ℤ) :
    opBlock (translateOp 2 m * fiberMulOp T) x y = if x - y = m then T else 0 := by
  ext1 v; simp only [opBlock_apply, ContinuousLinearMap.mul_def, comp_apply, fiberMulOp_single,
    translateOp_apply]
  split_ifs with h
  · rw [show x - m = y by rw [← h]; abel, lp.single_apply_self]
  · rw [lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace 2) 2 y (T v)
      (fun hxy ↦ h (by rw [← hxy]; abel)), zero_apply]

theorem opBlock_haldaneH0 (x y : ℤ × ℤ) :
    opBlock haldaneH0 x y =
      ((if x = y then eAB else 0) + (if x - y = e1Vec then eAB else 0) +
          (if x - y = e2Vec then eAB else 0)) +
        ((if x = y then eBA else 0) + (if x - y = -e1Vec then eBA else 0) +
          (if x - y = -e2Vec then eBA else 0)) := by
  rw [haldaneH0_def]
  simp only [add_mul, one_mul, opBlock_add, opBlock_fiberMulOp,
    opBlock_translateOp_mul_fiberMulOp]

theorem opBlock_haldaneS (s : ℝ) (x y : ℤ × ℤ) :
    opBlock (haldaneS s) x y =
      ((s : ℂ) * Complex.I) •
        ((if x - y = -e1Vec then sigmaZ else 0) - (if x - y = e1Vec then sigmaZ else 0) +
          (if x - y = e2Vec then sigmaZ else 0) - (if x - y = -e2Vec then sigmaZ else 0) +
          (if x - y = e1Vec - e2Vec then sigmaZ else 0) -
          (if x - y = e2Vec - e1Vec then sigmaZ else 0)) := by
  rw [haldaneS_def]; simp only [sub_mul, add_mul, opBlock_smul, opBlock_sub, opBlock_add,
    opBlock_translateOp_mul_fiberMulOp]

@[simp] theorem opBlock_haldaneHPos (s : ℝ) (x y : ℤ × ℤ) :
    opBlock (haldaneHPos s) x y = opBlock haldaneH0 x y + opBlock (haldaneS s) x y := by
  rw [haldaneHPos_def, opBlock_add]

@[simp] theorem opBlock_haldaneHNeg (s : ℝ) (x y : ℤ × ℤ) :
    opBlock (haldaneHNeg s) x y = opBlock haldaneH0 x y - opBlock (haldaneS s) x y := by
  rw [haldaneHNeg_def, opBlock_sub]

theorem interfaceError_haldaneHe (s : ℝ) (Ω : Set (ℤ × ℤ)) :
    interfaceError (haldaneHPos s) (haldaneHNeg s) (haldaneHe s Ω) Ω =
      indOp 2 Ω * haldaneHPos s * indOp 2 Ωᶜ + indOp 2 Ωᶜ * haldaneHPos s * indOp 2 Ω := by
  rw [interfaceError_def, haldaneHe_def]
  have h1 := congrArg (fun X ↦ X * haldaneHPos s * X) (indOp_add_indOp_compl 2 Ω)
  simp only [one_mul, mul_one, add_mul, mul_add] at h1
  rw [show haldaneHNeg s = haldaneHPos s - (2 : ℂ) • haldaneS s by
    rw [haldaneHPos_def, haldaneHNeg_def]; module]
  nth_rw 1 [← h1]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; abel

theorem opBlock_interfaceError_haldaneHe (s : ℝ) (Ω : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    opBlock (interfaceError (haldaneHPos s) (haldaneHNeg s) (haldaneHe s Ω) Ω) x y =
      (Ω.indicator (1 : ℤ × ℤ → ℂ) x * Ωᶜ.indicator (1 : ℤ × ℤ → ℂ) y +
        Ωᶜ.indicator (1 : ℤ × ℤ → ℂ) x * Ω.indicator (1 : ℤ × ℤ → ℂ) y) •
        opBlock (haldaneHPos s) x y := by
  rw [interfaceError_haldaneHe, opBlock_add, mul_assoc, mul_assoc, opBlock_indOp_mul,
    opBlock_mul_indOp, opBlock_indOp_mul, opBlock_mul_indOp]; module

theorem opBlock_haldaneHe (s : ℝ) (Ω : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    opBlock (haldaneHe s Ω) x y = opBlock haldaneH0 x y +
      (1 - (2 : ℂ) * Ωᶜ.indicator (1 : ℤ × ℤ → ℂ) x * Ωᶜ.indicator (1 : ℤ × ℤ → ℂ) y) •
        opBlock (haldaneS s) x y := by
  rw [haldaneHe_def, opBlock_sub, opBlock_haldaneHPos, opBlock_smul, mul_assoc,
    opBlock_indOp_mul, opBlock_mul_indOp, add_sub_assoc]; congr 1; module

/-! ### 2. Short-Range Bounds, $\nu = 1$ Disproof, and Uniform Rescaling -/

private theorem norm_haldaneSigned_self {s : ℝ} {σ : ℂ} (x : ℤ × ℤ) :
    ‖opBlock haldaneH0 x x + σ • opBlock (haldaneS s) x x‖ ≤ 1 := by
  rw [opBlock_haldaneS, opBlock_haldaneH0, sub_self, e1Vec_def, e2Vec_def]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_sub, Prod.snd_sub, ↓reduceIte]; norm_num; exact norm_eAB_add_eBA_le

private lemma norm_opBlock_haldaneS_le {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (x y : ℤ × ℤ) :
    ‖opBlock (haldaneS s) x y‖ ≤ 1 := by
  rw [opBlock_haldaneS, norm_smul, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos hs.1, e1Vec_def, e2Vec_def]
  simp only [Prod.neg_mk, Prod.mk_sub_mk, sub_zero, zero_sub]
  refine (mul_le_mul hs.2 ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  by_cases h1 : x - y = (-1, 0); · simp [h1, norm_sigmaZ]
  by_cases h2 : x - y = (1, 0); · simp [h2, norm_sigmaZ]
  by_cases h3 : x - y = (0, 1); · simp [h3, norm_sigmaZ]
  by_cases h4 : x - y = (0, -1); · simp [h4, norm_sigmaZ]
  by_cases h5 : x - y = (1, -1); · simp [h5, norm_sigmaZ]
  by_cases h6 : x - y = (-1, 1) <;> simp [h1, h2, h3, h4, h5, h6, norm_sigmaZ]

private lemma norm_smul_haldaneS_le {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {σ : ℂ} (hσ : ‖σ‖ ≤ 1)
    (x y : ℤ × ℤ) : ‖σ • opBlock (haldaneS s) x y‖ ≤ 1 :=
  (norm_smul σ _).trans_le <| (mul_le_mul hσ (norm_opBlock_haldaneS_le hs x y)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem norm_haldaneSigned_l1Dist_one {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {σ : ℂ}
    (hσ : ‖σ‖ ≤ 1) {x y : ℤ × ℤ} (hxy : l1Dist x y = 1) :
    ‖opBlock haldaneH0 x y + σ • opBlock (haldaneS s) x y‖ ≤ 2 := by
  have hH0 : ‖opBlock haldaneH0 x y‖ ≤ 1 := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    rw [l1Dist_def, l1Norm_def, Prod.mk_sub_mk] at hxy
    have hn : (x1 - y1).natAbs + (x2 - y2).natAbs = 1 := by exact_mod_cast hxy
    have hne : ¬ (x1 = y1 ∧ x2 = y2) := by omega
    rw [opBlock_haldaneH0, e1Vec_def, e2Vec_def]
    rcases (by omega : x1 - y1 = 1 ∧ x2 - y2 = 0 ∨ x1 - y1 = -1 ∧ x2 - y2 = 0 ∨
        x1 - y1 = 0 ∧ x2 - y2 = 1 ∨ x1 - y1 = 0 ∧ x2 - y2 = -1) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · simp [Prod.ext_iff, hne, h1, h2, norm_eAB, norm_eBA]
  exact (norm_add_le _ _).trans
    ((add_le_add hH0 (norm_smul_haldaneS_le hs hσ x y)).trans_eq (by norm_num))

private lemma sub_ne_of_lt {x y m : ℤ × ℤ} {k : ℝ} (hm : (l1Norm m : ℝ) ≤ k)
    (hlt : k < l1Dist x y) : x - y ≠ m := fun h ↦ by rw [l1Dist_def, h] at hlt; linarith

private lemma opBlock_haldaneH0_eq_zero_of_one_lt_l1Dist {x y : ℤ × ℤ} (hxy : 1 < l1Dist x y) :
    opBlock haldaneH0 x y = 0 := by
  have hne : x ≠ y := fun h ↦ by subst h; linarith [l1Dist_self x]
  have hn (m : ℤ × ℤ) (hm : l1Norm m ≤ 1) : x - y ≠ m := sub_ne_of_lt (by exact_mod_cast hm) hxy
  simp [opBlock_haldaneH0, hne, hn e1Vec (by simp [e1Vec_def, l1Norm_def]),
    hn e2Vec (by simp [e2Vec_def, l1Norm_def]), hn (-e1Vec) (by simp [e1Vec_def, l1Norm_def]),
    hn (-e2Vec) (by simp [e2Vec_def, l1Norm_def])]

private theorem norm_haldaneSigned_l1Dist_two {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {σ : ℂ}
    (hσ : ‖σ‖ ≤ 1) {x y : ℤ × ℤ} (hxy : l1Dist x y = 2) :
    ‖opBlock haldaneH0 x y + σ • opBlock (haldaneS s) x y‖ ≤ 1 := by
  rw [opBlock_haldaneH0_eq_zero_of_one_lt_l1Dist (by linarith), zero_add]
  exact norm_smul_haldaneS_le hs hσ x y

private theorem haldaneSigned_eq_zero_of_two_lt_l1Dist {s : ℝ} (σ : ℂ) {x y : ℤ × ℤ}
    (hxy : 2 < l1Dist x y) : opBlock haldaneH0 x y + σ • opBlock (haldaneS s) x y = 0 := by
  have hn (m : ℤ × ℤ) (hm : l1Norm m ≤ 2) : x - y ≠ m := sub_ne_of_lt (by exact_mod_cast hm) hxy
  simp [opBlock_haldaneH0_eq_zero_of_one_lt_l1Dist (by linarith), opBlock_haldaneS,
    hn (-e1Vec) (by simp [e1Vec_def, l1Norm_def]), hn e1Vec (by simp [e1Vec_def, l1Norm_def]),
    hn e2Vec (by simp [e2Vec_def, l1Norm_def]), hn (-e2Vec) (by simp [e2Vec_def, l1Norm_def]),
    hn (e1Vec - e2Vec) (by simp [e1Vec_def, e2Vec_def, l1Norm_def]),
    hn (e2Vec - e1Vec) (by simp [e1Vec_def, e2Vec_def, l1Norm_def])]

theorem norm_opBlock_haldaneHPos_self_le {s : ℝ} (_hs : s ∈ Set.Ioc 0 1) (x : ℤ × ℤ) :
    ‖opBlock (haldaneHPos s) x x‖ ≤ 1 := by simpa using norm_haldaneSigned_self (σ := 1) x

theorem norm_opBlock_haldaneHPos_of_l1Dist_eq_one {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    {x y : ℤ × ℤ} (hxy : l1Dist x y = 1) : ‖opBlock (haldaneHPos s) x y‖ ≤ 2 := by
  simpa using norm_haldaneSigned_l1Dist_one hs (σ := 1) (by norm_num) hxy

theorem norm_opBlock_haldaneHPos_of_l1Dist_eq_two {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    {x y : ℤ × ℤ} (hxy : l1Dist x y = 2) : ‖opBlock (haldaneHPos s) x y‖ ≤ 1 := by
  simpa using norm_haldaneSigned_l1Dist_two hs (σ := 1) (by norm_num) hxy

theorem opBlock_haldaneHPos_eq_zero_of_two_lt_l1Dist (s : ℝ) {x y : ℤ × ℤ}
    (hxy : 2 < l1Dist x y) : opBlock (haldaneHPos s) x y = 0 := by
  simpa using haldaneSigned_eq_zero_of_two_lt_l1Dist (s := s) 1 hxy

theorem norm_opBlock_haldaneHNeg_self_le {s : ℝ} (_hs : s ∈ Set.Ioc 0 1) (x : ℤ × ℤ) :
    ‖opBlock (haldaneHNeg s) x x‖ ≤ 1 := by
  rw [opBlock_haldaneHNeg, sub_eq_add_neg, ← neg_one_smul ℂ]; exact norm_haldaneSigned_self x

theorem norm_opBlock_haldaneHNeg_of_l1Dist_eq_one {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    {x y : ℤ × ℤ} (hxy : l1Dist x y = 1) : ‖opBlock (haldaneHNeg s) x y‖ ≤ 2 := by
  rw [opBlock_haldaneHNeg, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact norm_haldaneSigned_l1Dist_one hs (by norm_num) hxy

theorem norm_opBlock_haldaneHNeg_of_l1Dist_eq_two {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    {x y : ℤ × ℤ} (hxy : l1Dist x y = 2) : ‖opBlock (haldaneHNeg s) x y‖ ≤ 1 := by
  rw [opBlock_haldaneHNeg, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact norm_haldaneSigned_l1Dist_two hs (by norm_num) hxy

theorem opBlock_haldaneHNeg_eq_zero_of_two_lt_l1Dist (s : ℝ) {x y : ℤ × ℤ}
    (hxy : 2 < l1Dist x y) : opBlock (haldaneHNeg s) x y = 0 := by
  rw [opBlock_haldaneHNeg, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact haldaneSigned_eq_zero_of_two_lt_l1Dist (-1) hxy

private theorem quarter_bounds {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 4) :
    (1 : ℝ) ≤ ν⁻¹ * Real.exp (-2 * ν * 0) ∧ (2 : ℝ) ≤ ν⁻¹ * Real.exp (-2 * ν * 1) ∧
      (1 : ℝ) ≤ ν⁻¹ * Real.exp (-2 * ν * 2) := by
  have hbd {r m : ℝ} (hr : 0 ≤ r) (hm : m ≤ 4 * Real.exp (-r / 2)) :
      m ≤ ν⁻¹ * Real.exp (-2 * ν * r) := hm.trans (mul_le_mul
    ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hν0).mpr (by linarith))
    (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (inv_nonneg.mpr hν0.le))
  have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    (by rw [← Real.exp_nat_mul]; norm_num; exact (lt_trans Real.exp_one_lt_d9 (by norm_num)).le)
  refine ⟨hbd le_rfl (by norm_num), hbd zero_le_one ?_, hbd (by norm_num) ?_⟩ <;>
    [rw [neg_div]; rw [show (-2 / 2 : ℝ) = -1 by norm_num]] <;>
    rw [Real.exp_neg, ← one_div, mul_one_div, le_div_iff₀ (Real.exp_pos _)] <;>
    linarith [Real.exp_one_lt_d9]

private lemma l1Norm_pos_of_ne {x y : ℤ × ℤ} (h : x ≠ y) : 0 < l1Norm (x - y) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rw [l1Norm_def, Prod.mk_sub_mk]; dsimp
  exact Nat.pos_of_ne_zero fun hz ↦ h (Prod.ext (by omega) (by omega))

private theorem isShortRange_haldaneSigned_scaled {ν s c : ℝ} (hν0 : 0 < ν) (hc0 : 0 ≤ c)
    (hs : s ∈ Set.Ioc 0 1) (hc : c * 1 ≤ ν⁻¹ * Real.exp (-2 * ν * 0) ∧
      c * 2 ≤ ν⁻¹ * Real.exp (-2 * ν * 1) ∧ c * 1 ≤ ν⁻¹ * Real.exp (-2 * ν * 2))
    (H : LatticeL2 2 →L[ℂ] LatticeL2 2) (hblock : ∀ x y : ℤ × ℤ, ∃ σ : ℂ, ‖σ‖ ≤ 1 ∧
      opBlock H x y = opBlock haldaneH0 x y + σ • opBlock (haldaneS s) x y) :
    IsShortRange ν ((c : ℂ) • H) := by
  rw [isShortRange_iff]; intro x y; obtain ⟨σ, hσ, hEq⟩ := hblock x y
  rw [opBlock_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, hEq]
  rcases (by omega : l1Norm (x - y) = 0 ∨ l1Norm (x - y) = 1 ∨ l1Norm (x - y) = 2 ∨
      2 < l1Norm (x - y)) with h0 | h1 | h2 | hgt
  · obtain rfl : x = y := by_contra fun hne ↦ by have := l1Norm_pos_of_ne hne; omega
    rw [l1Dist_self]; exact (mul_le_mul_of_nonneg_left (norm_haldaneSigned_self _) hc0).trans hc.1
  · have hd : l1Dist x y = 1 := by rw [l1Dist_def, h1, Nat.cast_one]
    rw [hd]; exact (mul_le_mul_of_nonneg_left
      (norm_haldaneSigned_l1Dist_one hs hσ hd) hc0).trans hc.2.1
  · have hd : l1Dist x y = 2 := by rw [l1Dist_def, h2]; norm_num
    rw [hd]; exact (mul_le_mul_of_nonneg_left
      (norm_haldaneSigned_l1Dist_two hs hσ hd) hc0).trans hc.2.2
  · rw [haldaneSigned_eq_zero_of_two_lt_l1Dist σ (by rw [l1Dist_def]; exact_mod_cast hgt),
      norm_zero, mul_zero]; positivity

private theorem isShortRange_haldaneSigned {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 4)
    (hs : s ∈ Set.Ioc 0 1) (H : LatticeL2 2 →L[ℂ] LatticeL2 2)
    (hblock : ∀ x y : ℤ × ℤ, ∃ σ : ℂ, ‖σ‖ ≤ 1 ∧
      opBlock H x y = opBlock haldaneH0 x y + σ • opBlock (haldaneS s) x y) :
    IsShortRange ν H := by
  simpa using isShortRange_haldaneSigned_scaled hν0 zero_le_one hs
    (by simpa using quarter_bounds hν0 hν1) H hblock

theorem isShortRange_haldaneHPos {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 4)
    (hs : s ∈ Set.Ioc 0 1) : IsShortRange ν (haldaneHPos s) :=
  isShortRange_haldaneSigned hν0 hν1 hs (haldaneHPos s) fun _ _ ↦
    ⟨1, by norm_num, by rw [opBlock_haldaneHPos, one_smul]⟩

theorem isShortRange_haldaneHNeg {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 4)
    (hs : s ∈ Set.Ioc 0 1) : IsShortRange ν (haldaneHNeg s) :=
  isShortRange_haldaneSigned hν0 hν1 hs (haldaneHNeg s) fun _ _ ↦
    ⟨-1, by norm_num, by rw [opBlock_haldaneHNeg]; module⟩

private lemma haldaneHe_opBlock_witness (s : ℝ) (Ω : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    ∃ σ : ℂ, ‖σ‖ ≤ 1 ∧ opBlock (haldaneHe s Ω) x y =
      opBlock haldaneH0 x y + σ • opBlock (haldaneS s) x y := by
  refine ⟨1 - (2 : ℂ) * Ωᶜ.indicator (1 : ℤ × ℤ → ℂ) x * Ωᶜ.indicator (1 : ℤ × ℤ → ℂ) y, ?_,
    opBlock_haldaneHe s Ω x y⟩
  by_cases hx : x ∈ Ωᶜ <;> by_cases hy : y ∈ Ωᶜ <;> simp [hx, hy]; norm_num

theorem isShortRange_haldaneHe {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 4)
    (hs : s ∈ Set.Ioc 0 1) (Ω : Set (ℤ × ℤ)) : IsShortRange ν (haldaneHe s Ω) :=
  isShortRange_haldaneSigned hν0 hν1 hs (haldaneHe s Ω) (haldaneHe_opBlock_witness s Ω)

private lemma exists_mem_latticeBoundary_of_opp_l1Dist_le_two {Ω : Set (ℤ × ℤ)} {x y : ℤ × ℤ}
    (hx : x ∈ Ω) (hy : y ∈ Ωᶜ) (hdist : l1Norm (x - y) ≤ 2) :
    ∃ b ∈ latticeBoundary Ω, l1Dist x b ≤ 1 := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  rw [l1Norm_def, Prod.mk_sub_mk] at hdist; dsimp at hdist; rw [latticeBoundary_def]
  let z : ℤ × ℤ := (y1, y2) + if 0 < x1 - y1 then (1, 0) else if x1 - y1 < 0 then (-1, 0)
    else if 0 < x2 - y2 then (0, 1) else (0, -1)
  have hzy : l1Dist z (y1, y2) = 1 := by
    rw [l1Dist_def, l1Norm_def]; dsimp [z]; split_ifs <;> norm_num
  have hxz : l1Dist (x1, x2) z ≤ 1 := by
    rw [l1Dist_def, l1Norm_def]; norm_cast; dsimp [z]; split_ifs <;> omega
  by_cases hz : z ∈ Ω
  · exact ⟨z, .inl ⟨hz, fun hs ↦ hy (hs <| by
      rw [mem_l1Ball_iff, l1Dist_comm]; exact hzy.le)⟩, hxz⟩
  · exact ⟨(x1, x2), .inl ⟨hx, fun hs ↦ hz (hs <| by
      rw [mem_l1Ball_iff, l1Dist_comm]; exact hxz)⟩, by simp [l1Dist_self]⟩

private lemma haldaneHe_interface_opp_le {ν s c : ℝ} (hν0 : 0 < ν) (hc0 : 0 ≤ c)
    (hs : s ∈ Set.Ioc 0 1) (hc1 : c * 2 ≤ ν⁻¹ * Real.exp (-2 * ν * 1))
    (hc2 : c * 1 ≤ ν⁻¹ * Real.exp (-2 * ν * 2)) (Ω : Set (ℤ × ℤ)) {x y : ℤ × ℤ}
    (hx : x ∈ Ω) (hy : y ∈ Ωᶜ) :
    c * ‖opBlock (haldaneHPos s) x y‖ ≤ ν⁻¹ * expNegTwoMulEdist ν x (latticeBoundary Ω) := by
  by_cases hgt : 2 < l1Dist x y
  · rw [opBlock_haldaneHPos_eq_zero_of_two_lt_l1Dist s hgt, norm_zero, mul_zero]
    exact mul_nonneg (inv_nonneg.2 hν0.le) (expNegTwoMulEdist_nonneg _ _ _)
  · have hpos := l1Norm_pos_of_ne fun (h : x = y) ↦ hy (h ▸ hx)
    have hle : l1Norm (x - y) ≤ 2 := by rw [l1Dist_def] at hgt; exact_mod_cast not_lt.1 hgt
    obtain ⟨b, hbmem, hbx⟩ := exists_mem_latticeBoundary_of_opp_l1Dist_le_two hx hy hle
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.2 (show -2 * ν * 1 ≤ -2 * ν * l1Dist x b by nlinarith)).trans
        (exp_le_expNegTwoMulEdist_of_mem hν0.le hbmem)) (inv_nonneg.2 hν0.le))
    rcases (by omega : l1Norm (x - y) = 1 ∨ l1Norm (x - y) = 2) with h1 | h2
    · exact (mul_le_mul_of_nonneg_left (norm_opBlock_haldaneHPos_of_l1Dist_eq_one hs <| by
        rw [l1Dist_def, h1, Nat.cast_one]) hc0).trans hc1
    · exact (mul_le_mul_of_nonneg_left (norm_opBlock_haldaneHPos_of_l1Dist_eq_two hs <| by
        rw [l1Dist_def, h2]; norm_num) hc0).trans (hc2.trans <| mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith)) (inv_nonneg.2 hν0.le))

private theorem assumption2_haldaneHe_scaled {ν s c : ℝ} (hν0 : 0 < ν) (hc0 : 0 ≤ c)
    (hs : s ∈ Set.Ioc 0 1) (hc : c * 1 ≤ ν⁻¹ * Real.exp (-2 * ν * 0) ∧
      c * 2 ≤ ν⁻¹ * Real.exp (-2 * ν * 1) ∧ c * 1 ≤ ν⁻¹ * Real.exp (-2 * ν * 2))
    (Ω : Set (ℤ × ℤ)) : Assumption2 ν ((c : ℂ) • haldaneHPos s)
      ((c : ℂ) • haldaneHNeg s) ((c : ℂ) • haldaneHe s Ω) Ω := by
  refine ⟨?_, isShortRange_haldaneSigned_scaled hν0 hc0 hs hc (haldaneHe s Ω)
      (haldaneHe_opBlock_witness s Ω), fun x y ↦ ?_⟩
  · rw [isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_ofReal,
      isSelfAdjoint_iff'.1 (isSelfAdjoint_haldaneHe s Ω)]
  · have hI : interfaceError ((c : ℂ) • haldaneHPos s) ((c : ℂ) • haldaneHNeg s)
        ((c : ℂ) • haldaneHe s Ω) Ω =
        (c : ℂ) • interfaceError (haldaneHPos s) (haldaneHNeg s) (haldaneHe s Ω) Ω := by
      simp only [interfaceError_def, mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [hI, opBlock_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0,
      opBlock_interfaceError_haldaneHe, norm_smul]
    have hnn : 0 ≤ ν⁻¹ * expNegTwoMulEdist ν x (latticeBoundary Ω) :=
      mul_nonneg (inv_nonneg.2 hν0.le) (expNegTwoMulEdist_nonneg _ _ _)
    by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
    · simpa [hx, hy] using hnn
    · simpa [hx, hy] using haldaneHe_interface_opp_le hν0 hc0 hs hc.2.1 hc.2.2 Ω hx hy
    · simpa [hx, hy, latticeBoundary_compl] using
        haldaneHe_interface_opp_le hν0 hc0 hs hc.2.1 hc.2.2 Ωᶜ hx (by simpa using hy)
    · simpa [hx, hy] using hnn

theorem assumption2_haldaneHe {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 4)
    (hs : s ∈ Set.Ioc 0 1) (Ω : Set (ℤ × ℤ)) :
    Assumption2 ν (haldaneHPos s) (haldaneHNeg s) (haldaneHe s Ω) Ω := by
  simpa using assumption2_haldaneHe_scaled hν0 zero_le_one hs
    (by simpa using quarter_bounds hν0 hν1) Ω

private lemma one_le_norm_opBlock_haldane_at_origin_e1Vec (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    1 ≤ ‖opBlock haldaneH0 (0, 0) e1Vec + σ • opBlock (haldaneS 1) (0, 0) e1Vec‖ := by
  rw [show opBlock haldaneH0 (0, 0) e1Vec = eBA by
      rw [opBlock_haldaneH0, e1Vec_def, e2Vec_def]; simp,
    show opBlock (haldaneS 1) (0, 0) e1Vec = Complex.I • sigmaZ by
      rw [opBlock_haldaneS, e1Vec_def, e2Vec_def]; simp]
  refine one_le_norm_of_unit_basis _ 1 ?_
  rw [add_apply, smul_apply, smul_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rcases hσ with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply]

private lemma not_shortRange_one_of_opBlock_ge {H : LatticeL2 2 →L[ℂ] LatticeL2 2}
    (hsr : IsShortRange 1 H) (hle : 1 ≤ ‖opBlock H (0, 0) e1Vec‖) : False := by
  have h := hle.trans ((isShortRange_iff.mp hsr) (0, 0) e1Vec)
  rw [show l1Dist (0, 0) e1Vec = 1 by rw [l1Dist_def, l1Norm_def, e1Vec_def]; norm_num,
    inv_one, one_mul] at h
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 * 1 * 1 : ℝ) < 0)]

theorem not_isShortRange_one_haldaneHPos_one : ¬ IsShortRange 1 (haldaneHPos 1) := fun hsr ↦
  not_shortRange_one_of_opBlock_ge hsr <| by
    rw [opBlock_haldaneHPos, ← one_smul ℂ (opBlock (haldaneS 1) (0, 0) e1Vec)]
    exact one_le_norm_opBlock_haldane_at_origin_e1Vec 1 (Or.inl rfl)

theorem not_assumption2_one_haldaneHe_one (Ω : Set (ℤ × ℤ)) :
    ¬ Assumption2 1 (haldaneHPos 1) (haldaneHNeg 1) (haldaneHe 1 Ω) Ω := fun ha2 ↦
  not_shortRange_one_of_opBlock_ge ha2.isShortRange_edge <| by
    rw [opBlock_haldaneHe]; refine one_le_norm_opBlock_haldane_at_origin_e1Vec _ ?_
    by_cases hx : (0, 0) ∈ Ωᶜ <;> by_cases hy : e1Vec ∈ Ωᶜ <;> simp [hx, hy]; norm_num

/-- Positive uniform rescaling factor $c_\nu = \nu e^{-4}/2 > 0$ making $c_\nu H_\pm$ and
$c_\nu H_e$ satisfy the $\nu$-short-range and Assumption 2 bounds for all $\nu \in (0, 1]$. -/
def haldaneScale (ν : ℝ) : ℝ := ν * Real.exp (-4) / 2

theorem haldaneScale_def (ν : ℝ) : haldaneScale ν = ν * Real.exp (-4) / 2 := by rfl

theorem haldaneScale_pos {ν : ℝ} (hν : 0 < ν) : 0 < haldaneScale ν := by
  rw [haldaneScale_def]; positivity

private theorem haldaneScale_bounds {ν : ℝ} (hν : ν ∈ Set.Ioc 0 1) :
    haldaneScale ν * 1 ≤ ν⁻¹ * Real.exp (-2 * ν * 0) ∧
      haldaneScale ν * 2 ≤ ν⁻¹ * Real.exp (-2 * ν * 1) ∧
      haldaneScale ν * 1 ≤ ν⁻¹ * Real.exp (-2 * ν * 2) :=
  have h2 {r : ℝ} (hr : r ≤ 2) : haldaneScale ν * 2 ≤ ν⁻¹ * Real.exp (-2 * ν * r) := by
    rw [haldaneScale_def, div_mul_cancel₀ _ two_ne_zero]
    exact mul_le_mul (hν.2.trans ((one_le_inv₀ hν.1).mpr hν.2))
      (Real.exp_le_exp.mpr (by nlinarith [hν.1, hν.2]))
      (Real.exp_pos _).le (inv_nonneg.mpr hν.1.le)
  ⟨(mul_le_mul_of_nonneg_left one_le_two (haldaneScale_pos hν.1).le).trans (h2 (by norm_num)),
    h2 (by norm_num),
    (mul_le_mul_of_nonneg_left one_le_two (haldaneScale_pos hν.1).le).trans (h2 le_rfl)⟩

theorem isShortRange_smul_haldaneHPos {ν s : ℝ} (hν : ν ∈ Set.Ioc 0 1)
    (hs : s ∈ Set.Ioc 0 1) : IsShortRange ν ((haldaneScale ν : ℂ) • haldaneHPos s) :=
  isShortRange_haldaneSigned_scaled hν.1 (haldaneScale_pos hν.1).le hs (haldaneScale_bounds hν)
    (haldaneHPos s) fun _ _ ↦ ⟨1, by norm_num, by rw [opBlock_haldaneHPos, one_smul]⟩

theorem isShortRange_smul_haldaneHNeg {ν s : ℝ} (hν : ν ∈ Set.Ioc 0 1)
    (hs : s ∈ Set.Ioc 0 1) : IsShortRange ν ((haldaneScale ν : ℂ) • haldaneHNeg s) :=
  isShortRange_haldaneSigned_scaled hν.1 (haldaneScale_pos hν.1).le hs (haldaneScale_bounds hν)
    (haldaneHNeg s) fun _ _ ↦ ⟨-1, by norm_num, by rw [opBlock_haldaneHNeg]; module⟩

theorem assumption2_smul_haldaneHe {ν s : ℝ} (hν : ν ∈ Set.Ioc 0 1)
    (hs : s ∈ Set.Ioc 0 1) (Ω : Set (ℤ × ℤ)) :
    Assumption2 ν ((haldaneScale ν : ℂ) • haldaneHPos s)
      ((haldaneScale ν : ℂ) • haldaneHNeg s) ((haldaneScale ν : ℂ) • haldaneHe s Ω) Ω :=
  assumption2_haldaneHe_scaled hν.1 (haldaneScale_pos hν.1).le hs (haldaneScale_bounds hν) Ω

/-! ### 3. Two-Dimensional Fourier Transform and Exact Haldane Symbol -/

/-- Square-integrable complex functions on the two-torus
$\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$ equipped with normalized Haar volume. -/
abbrev TorusL2 : Type := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- Two-component Fourier Hilbert space $L^2(\mathbb{T}^2; \mathbb{C}^2) \cong
L^2(\mathbb{T}^2)^2$. -/
abbrev FourierSpace : Type := PiLp 2 (fun _ : Fin 2 ↦ TorusL2)

private def siteModeEquiv : (ℤ × ℤ) ≃ (Fin 2 → ℤ) where
  toFun n := ![-n.1, -n.2]
  invFun k := (-k 0, -k 1)
  left_inv n := by rcases n with ⟨a, b⟩; simp
  right_inv k := by ext i; fin_cases i <;> simp

private lemma lp2_summable {α : Type*} {E : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    (u : lp E 2) : Summable (fun a ↦ ‖u a‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using u.2.summable (by norm_num)

private lemma lp2_norm_sq {α : Type*} {E : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    (u : lp E 2) : ‖u‖ ^ 2 = ∑' a, ‖u a‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u

private lemma memℓp_coord (u : LatticeL2 2) (j : Fin 2) :
    Memℓp (fun k : Fin 2 → ℤ ↦ u (siteModeEquiv.symm k) j) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 <| Summable.of_nonneg_of_le
    (fun _ ↦ by positivity)
    (fun _ ↦ Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le _ j) (by norm_num))
    (siteModeEquiv.symm.summable_iff.2 (u.2.summable (by norm_num)))

private lemma torusVolEq : (volume : Measure (UnitAddTorus (Fin 2))) =
    Measure.pi fun _ ↦ AddCircle.haarAddCircle :=
  TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle

private def lpCastVol {μ₁ μ₂ : Measure (UnitAddTorus (Fin 2))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ _

private lemma lpCastVol_ae {μ₁ μ₂ : Measure (UnitAddTorus (Fin 2))} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) : (lpCastVol h f : UnitAddTorus (Fin 2) → ℂ) =ᵐ[μ₁] f := by subst h; rfl

private def mFourierReprVol : TorusL2 ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpCastVol torusVolEq).trans mFourierBasis.repr

private lemma mFourierReprVol_apply (f : TorusL2) (k : Fin 2 → ℤ) :
    mFourierReprVol f k = mFourierCoeff (f : UnitAddTorus (Fin 2) → ℂ) k := by
  change mFourierBasis.repr (lpCastVol torusVolEq f) k = _
  rw [mFourierBasis_repr, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae <| (lpCastVol_ae torusVolEq f).mono fun _ hz ↦ by dsimp only; rw [hz]

/-- The Fourier monomial $e_k(t) = e^{2\pi i k \cdot t}$ as an element of `TorusL2`. -/
def mFourierLpVol (k : Fin 2 → ℤ) : TorusL2 :=
  (lpCastVol torusVolEq).symm (mFourierLp 2 k)

private lemma memℓp_fourierToLattice (w : FourierSpace) :
    Memℓp (fun n : ℤ × ℤ ↦ (WithLp.toLp 2 (fun j : Fin 2 ↦
      mFourierReprVol (w j) (siteModeEquiv n)) : FiberSpace 2)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
  have hsum (j : Fin 2) := siteModeEquiv.summable_iff.2 (lp2_summable (mFourierReprVol (w j)))
  exact ((hsum 0).add (hsum 1)).congr fun n ↦ by simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Unitary discrete Fourier transform $\mathcal{F} : \ell^2(\mathbb{Z}^2, \mathbb{C}^2)
\xrightarrow{\sim} L^2(\mathbb{T}^2)^2$ sending $\delta_{\mathbf{n}} \otimes e_j$ to the
monomial $e^{-2\pi i \mathbf{n} \cdot \mathbf{t}} e_j$. -/
def haldaneFourierEquiv : LatticeL2 2 ≃ₗᵢ[ℂ] FourierSpace where
  toFun u := WithLp.toLp 2 (fun j : Fin 2 ↦
    mFourierReprVol.symm ⟨fun k ↦ u (siteModeEquiv.symm k) j, memℓp_coord u j⟩)
  map_add' _ _ := PiLp.ext fun _ ↦ mFourierReprVol.injective <| by ext _; simp; rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ mFourierReprVol.injective <| by ext _; simp
  invFun w := ⟨fun n ↦ WithLp.toLp 2 (fun j : Fin 2 ↦
    mFourierReprVol (w j) (siteModeEquiv n)), memℓp_fourierToLattice w⟩
  left_inv _ := lp.ext (funext fun _ ↦ by ext _; simp [siteModeEquiv])
  right_inv w := PiLp.ext fun j ↦ mFourierReprVol.injective <| by
    change mFourierReprVol (mFourierReprVol.symm _) = mFourierReprVol (w j)
    rw [LinearIsometryEquiv.apply_symm_apply]; ext k; simp
  norm_map' u := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    have hs (j : Fin 2) := (siteModeEquiv.symm.summable_iff (f := fun n ↦ ‖u n j‖ ^ 2)).1
      (lp2_summable ⟨fun k ↦ u (siteModeEquiv.symm k) j, memℓp_coord u j⟩)
    have hc (j : Fin 2) : ‖mFourierReprVol.symm
        ⟨fun k ↦ u (siteModeEquiv.symm k) j, memℓp_coord u j⟩‖ ^ 2 = ∑' n, ‖u n j‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map, lp2_norm_sq]
      exact siteModeEquiv.symm.tsum_eq fun n ↦ ‖u n j‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; dsimp
    rw [hc 0, hc 1, ← (hs 0).tsum_add (hs 1), lp2_norm_sq u]
    exact tsum_congr fun n ↦ by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem mFourierCoeff_haldaneFourierEquiv (u : LatticeL2 2) (j : Fin 2) (k : Fin 2 → ℤ) :
    mFourierCoeff ((haldaneFourierEquiv u j : TorusL2) : UnitAddTorus (Fin 2) → ℂ) k =
      u (-k 0, -k 1) j := by
  rw [← mFourierReprVol_apply, show haldaneFourierEquiv u j =
    mFourierReprVol.symm ⟨fun m ↦ u (siteModeEquiv.symm m) j, memℓp_coord u j⟩ from rfl,
    LinearIsometryEquiv.apply_symm_apply]; rfl

private lemma mFourierReprVol_mFourierLpVol (k j : Fin 2 → ℤ) :
    mFourierReprVol (mFourierLpVol k) j = if j = k then 1 else 0 := by
  change mFourierBasis.repr (lpCastVol _ ((lpCastVol _).symm (mFourierLp 2 k))) j = _
  rw [LinearIsometryEquiv.apply_symm_apply, ← coe_mFourierBasis, mFourierBasis.repr_self]
  by_cases h : j = k <;> simp [h]

theorem haldaneFourierEquiv_latticeBasis (n : ℤ × ℤ) (j : Fin 2) :
    haldaneFourierEquiv (latticeBasis 2 (n, j)) =
      PiLp.single 2 j (mFourierLpVol ![-n.1, -n.2]) := by
  refine PiLp.ext fun l ↦ mFourierReprVol.injective ?_; ext k
  rw [mFourierReprVol_apply, mFourierCoeff_haldaneFourierEquiv, latticeBasis_apply]
  have hk : k = ![-n.1, -n.2] ↔ (-k 0, -k 1) = n :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; ext i; fin_cases i <;> simp⟩
  by_cases hkn : (-k 0, -k 1) = n <;> by_cases hlj : l = j <;>
    simp [hk, hkn, hlj, mFourierReprVol_mFourierLpVol]

private def torusBcf (f : C(UnitAddTorus (Fin 2), ℂ)) :=
  BoundedContinuousFunction.toLpTop (volume : Measure (UnitAddTorus (Fin 2))) ℂ
    (BoundedContinuousFunction.mkOfCompact f)

private def torusMul (f : C(UnitAddTorus (Fin 2), ℂ)) : TorusL2 →L[ℂ] TorusL2 :=
  MeasureTheory.Lp.multiplicationOperator (torusBcf f)

private lemma torusMul_ae (f : C(UnitAddTorus (Fin 2), ℂ)) (φ : TorusL2) :
    ((torusMul f φ : TorusL2) : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun t ↦ f t * φ t := by
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (torusBcf f) φ,
    BoundedContinuousFunction.coeFn_toLpTop (μ := (volume : Measure (UnitAddTorus (Fin 2))))
      (𝕜 := ℂ) (BoundedContinuousFunction.mkOfCompact f)] with t ht1 ht2
  rw [torusMul, ht1, smul_eq_mul, torusBcf, ht2, BoundedContinuousFunction.mkOfCompact_apply]

private lemma torusMul_eq_of_ae (A : TorusL2 →L[ℂ] TorusL2) (f : C(UnitAddTorus (Fin 2), ℂ))
    (h : ∀ φ : TorusL2, ((A φ : TorusL2) : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      fun t ↦ f t * φ t) : torusMul f = A :=
  ContinuousLinearMap.ext fun φ ↦ Lp.ext ((torusMul_ae f φ).trans (h φ).symm)

private lemma torusMul_add (f g : C(UnitAddTorus (Fin 2), ℂ)) :
    torusMul (f + g) = torusMul f + torusMul g := torusMul_eq_of_ae _ _ fun φ ↦ by
  filter_upwards [torusMul_ae f φ, torusMul_ae g φ,
    Lp.coeFn_add (torusMul f φ) (torusMul g φ)] with t hf hg ha
  rw [add_apply, ha, Pi.add_apply, hf, hg, ContinuousMap.add_apply, add_mul]

private lemma torusMul_smul (c : ℂ) (f : C(UnitAddTorus (Fin 2), ℂ)) :
    torusMul (c • f) = c • torusMul f := torusMul_eq_of_ae _ _ fun φ ↦ by
  filter_upwards [torusMul_ae f φ, Lp.coeFn_smul c (torusMul f φ)] with t hf hs
  simp [hs, hf, mul_assoc]

private lemma torusMul_sub (f g : C(UnitAddTorus (Fin 2), ℂ)) :
    torusMul (f - g) = torusMul f - torusMul g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, torusMul_add, torusMul_smul,
    neg_one_smul ℂ (torusMul g), ← sub_eq_add_neg]

private lemma torusMul_one : torusMul 1 = 1 :=
  torusMul_eq_of_ae 1 1 fun _ ↦ .of_forall fun _ ↦ by simp

private lemma mFourierCoeff_torusMul_mFourier (p : Fin 2 → ℤ) (φ : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff ((torusMul (UnitAddTorus.mFourier p) φ : TorusL2) :
        UnitAddTorus (Fin 2) → ℂ) k = mFourierCoeff (φ : UnitAddTorus (Fin 2) → ℂ) (k - p) := by
  simp_rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae <| (torusMul_ae (UnitAddTorus.mFourier p) φ).mono fun t ht ↦ ?_
  dsimp only at ht ⊢; rw [ht, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← UnitAddTorus.mFourier_add,
    show -k + p = -(k - p) by abel]

private lemma haldaneFourierEquiv_translateOp (m : ℤ × ℤ) (u : LatticeL2 2) (j : Fin 2) :
    haldaneFourierEquiv (translateOp 2 m u) j =
      torusMul (UnitAddTorus.mFourier ![-m.1, -m.2]) (haldaneFourierEquiv u j) := by
  refine mFourierReprVol.injective ?_; ext k
  rw [mFourierReprVol_apply, mFourierCoeff_haldaneFourierEquiv, translateOp_apply,
    mFourierReprVol_apply, mFourierCoeff_torusMul_mFourier, mFourierCoeff_haldaneFourierEquiv,
    show (-(k - ![-m.1, -m.2]) 0, -(k - ![-m.1, -m.2]) 1) = (-k 0, -k 1) - m by
      ext <;> simp <;> ring]

private def piLpMatrixCLM (A : Matrix (Fin 2) (Fin 2) (TorusL2 →L[ℂ] TorusL2)) :
    FourierSpace →L[ℂ] FourierSpace :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ TorusL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin 2, (A i j).comp (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ TorusL2) j))

private lemma piLpMatrixCLM_apply (A : Matrix (Fin 2) (Fin 2) (TorusL2 →L[ℂ] TorusL2))
    (w : FourierSpace) (i : Fin 2) : piLpMatrixCLM A w i = ∑ j : Fin 2, A i j (w j) := by
  simp [piLpMatrixCLM]

/-- Off-diagonal nearest-neighbor Bloch factor $\omega(\xi) = 1 + e^{i\xi_1} + e^{i\xi_2}$ of the
honeycomb Wallace Hamiltonian. -/
def haldaneOmega (ξ : Fin 2 → ℝ) : ℂ :=
  1 + Complex.exp (Complex.I * (ξ 0 : ℂ)) + Complex.exp (Complex.I * (ξ 1 : ℂ))

theorem haldaneOmega_def (ξ : Fin 2 → ℝ) : haldaneOmega ξ =
    1 + Complex.exp (Complex.I * (ξ 0 : ℂ)) + Complex.exp (Complex.I * (ξ 1 : ℂ)) := by rfl

/-- Next-nearest-neighbor Haldane mass factor
$\eta(\xi) = \sin(\xi_1) - \sin(\xi_2) + \sin(\xi_2 - \xi_1)$. -/
def haldaneEta (ξ : Fin 2 → ℝ) : ℝ := Real.sin (ξ 0) - Real.sin (ξ 1) + Real.sin (ξ 1 - ξ 0)

theorem haldaneEta_def (ξ : Fin 2 → ℝ) :
    haldaneEta ξ = Real.sin (ξ 0) - Real.sin (ξ 1) + Real.sin (ξ 1 - ξ 0) := by rfl

/-- Positive spectral branch $\lambda(\xi) = \sqrt{(2s\eta(\xi))^2 + |\omega(\xi)|^2}$ of
$\hat{H}_\pm(\xi)$. -/
def haldaneLambda (s : ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((2 * s * haldaneEta ξ) ^ 2 + ‖haldaneOmega ξ‖ ^ 2)

theorem haldaneLambda_def (s : ℝ) (ξ : Fin 2 → ℝ) :
    haldaneLambda s ξ = Real.sqrt ((2 * s * haldaneEta ξ) ^ 2 + ‖haldaneOmega ξ‖ ^ 2) := by rfl

/-- Exact $2 \times 2$ Fourier symbol matrix of $H_+$ ($\sigma = 1$) and $H_-$ ($\sigma = -1$)
under the convention $\mathcal{F}(T_{\mathbf{m}}\psi)(\xi) = e^{-i \mathbf{m}\cdot\xi}
\hat\psi(\xi)$. -/
def haldaneSymbolMatrix (s σ : ℝ) (ξ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-(σ * 2 * s * haldaneEta ξ) : ℂ), star (haldaneOmega ξ);
    haldaneOmega ξ, ((σ * 2 * s * haldaneEta ξ) : ℂ)]

theorem haldaneSymbolMatrix_def (s σ : ℝ) (ξ : Fin 2 → ℝ) : haldaneSymbolMatrix s σ ξ =
    !![(-(σ * 2 * s * haldaneEta ξ) : ℂ), star (haldaneOmega ξ);
      haldaneOmega ξ, ((σ * 2 * s * haldaneEta ξ) : ℂ)] := by rfl

private def omegaTorus : C(UnitAddTorus (Fin 2), ℂ) :=
  1 + UnitAddTorus.mFourier ![1, 0] + UnitAddTorus.mFourier ![0, 1]

private def omegaBarTorus : C(UnitAddTorus (Fin 2), ℂ) :=
  1 + UnitAddTorus.mFourier ![-1, 0] + UnitAddTorus.mFourier ![0, -1]

private def etaTorus : C(UnitAddTorus (Fin 2), ℂ) :=
  (-(Complex.I / 2)) • (UnitAddTorus.mFourier ![1, 0] - UnitAddTorus.mFourier ![-1, 0] +
    UnitAddTorus.mFourier ![0, -1] - UnitAddTorus.mFourier ![0, 1] +
    UnitAddTorus.mFourier ![-1, 1] - UnitAddTorus.mFourier ![1, -1])

/-- Continuous $2 \times 2$ torus symbol matrix on $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$
whose evaluation at $(x_1, x_2) \bmod \mathbb{Z}^2$ is `haldaneSymbolMatrix s σ (2π • x)`. -/
def haldaneTorusSymbol (s σ : ℝ) (t : UnitAddTorus (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((-(σ * 2 * s : ℂ)) * etaTorus t), omegaBarTorus t;
    omegaTorus t, (((σ * 2 * s : ℂ)) * etaTorus t)]

private def haldaneTorusEntry (s σ : ℝ) (i j : Fin 2) : C(UnitAddTorus (Fin 2), ℂ) :=
  match i, j with
  | 0, 0 => (-(σ * 2 * s : ℂ)) • etaTorus | 0, 1 => omegaBarTorus
  | 1, 0 => omegaTorus | 1, 1 => (σ * 2 * s : ℂ) • etaTorus

/-- Pointwise multiplication operator on `FourierSpace` induced by the $2 \times 2$ Haldane
Fourier symbol matrix. -/
def haldaneFourierSymbolOp (s σ : ℝ) : FourierSpace →L[ℂ] FourierSpace :=
  piLpMatrixCLM (Matrix.of fun i j ↦ torusMul (haldaneTorusEntry s σ i j))

private lemma mFourier_two_coe_apply (a b : ℤ) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier ![a, b] (fun i ↦ (x i : UnitAddCircle)) = Complex.exp (Complex.I *
      ((a : ℂ) * (2 * Real.pi * x 0 : ℝ) + (b : ℂ) * (2 * Real.pi * x 1 : ℝ))) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_two]; congr 1; simp; ring

private lemma omegaTorus_apply_coe (x : Fin 2 → ℝ) :
    omegaTorus (fun i ↦ (x i : UnitAddCircle)) = haldaneOmega ((2 * Real.pi) • x) := by
  simp only [omegaTorus, ContinuousMap.add_apply, ContinuousMap.one_apply, haldaneOmega_def,
    Pi.smul_apply, smul_eq_mul, mFourier_two_coe_apply]
  congr 2 <;> [congr 2; congr 1] <;> (push_cast; ring)

private lemma omegaBarTorus_apply_coe (x : Fin 2 → ℝ) :
    omegaBarTorus (fun i ↦ (x i : UnitAddCircle)) = star (haldaneOmega ((2 * Real.pi) • x)) := by
  simp only [omegaBarTorus, ContinuousMap.add_apply, ContinuousMap.one_apply, haldaneOmega_def,
    Pi.smul_apply, smul_eq_mul, mFourier_two_coe_apply, Complex.star_def, map_add, map_one,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1 <;> [congr 2; congr 1] <;> (push_cast; ring)

private lemma etaTorus_apply_coe (x : Fin 2 → ℝ) :
    etaTorus (fun i ↦ (x i : UnitAddCircle)) = (haldaneEta ((2 * Real.pi) • x) : ℂ) := by
  simp only [etaTorus, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, smul_eq_mul, haldaneEta_def, Pi.smul_apply, mFourier_two_coe_apply,
    Int.cast_neg, Int.cast_one, Int.cast_zero, one_mul, zero_mul, neg_mul, add_zero, zero_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_add]
  rw [show -(2 * Real.pi * x 0) + 2 * Real.pi * x 1 = 2 * Real.pi * x 1 - 2 * Real.pi * x 0 by
      ring,
    show 2 * Real.pi * x 0 + -(2 * Real.pi * x 1) = -(2 * Real.pi * x 1 - 2 * Real.pi * x 0) by
      ring]
  simp only [Complex.ofReal_neg]; simp_rw [mul_comm Complex.I]
  simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem haldaneTorusSymbol_apply_coe (s σ : ℝ) (x : Fin 2 → ℝ) :
    haldaneTorusSymbol s σ (fun i ↦ (x i : UnitAddCircle)) =
      haldaneSymbolMatrix s σ ((2 * Real.pi) • x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [haldaneTorusSymbol, haldaneSymbolMatrix_def,
    omegaTorus_apply_coe, omegaBarTorus_apply_coe, etaTorus_apply_coe]

theorem haldaneFourierSymbolOp_ae (s σ : ℝ) (w : FourierSpace) (i : Fin 2) :
    ((haldaneFourierSymbolOp s σ w i : TorusL2) : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      fun t ↦ ∑ j : Fin 2, haldaneTorusSymbol s σ t i j *
        ((w j : TorusL2) : UnitAddTorus (Fin 2) → ℂ) t := by
  rw [haldaneFourierSymbolOp, piLpMatrixCLM_apply, Fin.sum_univ_two]; simp only [Matrix.of_apply]
  filter_upwards [Lp.coeFn_add (torusMul (haldaneTorusEntry s σ i 0) (w 0))
      (torusMul (haldaneTorusEntry s σ i 1) (w 1)),
    torusMul_ae (haldaneTorusEntry s σ i 0) (w 0),
    torusMul_ae (haldaneTorusEntry s σ i 1) (w 1)] with t hadd ht0 ht1
  rw [hadd, Pi.add_apply, ht0, ht1, Fin.sum_univ_two]
  fin_cases i <;> simp [haldaneTorusEntry, haldaneTorusSymbol]

private lemma mFourierReprVol_haldaneFourierEquiv (u : LatticeL2 2) (j : Fin 2) (k : Fin 2 → ℤ) :
    mFourierReprVol (haldaneFourierEquiv u j) k = u (-k 0, -k 1) j := by
  rw [mFourierReprVol_apply, mFourierCoeff_haldaneFourierEquiv]

private lemma haldaneFourierEquiv_fiberMulOp_eq (T : FiberSpace 2 →L[ℂ] FiberSpace 2)
    (u : LatticeL2 2) (j : Fin 2) (rhs : TorusL2)
    (h : ∀ k : Fin 2 → ℤ, T (u (-k 0, -k 1)) j = mFourierReprVol rhs k) :
    haldaneFourierEquiv (fiberMulOp T u) j = rhs := mFourierReprVol.injective <| by
  ext k; rw [mFourierReprVol_haldaneFourierEquiv, fiberMulOp_apply, h]

private lemma haldaneFourierEquiv_haldaneH0 (u : LatticeL2 2) :
    haldaneFourierEquiv (haldaneH0 u) 0 = torusMul omegaBarTorus (haldaneFourierEquiv u 1) ∧
      haldaneFourierEquiv (haldaneH0 u) 1 = torusMul omegaTorus (haldaneFourierEquiv u 0) := by
  have h0 (i : Fin 2) : haldaneFourierEquiv (haldaneH0 u) i =
      let a := haldaneFourierEquiv (fiberMulOp eAB u) i
      let b := haldaneFourierEquiv (fiberMulOp eBA u) i
      (a + torusMul (UnitAddTorus.mFourier ![-1, 0]) a +
        torusMul (UnitAddTorus.mFourier ![0, -1]) a) +
      (b + torusMul (UnitAddTorus.mFourier ![1, 0]) b +
        torusMul (UnitAddTorus.mFourier ![0, 1]) b) := by
    simp only [haldaneH0_def, add_mul, one_mul, add_apply, ContinuousLinearMap.mul_def,
      comp_apply, map_add, PiLp.add_apply, haldaneFourierEquiv_translateOp, e1Vec_def, e2Vec_def,
      Prod.fst_neg, Prod.snd_neg, neg_neg, neg_zero]
  refine ⟨?_, ?_⟩
  · rw [h0 0, haldaneFourierEquiv_fiberMulOp_eq eAB u 0 (haldaneFourierEquiv u 1)
        (fun _ ↦ by simp [mFourierReprVol_haldaneFourierEquiv]),
      haldaneFourierEquiv_fiberMulOp_eq eBA u 0 0 (fun _ ↦ by simp)]
    simp [omegaBarTorus, torusMul_add, torusMul_one]
  · rw [h0 1, haldaneFourierEquiv_fiberMulOp_eq eAB u 1 0 (fun _ ↦ by simp),
      haldaneFourierEquiv_fiberMulOp_eq eBA u 1 (haldaneFourierEquiv u 0)
        (fun _ ↦ by simp [mFourierReprVol_haldaneFourierEquiv])]
    simp [omegaTorus, torusMul_add, torusMul_one]

private lemma haldaneFourierEquiv_haldaneS (s : ℝ) (u : LatticeL2 2) :
    haldaneFourierEquiv (haldaneS s u) 0 =
        torusMul ((-(2 * s : ℂ)) • etaTorus) (haldaneFourierEquiv u 0) ∧
      haldaneFourierEquiv (haldaneS s u) 1 =
        torusMul ((2 * s : ℂ) • etaTorus) (haldaneFourierEquiv u 1) := by
  let D := torusMul (UnitAddTorus.mFourier ![1, 0]) -
    torusMul (UnitAddTorus.mFourier ![-1, 0]) + torusMul (UnitAddTorus.mFourier ![0, -1]) -
    torusMul (UnitAddTorus.mFourier ![0, 1]) + torusMul (UnitAddTorus.mFourier ![-1, 1]) -
    torusMul (UnitAddTorus.mFourier ![1, -1])
  have hS : torusMul ((-(2 * s : ℂ)) • etaTorus) = ((s : ℂ) * Complex.I) • D := by
    rw [etaTorus, smul_smul, torusMul_smul]; simp only [D, torusMul_sub, torusMul_add]
    congr 1; ring
  have h0 (i : Fin 2) : haldaneFourierEquiv (haldaneS s u) i =
      ((s : ℂ) * Complex.I) • D (haldaneFourierEquiv (fiberMulOp sigmaZ u) i) := by
    simp only [D, haldaneS_def, smul_apply, map_smul, PiLp.smul_apply, sub_mul, add_mul,
      sub_apply, add_apply, map_sub, map_add, PiLp.sub_apply, PiLp.add_apply,
      ContinuousLinearMap.mul_def, comp_apply, haldaneFourierEquiv_translateOp, e1Vec_def,
      e2Vec_def, Prod.mk_sub_mk, Prod.fst_neg, Prod.snd_neg, sub_zero, zero_sub, neg_neg,
      neg_zero]
  refine ⟨?_, ?_⟩
  · rw [h0 0, haldaneFourierEquiv_fiberMulOp_eq sigmaZ u 0 (haldaneFourierEquiv u 0)
      (fun _ ↦ by simp [mFourierReprVol_haldaneFourierEquiv]), hS]; rfl
  · rw [h0 1, haldaneFourierEquiv_fiberMulOp_eq sigmaZ u 1 (-haldaneFourierEquiv u 1)
        (fun _ ↦ by simp [mFourierReprVol_haldaneFourierEquiv]),
      show torusMul ((2 * s : ℂ) • etaTorus) = -torusMul ((-(2 * s : ℂ)) • etaTorus) by
        rw [torusMul_smul, torusMul_smul]; module, hS]
    simp only [map_neg, neg_apply, smul_apply]; module

private lemma haldaneFourierEquiv_conj_signed (s σ : ℝ) :
    haldaneFourierEquiv.conjStarAlgEquiv (haldaneH0 + (σ : ℂ) • haldaneS s) =
      haldaneFourierSymbolOp s σ := by
  ext1 w; refine PiLp.ext fun i ↦ ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, add_apply, smul_apply, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, haldaneFourierSymbolOp, piLpMatrixCLM_apply,
    Fin.sum_univ_two]
  simp only [Matrix.of_apply]
  fin_cases i
  · change haldaneFourierEquiv (haldaneH0 _) 0 +
        (σ : ℂ) • haldaneFourierEquiv (haldaneS s _) 0 = _
    rw [(haldaneFourierEquiv_haldaneH0 _).1, (haldaneFourierEquiv_haldaneS s _).1,
      haldaneFourierEquiv.apply_symm_apply]
    simp only [haldaneTorusEntry, torusMul_smul, smul_apply, smul_smul]
    rw [add_comm, mul_neg, mul_assoc]
  · change haldaneFourierEquiv (haldaneH0 _) 1 +
        (σ : ℂ) • haldaneFourierEquiv (haldaneS s _) 1 = _
    rw [(haldaneFourierEquiv_haldaneH0 _).2, (haldaneFourierEquiv_haldaneS s _).2,
      haldaneFourierEquiv.apply_symm_apply]
    simp only [haldaneTorusEntry, torusMul_smul, smul_apply, smul_smul]; rw [mul_assoc]

theorem haldaneFourierEquiv_conj_haldaneHPos (s : ℝ) :
    haldaneFourierEquiv.conjStarAlgEquiv (haldaneHPos s) = haldaneFourierSymbolOp s 1 := by
  rw [haldaneHPos_def, ← one_smul ℂ (haldaneS s), ← Complex.ofReal_one]
  exact haldaneFourierEquiv_conj_signed s 1

theorem haldaneFourierEquiv_conj_haldaneHNeg (s : ℝ) :
    haldaneFourierEquiv.conjStarAlgEquiv (haldaneHNeg s) = haldaneFourierSymbolOp s (-1) := by
  rw [haldaneHNeg_def, sub_eq_add_neg, ← neg_one_smul ℂ (haldaneS s), ← Complex.ofReal_one,
    ← Complex.ofReal_neg]
  exact haldaneFourierEquiv_conj_signed s (-1)

theorem haldaneSymbol_sign_check (s : ℝ) (ξ : Fin 2 → ℝ) :
    haldaneSymbolMatrix s 1 ξ 0 0 = -((2 * s * haldaneEta ξ : ℝ) : ℂ) ∧
      haldaneSymbolMatrix s 1 ξ 1 1 = ((2 * s * haldaneEta ξ : ℝ) : ℂ) ∧
      haldaneSymbolMatrix s 1 ξ 0 1 = star (haldaneOmega ξ) ∧
      haldaneSymbolMatrix s 1 ξ 1 0 = haldaneOmega ξ := by simp [haldaneSymbolMatrix_def]

theorem isHermitian_haldaneSymbolMatrix (s σ : ℝ) (ξ : Fin 2 → ℝ) :
    (haldaneSymbolMatrix s σ ξ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [haldaneSymbolMatrix_def]

theorem haldaneSymbolMatrix_trace (s σ : ℝ) (ξ : Fin 2 → ℝ) :
    Matrix.trace (haldaneSymbolMatrix s σ ξ) = 0 := by
  rw [Matrix.trace_fin_two]; simp [haldaneSymbolMatrix_def]

private lemma haldaneLambda_sq_cast (s : ℝ) (ξ : Fin 2 → ℝ) : ((haldaneLambda s ξ : ℂ) ^ 2) =
    (((2 * s * haldaneEta ξ) ^ 2 + ‖haldaneOmega ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [haldaneLambda_def]; norm_cast; exact Real.sq_sqrt (by positivity)

theorem haldaneSymbolMatrix_det (s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ξ : Fin 2 → ℝ) :
    Matrix.det (haldaneSymbolMatrix s σ ξ) = -((haldaneLambda s ξ : ℂ) ^ 2) := by
  rw [Matrix.det_fin_two, haldaneSymbolMatrix_def, haldaneLambda_sq_cast]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Complex.star_def, mul_comm (starRingEnd ℂ (haldaneOmega ξ)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rcases hσ with rfl | rfl <;> push_cast <;> ring

theorem haldaneSymbolMatrix_mul_self (s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ξ : Fin 2 → ℝ) :
    haldaneSymbolMatrix s σ ξ * haldaneSymbolMatrix s σ ξ =
      ((haldaneLambda s ξ : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hconj : star (haldaneOmega ξ) * haldaneOmega ξ = ((‖haldaneOmega ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj' : haldaneOmega ξ * star (haldaneOmega ξ) = ((‖haldaneOmega ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hconj]
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, haldaneSymbolMatrix_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, haldaneLambda_sq_cast, Fin.isValue,
    ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero, hconj, hconj']
  rcases hσ with rfl | rfl <;> push_cast <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-! ### 4. Dirac Cone, Spectral Gap Bounds, and Invertibility of $H_\pm$ -/

private lemma complex_normSq_add_symbol_mul (a : ℝ) (ω z₀ z₁ : ℂ) :
    Complex.normSq (-(a : ℂ) * z₀ + star ω * z₁) + Complex.normSq (ω * z₀ + (a : ℂ) * z₁) =
      (a ^ 2 + Complex.normSq ω) * (Complex.normSq z₀ + Complex.normSq z₁) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

private lemma torusL2_norm_sq_integrable (f : TorusL2) :
    Integrable
      (fun t : UnitAddTorus (Fin 2) ↦ ‖(f : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2) volume := by
  simpa [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    using Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner f f)

private lemma fourierSpace_norm_sq (w : FourierSpace) :
    ‖w‖ ^ 2 = ∫ t : UnitAddTorus (Fin 2), (‖(w 0 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 +
      ‖(w 1 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2) ∂volume := by
  have hsq (f : TorusL2) : ‖f‖ ^ 2 = ∫ t, ‖(f : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 ∂volume := by
    have hre := congrArg Complex.reCLM (MeasureTheory.L2.inner_def f f)
    rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner f f)] at hre
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.reCLM_apply] using hre
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hsq (w 0), hsq (w 1),
    ← integral_add (torusL2_norm_sq_integrable (w 0)) (torusL2_norm_sq_integrable (w 1))]

private theorem mul_norm_le_norm_haldane_signed {s σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : 0 ≤ c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) (u : LatticeL2 2) :
    c * ‖u‖ ≤ ‖(haldaneH0 + (σ : ℂ) • haldaneS s) u‖ := by
  let w := haldaneFourierEquiv u; let Tw := haldaneFourierSymbolOp s σ w
  have hTw : haldaneFourierEquiv ((haldaneH0 + (σ : ℂ) • haldaneS s) u) = Tw := by
    have h := congrArg (· w) (haldaneFourierEquiv_conj_signed s σ)
    rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      haldaneFourierEquiv.symm_apply_apply] at h
  rw [← haldaneFourierEquiv.norm_map u,
    ← haldaneFourierEquiv.norm_map ((haldaneH0 + (σ : ℂ) • haldaneS s) u), hTw,
    ← sq_le_sq₀ (mul_nonneg hc (norm_nonneg w)) (norm_nonneg Tw), mul_pow,
    fourierSpace_norm_sq w, fourierSpace_norm_sq Tw, ← integral_const_mul]
  refine integral_mono_ae (((torusL2_norm_sq_integrable (w 0)).add
      (torusL2_norm_sq_integrable (w 1))).const_mul (c ^ 2))
    ((torusL2_norm_sq_integrable (Tw 0)).add (torusL2_norm_sq_integrable (Tw 1))) ?_
  filter_upwards [haldaneFourierSymbolOp_ae s σ w 0,
    haldaneFourierSymbolOp_ae s σ w 1] with t h0 h1
  let x : Fin 2 → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i) : ℝ)
  have hsym := haldaneTorusSymbol_apply_coe s σ x
  rw [show (fun i ↦ (x i : UnitAddCircle)) = t from funext fun _ ↦ AddCircle.coe_equivIoc]
    at hsym
  have halg := complex_normSq_add_symbol_mul (σ * 2 * s * haldaneEta ((2 * Real.pi) • x))
    (haldaneOmega ((2 * Real.pi) • x)) ((w 0 : UnitAddTorus (Fin 2) → ℂ) t)
    ((w 1 : UnitAddTorus (Fin 2) → ℂ) t)
  dsimp [Tw]; simp_rw [← Complex.normSq_eq_norm_sq]
  rw [h0, h1, Fin.sum_univ_two, Fin.sum_univ_two, hsym, haldaneSymbolMatrix_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast at halg ⊢
  rw [halg]; simp_rw [Complex.normSq_eq_norm_sq]
  rw [show (σ * 2 * s * haldaneEta ((2 * Real.pi) • x)) ^ 2 +
      ‖haldaneOmega ((2 * Real.pi) • x)‖ ^ 2 = haldaneLambda s ((2 * Real.pi) • x) ^ 2 by
    rw [haldaneLambda_def, Real.sq_sqrt (by positivity)]; rcases hσ with rfl | rfl <;> ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hl _) 2) (by positivity)

theorem mul_norm_le_norm_haldaneHPos_apply {s c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) (u : LatticeL2 2) :
    c * ‖u‖ ≤ ‖haldaneHPos s u‖ := by
  rw [haldaneHPos_def, ← one_smul ℂ (haldaneS s), ← Complex.ofReal_one]
  exact mul_norm_le_norm_haldane_signed (Or.inl rfl) hc hl u

theorem mul_norm_le_norm_haldaneHNeg_apply {s c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) (u : LatticeL2 2) :
    c * ‖u‖ ≤ ‖haldaneHNeg s u‖ := by
  rw [haldaneHNeg_def, sub_eq_add_neg, ← neg_one_smul ℂ (haldaneS s), ← Complex.ofReal_one,
    ← Complex.ofReal_neg]; exact mul_norm_le_norm_haldane_signed (Or.inr rfl) hc hl u

/-- Positive Dirac point $\xi^*_+ = \frac{2\pi}{3}(1, -1) \in [-\pi, \pi]^2$. -/
def diracPointPlus : Fin 2 → ℝ := ![2 * Real.pi / 3, -2 * Real.pi / 3]

theorem diracPointPlus_def : diracPointPlus = ![2 * Real.pi / 3, -2 * Real.pi / 3] := by rfl

/-- Negative Dirac point $\xi^*_- = -\frac{2\pi}{3}(1, -1) \in [-\pi, \pi]^2$. -/
def diracPointMinus : Fin 2 → ℝ := ![-2 * Real.pi / 3, 2 * Real.pi / 3]

theorem diracPointMinus_def : diracPointMinus = ![-2 * Real.pi / 3, 2 * Real.pi / 3] := by rfl

private lemma diracPointMinus_eq_neg : diracPointMinus = -diracPointPlus := by
  ext i; fin_cases i <;> simp [diracPointMinus_def, diracPointPlus_def] <;> ring

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma haldaneOmega_neg (ξ : Fin 2 → ℝ) : haldaneOmega (-ξ) = star (haldaneOmega ξ) := by
  simp only [haldaneOmega_def, Pi.neg_apply, Complex.ofReal_neg, Complex.star_def, map_add,
    map_one, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]

private lemma haldaneEta_neg (ξ : Fin 2 → ℝ) : haldaneEta (-ξ) = -haldaneEta ξ := by
  simp only [haldaneEta_def, Pi.neg_apply, Real.sin_neg]
  rw [show -ξ 1 - -ξ 0 = -(ξ 1 - ξ 0) by ring, Real.sin_neg]; ring

theorem haldaneOmega_diracPointPlus : haldaneOmega diracPointPlus = 0 := by
  rw [haldaneOmega_def, diracPointPlus_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp_rw [mul_comm Complex.I]
  rw [show ((-2 * Real.pi / 3 : ℝ) : ℂ) = -((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, cos_two_pi_div_three]
  push_cast; ring

theorem haldaneOmega_diracPointMinus : haldaneOmega diracPointMinus = 0 := by
  rw [diracPointMinus_eq_neg, haldaneOmega_neg, haldaneOmega_diracPointPlus, star_zero]

theorem haldaneEta_diracPointPlus : haldaneEta diracPointPlus = 3 * Real.sqrt 3 / 2 := by
  rw [haldaneEta_def, diracPointPlus_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (-2 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring, Real.sin_neg,
    show -(2 * Real.pi / 3) - 2 * Real.pi / 3 = 2 * Real.pi / 3 - (1 : ℤ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_sub_int_mul_two_pi, sin_two_pi_div_three]; ring

theorem haldaneEta_diracPointMinus : haldaneEta diracPointMinus = -(3 * Real.sqrt 3 / 2) := by
  rw [diracPointMinus_eq_neg, haldaneEta_neg, haldaneEta_diracPointPlus]

theorem haldaneOmega_eq_zero_iff {ξ : Fin 2 → ℝ}
    (hξ : ∀ i, ξ i ∈ Set.Icc (-Real.pi) Real.pi) :
    haldaneOmega ξ = 0 ↔ ξ = diracPointPlus ∨ ξ = diracPointMinus := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (· ▸ haldaneOmega_diracPointPlus)
    (· ▸ haldaneOmega_diracPointMinus)⟩
  have ⟨hre, him⟩ : 1 + Real.cos (ξ 0) + Real.cos (ξ 1) = 0 ∧
      Real.sin (ξ 0) + Real.sin (ξ 1) = 0 := by
    simpa [Complex.ext_iff, haldaneOmega_def, mul_comm Complex.I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have hcos0 : Real.cos (ξ 0) = -1 / 2 := by
    have hsc0 := Real.sin_sq_add_cos_sq (ξ 0); have hsc1 := Real.sin_sq_add_cos_sq (ξ 1)
    rw [show Real.sin (ξ 1) = -Real.sin (ξ 0) by linarith,
      show Real.cos (ξ 1) = -(1 + Real.cos (ξ 0)) by linarith] at hsc1; linarith
  have habs {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hc : Real.cos θ = -1 / 2) :
      θ = 2 * Real.pi / 3 ∨ θ = -2 * Real.pi / 3 := by
    have hEq := Real.strictAntiOn_cos.injOn (x₂ := 2 * Real.pi / 3) ⟨abs_nonneg _, abs_le.2 hθ⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [Real.cos_abs, hc, cos_two_pi_div_three])
    rcases (abs_eq (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi / 3)).1 hEq with h1 | h1 <;>
      [exact Or.inl h1; exact Or.inr (by linarith)]
  rcases habs (hξ 0) hcos0 with ha | ha <;> rcases habs (hξ 1) (by linarith) with hb | hb <;>
    simp only [ha, hb, show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg,
      sin_two_pi_div_three] at him
  · linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  · left; ext i; fin_cases i <;> assumption
  · right; ext i; fin_cases i <;> assumption
  · linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]

private lemma continuous_haldaneOmega : Continuous haldaneOmega := by
  simp only [funext haldaneOmega_def]; fun_prop

private def piBox : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-Real.pi) Real.pi

theorem exists_pos_haldaneLambda_ge :
    ∃ lam₀ > 0, ∀ s ∈ Set.Ioc 0 1, ∀ ξ : Fin 2 → ℝ, lam₀ * s ≤ haldaneLambda s ξ := by
  have hcont : Continuous (haldaneLambda 1) := by
    simp only [funext (haldaneLambda_def 1), funext haldaneEta_def]
    exact Continuous.sqrt ((Continuous.pow (continuous_const.mul (by fun_prop)) 2).add
      (continuous_haldaneOmega.norm.pow 2))
  obtain ⟨ξ₀, hξ₀K, hξ₀min⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    (⟨0, fun _ _ ↦ ⟨neg_nonpos.2 Real.pi_pos.le, Real.pi_pos.le⟩⟩ : piBox.Nonempty)
    hcont.continuousOn
  have hpos : 0 < haldaneLambda 1 ξ₀ := lt_of_le_of_ne
      (haldaneLambda_def 1 ξ₀ ▸ Real.sqrt_nonneg _) fun hz ↦ by
    have hsq : (2 * 1 * haldaneEta ξ₀) ^ 2 + ‖haldaneOmega ξ₀‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).1 (haldaneLambda_def 1 ξ₀ ▸ hz.symm)
    rcases (haldaneOmega_eq_zero_iff fun i ↦ hξ₀K i trivial).1
        (norm_eq_zero.1 (by nlinarith [norm_nonneg (haldaneOmega ξ₀)])) with rfl | rfl <;>
      [have := haldaneEta_diracPointPlus; have := haldaneEta_diracPointMinus] <;>
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  refine ⟨haldaneLambda 1 ξ₀, hpos, fun s hs ξ ↦ ?_⟩
  let k : Fin 2 → ℤ := fun i ↦ ⌊(ξ i + Real.pi) / (2 * Real.pi)⌋
  let ξ' : Fin 2 → ℝ := fun i ↦ ξ i - (k i : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hξ'K : ξ' ∈ piBox := fun i _ ↦ let q := (ξ i + Real.pi) / (2 * Real.pi); ⟨by
    linarith [(le_div_iff₀ h2pi).1 (Int.floor_le q)],
    by linarith [(div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one q)]⟩
  have hη_eq : haldaneEta ξ' = haldaneEta ξ := by
    simp only [haldaneEta_def, ξ', Real.sin_sub_int_mul_two_pi]
    rw [show ξ 1 - ↑(k 1) * (2 * Real.pi) - (ξ 0 - ↑(k 0) * (2 * Real.pi)) =
        (ξ 1 - ξ 0) - ((k 1 - k 0 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_sub_int_mul_two_pi]
  have hω_eq : haldaneOmega ξ' = haldaneOmega ξ := by
    have hexp (i) : Complex.exp (Complex.I * (ξ' i : ℂ)) =
        Complex.exp (Complex.I * (ξ i : ℂ)) := by
      rw [show Complex.I * (ξ' i : ℂ) = Complex.I * (ξ i : ℂ) + ((-(k i) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) by dsimp [ξ']; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [haldaneOmega_def, hexp 0, hexp 1]
  have h1_le : haldaneLambda 1 ξ₀ ≤ haldaneLambda 1 ξ :=
    (hξ₀min hξ'K : haldaneLambda 1 ξ₀ ≤ haldaneLambda 1 ξ').trans_eq
      (by simp only [haldaneLambda_def, hη_eq, hω_eq])
  refine (mul_le_mul_of_nonneg_right h1_le hs.1.le).trans (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow, haldaneLambda_def, Real.sq_sqrt (by positivity)]
  nlinarith [show s ^ 2 ≤ 1 by nlinarith [hs.1, hs.2], sq_nonneg ‖haldaneOmega ξ‖]

private def coordCLM (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)

private def omegaDeriv (ξ₀ : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  (Complex.exp (Complex.I * (ξ₀ 0 : ℂ)) * Complex.I) • coordCLM 0 +
    (Complex.exp (Complex.I * (ξ₀ 1 : ℂ)) * Complex.I) • coordCLM 1

private lemma hasFDerivAt_haldaneOmega (ξ₀ : Fin 2 → ℝ) :
    HasFDerivAt haldaneOmega (omegaDeriv ξ₀) ξ₀ := by
  have hcomp (j : Fin 2) : HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (ξ j : ℂ)))
      ((Complex.exp (Complex.I * (ξ₀ j : ℂ)) * Complex.I) • coordCLM j) ξ₀ := by
    simpa [smul_smul, coordCLM] using (((Complex.ofRealCLM.hasFDerivAt (x := ξ₀ j)).comp ξ₀
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt).const_smul
      Complex.I).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.cexp
  have h := (((hasFDerivAt_const (1 : ℂ) ξ₀).add (hcomp 0)).add
    (hcomp 1)).congr_of_eventuallyEq (Eventually.of_forall haldaneOmega_def)
  rwa [zero_add] at h

private lemma half_norm_le_omegaDeriv {ξ₀ : Fin 2 → ℝ}
    (hξ₀ : ξ₀ = diracPointPlus ∨ ξ₀ = diracPointMinus) (u : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * ‖u‖ ≤ ‖omegaDeriv ξ₀ u‖ := by
  have hunorm : ‖u‖ ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (x := u)
      (Real.sqrt_nonneg _)).2 fun i ↦ Real.abs_le_sqrt
        (by fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have htrig : Real.cos (ξ₀ 0) = -1 / 2 ∧ Real.cos (ξ₀ 1) = -1 / 2 ∧
      Real.sin (ξ₀ 1) = -Real.sin (ξ₀ 0) ∧ Real.sin (ξ₀ 0) ^ 2 = 3 / 4 := by
    rcases hξ₀ with rfl | rfl <;> simp [diracPointPlus_def, diracPointMinus_def, neg_div,
      cos_two_pi_div_three, sin_two_pi_div_three, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num
  have hre : (omegaDeriv ξ₀ u).re = Real.sin (ξ₀ 0) * (u 1 - u 0) := by
    simp [omegaDeriv, coordCLM, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, htrig.2.2.1]; ring
  have him : (omegaDeriv ξ₀ u).im = (-1 / 2 : ℝ) * (u 0 + u 1) := by
    simp [omegaDeriv, coordCLM, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, htrig.1, htrig.2.1]; ring
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, ← pow_two, ← pow_two, hre, him, mul_pow, htrig.2.2.2]
  nlinarith [sq_nonneg (u 0 - u 1)]

theorem exists_pos_haldaneOmega_ge_dist :
    ∃ μ₀ > 0, ∀ ξ : Fin 2 → ℝ, (∀ i, ξ i ∈ Set.Icc (-Real.pi) Real.pi) →
      μ₀ * min ‖ξ - diracPointPlus‖ ‖ξ - diracPointMinus‖ ≤ ‖haldaneOmega ξ‖ := by
  have hlocal {ξ₀ : Fin 2 → ℝ} (hξ₀ : ξ₀ = diracPointPlus ∨ ξ₀ = diracPointMinus) :
      ∃ δ > 0, ∀ ξ ∈ Metric.ball ξ₀ δ, (1 / 4 : ℝ) * ‖ξ - ξ₀‖ ≤ ‖haldaneOmega ξ‖ := by
    obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hasFDerivAt_iff_isLittleO.1 (hasFDerivAt_haldaneOmega ξ₀)).def
        (by norm_num : (0 : ℝ) < 1 / 4))
    have h0 : haldaneOmega ξ₀ = 0 :=
      hξ₀.elim (· ▸ haldaneOmega_diracPointPlus) (· ▸ haldaneOmega_diracPointMinus)
    refine ⟨δ, hδpos, fun ξ hξ ↦ ?_⟩
    have hb := hball ξ hξ; rw [h0, sub_zero] at hb
    have htri := norm_sub_le (haldaneOmega ξ) (haldaneOmega ξ - omegaDeriv ξ₀ (ξ - ξ₀))
    rw [sub_sub_cancel] at htri; linarith [half_norm_le_omegaDeriv hξ₀ (ξ - ξ₀)]
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hlocal (.inl rfl); obtain ⟨δ₂, hδ₂, hb₂⟩ := hlocal (.inr rfl)
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let U : Set (Fin 2 → ℝ) := Metric.ball diracPointPlus δ ∪ Metric.ball diracPointMinus δ
  have hUbd : ∀ ξ ∈ U,
      (1 / 4 : ℝ) * min ‖ξ - diracPointPlus‖ ‖ξ - diracPointMinus‖ ≤ ‖haldaneOmega ξ‖ := by
    rintro ξ (h | h)
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
        (hb₁ ξ (Metric.ball_subset_ball (min_le_left _ _) h))
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (hb₂ ξ (Metric.ball_subset_ball (min_le_right _ _) h))
  rcases (piBox \ U).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1 / 4, by norm_num, fun ξ hξ ↦ hUbd ξ <| by_contra fun hn ↦
      Set.eq_empty_iff_forall_notMem.1 hemp ξ ⟨fun _ _ ↦ hξ _, hn⟩⟩
  · obtain ⟨ξ₀, hξ₀mem, hξ₀min⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).diff
      (Metric.isOpen_ball.union Metric.isOpen_ball)).exists_isMinOn
        hne continuous_haldaneOmega.norm.continuousOn
    have hξ₀pos : 0 < ‖haldaneOmega ξ₀‖ := norm_pos_iff.2 fun h0 ↦
      ((haldaneOmega_eq_zero_iff fun i ↦ hξ₀mem.1 i trivial).1 h0).elim
        (fun h ↦ hξ₀mem.2 (.inl (h ▸ Metric.mem_ball_self hδ)))
        (fun h ↦ hξ₀mem.2 (.inr (h ▸ Metric.mem_ball_self hδ)))
    refine ⟨min (1 / 4) (‖haldaneOmega ξ₀‖ / (2 * Real.pi)),
      lt_min (by norm_num) (div_pos hξ₀pos (by linarith [Real.pi_pos])), fun ξ hξ ↦ ?_⟩
    by_cases hU : ξ ∈ U
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hUbd ξ hU)
    · have hdist_le : min ‖ξ - diracPointPlus‖ ‖ξ - diracPointMinus‖ ≤ 2 * Real.pi :=
        (min_le_left _ _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          fin_cases i <;> dsimp [diracPointPlus] <;> constructor <;>
            linarith [Real.pi_pos, (hξ 0).1, (hξ 0).2, (hξ 1).1, (hξ 1).2])
      exact (mul_le_mul (min_le_right _ _) hdist_le (by positivity) (by positivity)).trans <|
        (div_mul_cancel₀ _ (by positivity)).le.trans (hξ₀min ⟨fun _ _ ↦ hξ _, hU⟩)

private lemma isUnit_and_norm_ringInverse_of_bound {H : LatticeL2 2 →L[ℂ] LatticeL2 2}
    (hsa : IsSelfAdjoint H) {c : ℝ} (hc : 0 < c) (hbd : ∀ u : LatticeL2 2, c * ‖u‖ ≤ ‖H u‖) :
    IsUnit H ∧ ‖Ring.inverse H‖ ≤ c⁻¹ :=
  ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le (inv_nonneg.2 hc.le)
    (fun u ↦ (by field_simp [hc.ne'] : ‖u‖ = c⁻¹ * (c * ‖u‖)).trans_le
      (mul_le_mul_of_nonneg_left (hbd u) (inv_nonneg.2 hc.le))) fun u v huv ↦ by
    have h0 := hbd (u - v); rw [isSelfAdjoint_iff'.1 hsa] at huv
    rw [map_sub, huv, sub_self, norm_zero] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg _)))

private lemma disjoint_Ioo_spectrum_of_bound {H : LatticeL2 2 →L[ℂ] LatticeL2 2}
    (hsa : IsSelfAdjoint H) {c : ℝ} (hbd : ∀ u : LatticeL2 2, c * ‖u‖ ≤ ‖H u‖) :
    Disjoint (Set.Ioo (-c) c) (spectrum ℝ H) := by
  refine Set.disjoint_left.2 fun r hr ↦ spectrum.notMem_iff.2 ?_
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (LatticeL2 2 →L[ℂ] LatticeL2 2),
    Algebra.algebraMap_eq_smul_one]
  have hTsa : IsSelfAdjoint ((r : ℂ) • (1 : LatticeL2 2 →L[ℂ] LatticeL2 2) - H) := by
    rw [isSelfAdjoint_iff', map_sub, map_smulₛₗ, Complex.conj_ofReal, adjoint_one,
      isSelfAdjoint_iff'.1 hsa]
  refine (isUnit_and_norm_ringInverse_of_bound hTsa (sub_pos.2 (abs_lt.2 hr)) fun u ↦ ?_).1
  have htri := norm_sub_le ((r : ℂ) • u) ((r : ℂ) • u - H u)
  rw [sub_sub_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
  change (c - |r|) * ‖u‖ ≤ ‖(r : ℂ) • u - H u‖; linarith [hbd u]

theorem exists_pos_mul_norm_le_norm_haldaneHPos :
    ∃ lam₀ > 0, ∀ s ∈ Set.Ioc 0 1, ∀ u : LatticeL2 2, lam₀ * s * ‖u‖ ≤ ‖haldaneHPos s u‖ :=
  let ⟨l, hl, hb⟩ := exists_pos_haldaneLambda_ge
  ⟨l, hl, fun s hs ↦ mul_norm_le_norm_haldaneHPos_apply (mul_pos hl hs.1).le (hb s hs)⟩

theorem exists_pos_mul_norm_le_norm_haldaneHNeg :
    ∃ lam₀ > 0, ∀ s ∈ Set.Ioc 0 1, ∀ u : LatticeL2 2, lam₀ * s * ‖u‖ ≤ ‖haldaneHNeg s u‖ :=
  let ⟨l, hl, hb⟩ := exists_pos_haldaneLambda_ge
  ⟨l, hl, fun s hs ↦ mul_norm_le_norm_haldaneHNeg_apply (mul_pos hl hs.1).le (hb s hs)⟩

theorem norm_ringInverse_haldaneHPos_le {s c : ℝ} (hc : 0 < c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) : ‖Ring.inverse (haldaneHPos s)‖ ≤ c⁻¹ :=
  (isUnit_and_norm_ringInverse_of_bound (isSelfAdjoint_haldaneHPos s) hc
    (mul_norm_le_norm_haldaneHPos_apply hc.le hl)).2

theorem norm_ringInverse_haldaneHNeg_le {s c : ℝ} (hc : 0 < c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) : ‖Ring.inverse (haldaneHNeg s)‖ ≤ c⁻¹ :=
  (isUnit_and_norm_ringInverse_of_bound (isSelfAdjoint_haldaneHNeg s) hc
    (mul_norm_le_norm_haldaneHNeg_apply hc.le hl)).2

theorem disjoint_Ioo_spectrum_haldaneHPos {s c : ℝ} (hc : 0 < c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) :
    Disjoint (Set.Ioo (-c) c) (spectrum ℝ (haldaneHPos s)) :=
  disjoint_Ioo_spectrum_of_bound (isSelfAdjoint_haldaneHPos s)
    (mul_norm_le_norm_haldaneHPos_apply hc.le hl)

theorem disjoint_Ioo_spectrum_haldaneHNeg {s c : ℝ} (hc : 0 < c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) :
    Disjoint (Set.Ioo (-c) c) (spectrum ℝ (haldaneHNeg s)) :=
  disjoint_Ioo_spectrum_of_bound (isSelfAdjoint_haldaneHNeg s)
    (mul_norm_le_norm_haldaneHNeg_apply hc.le hl)

theorem isSpectralGap_haldaneHPos {s c : ℝ} (hc : 0 < c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) :
    IsSpectralGap (haldaneHPos s) (Set.Ioo (-c) c) :=
  isSpectralGap_iff.2 ⟨⟨0, by linarith, hc⟩, Set.ordConnected_Ioo,
    disjoint_Ioo_spectrum_haldaneHPos hc hl⟩

theorem isSpectralGap_haldaneHNeg {s c : ℝ} (hc : 0 < c)
    (hl : ∀ ξ : Fin 2 → ℝ, c ≤ haldaneLambda s ξ) :
    IsSpectralGap (haldaneHNeg s) (Set.Ioo (-c) c) :=
  isSpectralGap_iff.2 ⟨⟨0, by linarith, hc⟩, Set.ordConnected_Ioo,
    disjoint_Ioo_spectrum_haldaneHNeg hc hl⟩

theorem exists_pos_isSpectralGap_haldaneHPos : ∃ lam₀ > 0, ∀ s ∈ Set.Ioc 0 1,
    IsSpectralGap (haldaneHPos s) (Set.Ioo (-(lam₀ * s)) (lam₀ * s)) :=
  let ⟨l, hl, hb⟩ := exists_pos_haldaneLambda_ge
  ⟨l, hl, fun s hs ↦ isSpectralGap_haldaneHPos (mul_pos hl hs.1) (hb s hs)⟩

theorem exists_pos_isSpectralGap_haldaneHNeg : ∃ lam₀ > 0, ∀ s ∈ Set.Ioc 0 1,
    IsSpectralGap (haldaneHNeg s) (Set.Ioo (-(lam₀ * s)) (lam₀ * s)) :=
  let ⟨l, hl, hb⟩ := exists_pos_haldaneLambda_ge
  ⟨l, hl, fun s hs ↦ isSpectralGap_haldaneHNeg (mul_pos hl hs.1) (hb s hs)⟩

theorem isUnit_haldaneHPos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) : IsUnit (haldaneHPos s) :=
  let ⟨_, hl, hb⟩ := exists_pos_haldaneLambda_ge
  (isUnit_and_norm_ringInverse_of_bound (isSelfAdjoint_haldaneHPos s) (mul_pos hl hs.1)
    (mul_norm_le_norm_haldaneHPos_apply (mul_pos hl hs.1).le (hb s hs))).1

theorem isUnit_haldaneHNeg {s : ℝ} (hs : s ∈ Set.Ioc 0 1) : IsUnit (haldaneHNeg s) :=
  let ⟨_, hl, hb⟩ := exists_pos_haldaneLambda_ge
  (isUnit_and_norm_ringInverse_of_bound (isSelfAdjoint_haldaneHNeg s) (mul_pos hl hs.1)
    (mul_norm_le_norm_haldaneHNeg_apply (mul_pos hl hs.1).le (hb s hs))).1

theorem notMem_spectrum_zero_haldaneHPos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    (0 : ℝ) ∉ spectrum ℝ (haldaneHPos s) := by
  rw [spectrum.notMem_iff, map_zero, zero_sub]; exact (isUnit_haldaneHPos hs).neg

theorem notMem_spectrum_zero_haldaneHNeg {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    (0 : ℝ) ∉ spectrum ℝ (haldaneHNeg s) := by
  rw [spectrum.notMem_iff, map_zero, zero_sub]; exact (isUnit_haldaneHNeg hs).neg

end Papers.arxiv_2311_00918
