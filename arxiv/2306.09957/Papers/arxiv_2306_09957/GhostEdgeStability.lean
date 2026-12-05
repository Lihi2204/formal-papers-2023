module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.NeumannDropping
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2306_09957.ProjectionOperators

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Ghosted-Edge Staggered Projection and Adaptive Convergence Analysis

Formalization of Section 3.3.3–3.3.4 (`main.tex`, `lines 496–596`) under standard Lean axioms:
`staggeredProjection`, `ghostEdgeProjection`
($P_{\tilde E}$), `ghostEdgeComplement` ($Q_{\tilde E} = I - P_{\tilde E}$),
`complement_mul_proj_eq_zero`, intertwining transfer of compressible eigenvalues, additive
splitting `iterOp_eq_proj_add_err` and Neumann power expansions
`iterOp_pow_succ_eq_neumannTruncated` and `iterOp_pow_succ_eq_sum` of $M = I - I_p Q_{\tilde E}$,
spectral-radius and $L^2$-norm convergence criteria to $P (I - \varepsilon Q)^{-1}$, partial
converse excluding eigenvalue $1$
from $\sigma(\varepsilon Q)$, and a $2 \times 2$ sharpness counterexample
(`exists_iterOp_tendsto_with_spectralRadius_one_fin_two`) refuting the literal equivalence in
Section 3.3.4 (`lines 574–578`).
-/

public section

namespace Papers.arxiv_2306_09957

open Filter
open scoped Matrix NNReal ENNReal Topology

private lemma map_mul_ringHom {m n p R R' : Type*} [Fintype n] [Semiring R] [Semiring R']
    (f : R →+* R') (A : Matrix m n R) (B : Matrix n p R) :
    (A * B).map f = A.map f * B.map f := by ext i j; simp [Matrix.mul_apply]
private lemma map_sub_ringHom {m n R R' : Type*} [Ring R] [Ring R'] (f : R →+* R')
    (A B : Matrix m n R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
private lemma map_one_ringHom {n R R' : Type*} [DecidableEq n] [Ring R] [Ring R'] (f : R →+* R') :
    (1 : Matrix n n R).map f = 1 := Matrix.map_one f f.map_zero f.map_one
private lemma map_mul_ofReal {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  map_mul_ringHom Complex.ofRealHom A B
private lemma map_sub_ofReal {m n : Type*} (A B : Matrix m n ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal :=
  map_sub_ringHom Complex.ofRealHom A B
private lemma map_one_ofReal {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := map_one_ringHom Complex.ofRealHom
private lemma map_pow_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k :=
  Matrix.map_pow A Complex.ofRealHom k
private lemma continuous_map_ofReal {V : Type*} :
    Continuous (fun A : Matrix V V ℝ ↦ A.map Complex.ofReal) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
private lemma continuous_mul_left_matrix {m n p R : Type*} [Fintype n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (A : Matrix m n R) :
    Continuous (fun B : Matrix n p R ↦ A * B) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_; simp only [Matrix.mul_apply]; fun_prop
private lemma continuous_mulVec_const {V R : Type*} [Fintype V] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (v : V → R) :
    Continuous (fun A : Matrix V V R ↦ A *ᵥ v) := by
  refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop

/-! ### Ghosted-edge staggered projection and adaptive convergence analysis -/

section GhostEdgeDefs
variable {E Et N Nt R : Type*} [Fintype N] [Fintype Nt] [Ring R]

/-- The ghosted-edge complement operator `G * I_NNt * S * D` on ghosted edges `Et`. -/
def ghostEdgeComplement (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) : Matrix Et Et R := G * I_NNt * S * D

/-- Definitional expansion of `ghostEdgeComplement`. -/
theorem ghostEdgeComplement_def (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) : ghostEdgeComplement G I_NNt S D = G * I_NNt * S * D := by rfl

/-- When `G = 0`, `ghostEdgeComplement` vanishes. -/
@[simp, grind =] theorem ghostEdgeComplement_zero_left (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) : ghostEdgeComplement (0 : Matrix Et Nt R) I_NNt S D = 0 := by
  simp [ghostEdgeComplement_def]

/-- When `I_NNt = 0`, `ghostEdgeComplement` vanishes. -/
@[simp, grind =] theorem ghostEdgeComplement_zero_interp (G : Matrix Et Nt R) (S : Matrix N N R)
    (D : Matrix N Et R) : ghostEdgeComplement G (0 : Matrix Nt N R) S D = 0 := by
  simp [ghostEdgeComplement_def]

/-- When `S = 0`, `ghostEdgeComplement` vanishes. -/
@[simp, grind =] theorem ghostEdgeComplement_zero_mid (G : Matrix Et Nt R)
    (I_NNt : Matrix Nt N R) (D : Matrix N Et R) :
    ghostEdgeComplement G I_NNt (0 : Matrix N N R) D = 0 := by simp [ghostEdgeComplement_def]

/-- When `D = 0`, `ghostEdgeComplement` vanishes. -/
@[simp, grind =] theorem ghostEdgeComplement_zero_right (G : Matrix Et Nt R)
    (I_NNt : Matrix Nt N R) (S : Matrix N N R) :
    ghostEdgeComplement G I_NNt S (0 : Matrix N Et R) = 0 := by simp [ghostEdgeComplement_def]

/-- Mapping a ring homomorphism commutes with `ghostEdgeComplement`. -/
@[simp, grind =] theorem ghostEdgeComplement_map_ringHom {R' : Type*} [Ring R'] (f : R →+* R')
    (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R) (D : Matrix N Et R) :
    (ghostEdgeComplement G I_NNt S D).map f =
      ghostEdgeComplement (G.map f) (I_NNt.map f) (S.map f) (D.map f) := by
  rw [ghostEdgeComplement_def, ghostEdgeComplement_def, map_mul_ringHom, map_mul_ringHom,
    map_mul_ringHom]

/-- Complexification commutes with `ghostEdgeComplement`. -/
@[simp, grind =] theorem ghostEdgeComplement_map_ofReal {G : Matrix Et Nt ℝ}
    {I_NNt : Matrix Nt N ℝ} {S : Matrix N N ℝ} {D : Matrix N Et ℝ} :
    (ghostEdgeComplement G I_NNt S D).map Complex.ofReal =
      ghostEdgeComplement (G.map Complex.ofReal) (I_NNt.map Complex.ofReal)
        (S.map Complex.ofReal) (D.map Complex.ofReal) :=
  ghostEdgeComplement_map_ringHom Complex.ofRealHom G I_NNt S D

section GhostEdgeProjectionDef
variable [DecidableEq Et]

/-- The ghosted-edge projection `1 - G * I_NNt * S * D` on `Et`. -/
def ghostEdgeProjection (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) : Matrix Et Et R := nodalProjection (G * I_NNt) S D

/-- Definitional expansion of `ghostEdgeProjection`. -/
theorem ghostEdgeProjection_def (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) : ghostEdgeProjection G I_NNt S D = 1 - G * I_NNt * S * D := by
  rw [ghostEdgeProjection, nodalProjection_def]

/-- Identification of `ghostEdgeProjection` with `nodalProjection (G * I_NNt) S D`. -/
theorem ghostEdgeProjection_eq_nodalProjection (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R)
    (S : Matrix N N R) (D : Matrix N Et R) :
    ghostEdgeProjection G I_NNt S D = nodalProjection (G * I_NNt) S D := by rfl

/-- `ghostEdgeProjection` equals `1 - ghostEdgeComplement`. -/
theorem ghostEdgeProjection_eq_one_sub (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R)
    (S : Matrix N N R) (D : Matrix N Et R) :
    ghostEdgeProjection G I_NNt S D = 1 - ghostEdgeComplement G I_NNt S D := by
  rw [ghostEdgeProjection_def, ghostEdgeComplement_def]

/-- `ghostEdgeComplement` equals `1 - ghostEdgeProjection`. -/
theorem ghostEdgeComplement_eq_one_sub (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R)
    (S : Matrix N N R) (D : Matrix N Et R) :
    ghostEdgeComplement G I_NNt S D = 1 - ghostEdgeProjection G I_NNt S D := by
  rw [ghostEdgeProjection_eq_one_sub, sub_sub_cancel]

/-- `ghostEdgeProjection + ghostEdgeComplement = 1`. -/
@[simp] theorem ghostEdgeProjection_add_ghostEdgeComplement (G : Matrix Et Nt R)
    (I_NNt : Matrix Nt N R) (S : Matrix N N R) (D : Matrix N Et R) :
    ghostEdgeProjection G I_NNt S D + ghostEdgeComplement G I_NNt S D = 1 := by
  rw [ghostEdgeProjection_eq_one_sub, sub_add_cancel]

/-- When `G = 0`, `ghostEdgeProjection` reduces to the identity. -/
@[simp, grind =] theorem ghostEdgeProjection_zero_left (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) : ghostEdgeProjection (0 : Matrix Et Nt R) I_NNt S D = 1 := by
  simp [ghostEdgeProjection_def]

/-- When `I_NNt = 0`, `ghostEdgeProjection` reduces to the identity. -/
@[simp, grind =] theorem ghostEdgeProjection_zero_interp (G : Matrix Et Nt R) (S : Matrix N N R)
    (D : Matrix N Et R) : ghostEdgeProjection G (0 : Matrix Nt N R) S D = 1 := by
  simp [ghostEdgeProjection_def]

/-- When `S = 0`, `ghostEdgeProjection` reduces to the identity. -/
@[simp, grind =] theorem ghostEdgeProjection_zero_mid (G : Matrix Et Nt R)
    (I_NNt : Matrix Nt N R) (D : Matrix N Et R) :
    ghostEdgeProjection G I_NNt (0 : Matrix N N R) D = 1 := by simp [ghostEdgeProjection_def]

/-- When `D = 0`, `ghostEdgeProjection` reduces to the identity. -/
@[simp, grind =] theorem ghostEdgeProjection_zero_right (G : Matrix Et Nt R)
    (I_NNt : Matrix Nt N R) (S : Matrix N N R) :
    ghostEdgeProjection G I_NNt S (0 : Matrix N Et R) = 1 := by simp [ghostEdgeProjection_def]

/-- Mapping a ring homomorphism commutes with `ghostEdgeProjection`. -/
@[simp, grind =] theorem ghostEdgeProjection_map_ringHom {R' : Type*} [Ring R'] (f : R →+* R')
    (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R) (D : Matrix N Et R) :
    (ghostEdgeProjection G I_NNt S D).map f =
      ghostEdgeProjection (G.map f) (I_NNt.map f) (S.map f) (D.map f) := by
  rw [ghostEdgeProjection_eq_nodalProjection, ghostEdgeProjection_eq_nodalProjection,
    nodalProjection_map_ringHom, map_mul_ringHom]

/-- Complexification commutes with `ghostEdgeProjection`. -/
@[simp, grind =] theorem ghostEdgeProjection_map_ofReal {G : Matrix Et Nt ℝ}
    {I_NNt : Matrix Nt N ℝ} {S : Matrix N N ℝ} {D : Matrix N Et ℝ} :
    (ghostEdgeProjection G I_NNt S D).map Complex.ofReal =
      ghostEdgeProjection (G.map Complex.ofReal) (I_NNt.map Complex.ofReal)
        (S.map Complex.ofReal) (D.map Complex.ofReal) :=
  ghostEdgeProjection_map_ringHom Complex.ofRealHom G I_NNt S D
end GhostEdgeProjectionDef

section StaggeredProjectionDef
variable [Fintype Et] [DecidableEq E]

/-- The staggered projection `1 - I_EtE * G * I_NNt * S * D * I_EEt` on edges `E`. -/
def staggeredProjection (I_EtE : Matrix E Et R) (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R)
    (S : Matrix N N R) (D : Matrix N Et R) (I_EEt : Matrix Et E R) : Matrix E E R :=
  1 - I_EtE * G * I_NNt * S * D * I_EEt

/-- Definitional expansion of `staggeredProjection`. -/
theorem staggeredProjection_def (I_EtE : Matrix E Et R) (G : Matrix Et Nt R)
    (I_NNt : Matrix Nt N R) (S : Matrix N N R) (D : Matrix N Et R) (I_EEt : Matrix Et E R) :
    staggeredProjection I_EtE G I_NNt S D I_EEt = 1 - I_EtE * G * I_NNt * S * D * I_EEt := by rfl

/-- When `I_EtE = 0`, `staggeredProjection` reduces to the identity. -/
@[simp, grind =] theorem staggeredProjection_zero_left (G : Matrix Et Nt R)
    (I_NNt : Matrix Nt N R) (S : Matrix N N R) (D : Matrix N Et R) (I_EEt : Matrix Et E R) :
    staggeredProjection (0 : Matrix E Et R) G I_NNt S D I_EEt = 1 := by
  simp [staggeredProjection_def]

/-- When `I_EEt = 0`, `staggeredProjection` reduces to the identity. -/
@[simp, grind =] theorem staggeredProjection_zero_right (I_EtE : Matrix E Et R)
    (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R) (D : Matrix N Et R) :
    staggeredProjection I_EtE G I_NNt S D (0 : Matrix Et E R) = 1 := by
  simp [staggeredProjection_def]

/-- Mapping a ring homomorphism commutes with `staggeredProjection`. -/
@[simp, grind =] theorem staggeredProjection_map_ringHom {R' : Type*} [Ring R'] (f : R →+* R')
    (I_EtE : Matrix E Et R) (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) (I_EEt : Matrix Et E R) :
    (staggeredProjection I_EtE G I_NNt S D I_EEt).map f =
      staggeredProjection (I_EtE.map f) (G.map f) (I_NNt.map f) (S.map f) (D.map f)
        (I_EEt.map f) := by
  rw [staggeredProjection_def, staggeredProjection_def, map_sub_ringHom, map_one_ringHom,
    map_mul_ringHom, map_mul_ringHom, map_mul_ringHom, map_mul_ringHom, map_mul_ringHom]

/-- Factorization of `staggeredProjection` through `ghostEdgeProjection` when
`I_EtE * I_EEt = 1`. -/
theorem staggeredProjection_eq [DecidableEq Et] {I_EtE : Matrix E Et R} {G : Matrix Et Nt R}
    {I_NNt : Matrix Nt N R} {S : Matrix N N R} {D : Matrix N Et R} {I_EEt : Matrix Et E R}
    (hI : I_EtE * I_EEt = 1) :
    staggeredProjection I_EtE G I_NNt S D I_EEt =
      I_EtE * ghostEdgeProjection G I_NNt S D * I_EEt := by
  rw [staggeredProjection_def, ghostEdgeProjection_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hI]
  simp only [Matrix.mul_assoc]
end StaggeredProjectionDef
end GhostEdgeDefs

section GhostEdgeIdempotence
variable {Et N Nt R : Type*} [Fintype Et] [Fintype N] [Fintype Nt] [DecidableEq Et] [Ring R]

/-- **Idempotence of `P_Et`**: if `D * (G * I_NNt) * S * D = D`, then `P_Et * P_Et = P_Et`. -/
theorem ghostEdgeProjection_mul_self {G : Matrix Et Nt R} {I_NNt : Matrix Nt N R}
    {S : Matrix N N R} {D : Matrix N Et R} (h : D * (G * I_NNt) * S * D = D) :
    ghostEdgeProjection G I_NNt S D * ghostEdgeProjection G I_NNt S D =
      ghostEdgeProjection G I_NNt S D := nodalProjection_mul_self h

omit [DecidableEq Et] in
/-- **Idempotence of `Q_Et`**: if `D * (G * I_NNt) * S * D = D`, then `Q_Et * Q_Et = Q_Et`. -/
theorem ghostEdgeComplement_mul_self {G : Matrix Et Nt R} {I_NNt : Matrix Nt N R}
    {S : Matrix N N R} {D : Matrix N Et R} (h : D * (G * I_NNt) * S * D = D) :
    ghostEdgeComplement G I_NNt S D * ghostEdgeComplement G I_NNt S D =
      ghostEdgeComplement G I_NNt S D := by
  rw [ghostEdgeComplement_def]
  calc G * I_NNt * S * D * (G * I_NNt * S * D)
      = G * I_NNt * S * (D * (G * I_NNt) * S * D) := by simp only [Matrix.mul_assoc]
    _ = G * I_NNt * S * D := by rw [h]

/-- **Complement-projection orthogonality**: if `D * (G * I_NNt) * S * D = D`, then
`Q_Et * P_Et = 0`. -/
theorem ghostEdgeComplement_mul_ghostEdgeProjection {G : Matrix Et Nt R}
    {I_NNt : Matrix Nt N R} {S : Matrix N N R} {D : Matrix N Et R}
    (h : D * (G * I_NNt) * S * D = D) :
    ghostEdgeComplement G I_NNt S D * ghostEdgeProjection G I_NNt S D = 0 := by
  rw [ghostEdgeProjection_eq_one_sub, Matrix.mul_sub, Matrix.mul_one,
    ghostEdgeComplement_mul_self h, sub_self]

/-- **Projection-complement orthogonality**: if `D * (G * I_NNt) * S * D = D`, then
`P_Et * Q_Et = 0`. -/
theorem ghostEdgeProjection_mul_ghostEdgeComplement {G : Matrix Et Nt R}
    {I_NNt : Matrix Nt N R} {S : Matrix N N R} {D : Matrix N Et R}
    (h : D * (G * I_NNt) * S * D = D) :
    ghostEdgeProjection G I_NNt S D * ghostEdgeComplement G I_NNt S D = 0 := by
  rw [ghostEdgeProjection_eq_one_sub, Matrix.sub_mul, Matrix.one_mul,
    ghostEdgeComplement_mul_self h, sub_self]
end GhostEdgeIdempotence

section GhostEdgeUnitLaplacian
variable {Et N Nt R : Type*} [Fintype Et] [Fintype N] [Fintype Nt]
  [DecidableEq Et] [DecidableEq N] [CommRing R]

omit [DecidableEq Et] in
private lemma ghost_laplacian_inv_cond {G : Matrix Et Nt R} {I_NNt : Matrix Nt N R}
    {D : Matrix N Et R} (hL : IsUnit (D * (G * I_NNt))) :
    D * (G * I_NNt) * (D * (G * I_NNt))⁻¹ * D = D := by
  rw [Matrix.mul_nonsing_inv (D * (G * I_NNt))
    ((D * (G * I_NNt)).isUnit_iff_isUnit_det.mp hL), Matrix.one_mul]

/-- Unit-Laplacian idempotence of `ghostEdgeProjection`. -/
theorem ghostEdgeProjection_inv_mul_self {G : Matrix Et Nt R} {I_NNt : Matrix Nt N R}
    {D : Matrix N Et R} (hL : IsUnit (D * (G * I_NNt))) :
    ghostEdgeProjection G I_NNt (D * (G * I_NNt))⁻¹ D *
        ghostEdgeProjection G I_NNt (D * (G * I_NNt))⁻¹ D =
      ghostEdgeProjection G I_NNt (D * (G * I_NNt))⁻¹ D :=
  ghostEdgeProjection_mul_self (ghost_laplacian_inv_cond hL)

omit [DecidableEq Et] in
/-- Unit-Laplacian idempotence of `ghostEdgeComplement`. -/
theorem ghostEdgeComplement_inv_mul_self {G : Matrix Et Nt R} {I_NNt : Matrix Nt N R}
    {D : Matrix N Et R} (hL : IsUnit (D * (G * I_NNt))) :
    ghostEdgeComplement G I_NNt (D * (G * I_NNt))⁻¹ D *
        ghostEdgeComplement G I_NNt (D * (G * I_NNt))⁻¹ D =
      ghostEdgeComplement G I_NNt (D * (G * I_NNt))⁻¹ D :=
  ghostEdgeComplement_mul_self (ghost_laplacian_inv_cond hL)

/-- Unit-Laplacian orthogonality `Q_Et * P_Et = 0`. -/
theorem ghostEdgeComplement_inv_mul_ghostEdgeProjection {G : Matrix Et Nt R}
    {I_NNt : Matrix Nt N R} {D : Matrix N Et R} (hL : IsUnit (D * (G * I_NNt))) :
    ghostEdgeComplement G I_NNt (D * (G * I_NNt))⁻¹ D *
      ghostEdgeProjection G I_NNt (D * (G * I_NNt))⁻¹ D = 0 :=
  ghostEdgeComplement_mul_ghostEdgeProjection (ghost_laplacian_inv_cond hL)

/-- Unit-Laplacian orthogonality `P_Et * Q_Et = 0`. -/
theorem ghostEdgeProjection_inv_mul_ghostEdgeComplement {G : Matrix Et Nt R}
    {I_NNt : Matrix Nt N R} {D : Matrix N Et R} (hL : IsUnit (D * (G * I_NNt))) :
    ghostEdgeProjection G I_NNt (D * (G * I_NNt))⁻¹ D *
      ghostEdgeComplement G I_NNt (D * (G * I_NNt))⁻¹ D = 0 :=
  ghostEdgeProjection_mul_ghostEdgeComplement (ghost_laplacian_inv_cond hL)
end GhostEdgeUnitLaplacian

section EigenvalueTransfer
variable {V Et N Nt : Type*} [Fintype V] [Fintype Et] [Fintype N] [Fintype Nt]
  [DecidableEq V] [DecidableEq Et]

/-- **Intertwining identity between collocated nodal projection and `M = 1 - I_p * Q_Et`**:
for `P_N = nodalProjection (B * G * I_NNt) S (D * A)`, `Q_Et = ghostEdgeComplement G I_NNt S D`,
`I_p = A * B`, and `M = 1 - I_p * Q_Et`, we have `A * P_N = M * A`. -/
theorem intertwining_nodalProjection {R : Type*} [Ring R] (A : Matrix Et V R)
    (B : Matrix V Et R) (G : Matrix Et Nt R) (I_NNt : Matrix Nt N R) (S : Matrix N N R)
    (D : Matrix N Et R) :
    A * nodalProjection (B * G * I_NNt) S (D * A) =
      (1 - (A * B) * ghostEdgeComplement G I_NNt S D) * A := by
  rw [nodalProjection_def, ghostEdgeComplement_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Complexified intertwining identity `A_ℂ * (P_N)_ℂ = M_ℂ * A_ℂ`. -/
theorem intertwining_nodalProjection_map_ofReal (A : Matrix Et V ℝ) (B : Matrix V Et ℝ)
    (G : Matrix Et Nt ℝ) (I_NNt : Matrix Nt N ℝ) (S : Matrix N N ℝ) (D : Matrix N Et ℝ) :
    (A.map Complex.ofReal) * (nodalProjection (B * G * I_NNt) S (D * A)).map Complex.ofReal =
      ((1 - (A * B) * ghostEdgeComplement G I_NNt S D).map Complex.ofReal) *
        (A.map Complex.ofReal) := by
  rw [← map_mul_ofReal, ← map_mul_ofReal, intertwining_nodalProjection]

/-- **Compressible eigenvalue transfer (real form)**: if `P_N *ᵥ X = μ • X` and
`(D * A) *ᵥ X ≠ 0`, then `Y := A *ᵥ X` is nonzero and satisfies `M *ᵥ Y = μ • Y`. -/
theorem eigenvalue_transfer_real {R : Type*} [CommRing R] {A : Matrix Et V R}
    {B : Matrix V Et R} {G : Matrix Et Nt R} {I_NNt : Matrix Nt N R} {S : Matrix N N R}
    {D : Matrix N Et R} {X : V → R} {μ : R}
    (hPX : nodalProjection (B * G * I_NNt) S (D * A) *ᵥ X = μ • X)
    (hcomp : (D * A) *ᵥ X ≠ 0) :
    A *ᵥ X ≠ 0 ∧
      (1 - (A * B) * ghostEdgeComplement G I_NNt S D) *ᵥ (A *ᵥ X) = μ • (A *ᵥ X) := by
  refine ⟨fun h0 ↦ hcomp (by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]), ?_⟩
  rw [Matrix.mulVec_mulVec, ← intertwining_nodalProjection, ← Matrix.mulVec_mulVec, hPX,
    Matrix.mulVec_smul]

/-- **Compressible eigenvalue transfer (complex form)**: if `(P_N)_ℂ *ᵥ X = μ • X` and
`(D * A)_ℂ *ᵥ X ≠ 0`, then `Y := A_ℂ *ᵥ X` is nonzero and satisfies `M_ℂ *ᵥ Y = μ • Y`. -/
theorem eigenvalue_transfer_complex {A : Matrix Et V ℝ} {B : Matrix V Et ℝ}
    {G : Matrix Et Nt ℝ} {I_NNt : Matrix Nt N ℝ} {S : Matrix N N ℝ} {D : Matrix N Et ℝ}
    {X : V → ℂ} {μ : ℂ}
    (hPX : (nodalProjection (B * G * I_NNt) S (D * A)).map Complex.ofReal *ᵥ X = μ • X)
    (hcomp : (D * A).map Complex.ofReal *ᵥ X ≠ 0) :
    (A.map Complex.ofReal) *ᵥ X ≠ 0 ∧
      ((1 - (A * B) * ghostEdgeComplement G I_NNt S D).map Complex.ofReal) *ᵥ
        ((A.map Complex.ofReal) *ᵥ X) = μ • ((A.map Complex.ofReal) *ᵥ X) := by
  refine ⟨fun h0 ↦ hcomp (by rw [map_mul_ofReal, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]),
    ?_⟩
  rw [Matrix.mulVec_mulVec, ← intertwining_nodalProjection_map_ofReal,
    ← Matrix.mulVec_mulVec, hPX, Matrix.mulVec_smul]
end EigenvalueTransfer

section IterOpExpansion
variable {Et R : Type*} [Fintype Et] [DecidableEq Et] [Ring R]

/-- **Splitting of the error-propagation operator**: for `Q = 1 - P` and `ε = 1 - I_p`,
`1 - I_p * Q = P + ε * Q`. -/
theorem iterOp_eq_proj_add_err (P I_p : Matrix Et Et R) :
    1 - I_p * (1 - P) = P + (1 - I_p) * (1 - P) := by
  rw [Matrix.sub_mul, Matrix.one_mul, add_sub_assoc', add_sub_cancel]

/-- **Complement-projection orthogonality**: if `P * P = P`, then `(1 - P) * P = 0`. -/
theorem complement_mul_proj_eq_zero {P : Matrix Et Et R} (hP : P * P = P) : (1 - P) * P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]

/-- **Power expansion of `M` (Neumann-truncated form)**: if `P * P = P`, then for every
`k : ℕ`, `(1 - I_p * (1 - P)) ^ (k + 1) = P * ((1 - I_p) * (1 - P)).neumannTruncated k +
((1 - I_p) * (1 - P)) ^ (k + 1)`. -/
theorem iterOp_pow_succ_eq_neumannTruncated {P : Matrix Et Et R} (hP : P * P = P)
    (I_p : Matrix Et Et R) (k : ℕ) :
    (1 - I_p * (1 - P)) ^ (k + 1) =
      P * ((1 - I_p) * (1 - P)).neumannTruncated k + ((1 - I_p) * (1 - P)) ^ (k + 1) := by
  set Q : Matrix Et Et R := 1 - P
  set ε : Matrix Et Et R := 1 - I_p
  set M : Matrix Et Et R := 1 - I_p * Q
  have hM : M = P + ε * Q := iterOp_eq_proj_add_err P I_p
  have hQP : Q * P = 0 := complement_mul_proj_eq_zero hP
  induction k with
  | zero => simp [hM]
  | succ k ih =>
    rw [pow_succ', ih, hM, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc P P _, hP,
      show (ε * Q) * (P * (ε * Q).neumannTruncated k) = 0 by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc ε Q P, hQP, Matrix.mul_zero, Matrix.zero_mul],
      zero_add, add_assoc, ← add_assoc (P * (ε * Q).neumannTruncated k),
      ← Matrix.mul_add P ((ε * Q).neumannTruncated k) ((ε * Q) ^ (k + 1)),
      ← Matrix.neumannTruncated_succ, ← pow_succ']

/-- **Power expansion of `M` (explicit sum form)**: if `P * P = P`, then for every `k : ℕ`,
`(1 - I_p * (1 - P)) ^ (k + 1) = P * (∑ i ∈ Finset.range (k + 1), ((1 - I_p) * (1 - P)) ^ i) +
((1 - I_p) * (1 - P)) ^ (k + 1)`. -/
theorem iterOp_pow_succ_eq_sum {P : Matrix Et Et R} (hP : P * P = P) (I_p : Matrix Et Et R)
    (k : ℕ) :
    (1 - I_p * (1 - P)) ^ (k + 1) =
      P * (∑ i ∈ Finset.range (k + 1), ((1 - I_p) * (1 - P)) ^ i) +
        ((1 - I_p) * (1 - P)) ^ (k + 1) := by
  rw [← Matrix.neumannTruncated_def]; exact iterOp_pow_succ_eq_neumannTruncated hP I_p k
end IterOpExpansion

section IterOpConvergence
variable {Et : Type*} [Fintype Et] [DecidableEq Et]

private lemma tendsto_pow_real_of_complex {T : Matrix Et Et ℝ}
    (hC : Tendsto (fun k : ℕ ↦ (T.map Complex.ofReal) ^ k) atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hre : Tendsto (fun k : ℕ ↦ (((T.map Complex.ofReal) ^ k) i j).re) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Complex.continuous_re.tendsto 0).comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC i) j)
  have hre_eq : ∀ k : ℕ, (((T.map Complex.ofReal) ^ k) i j).re = (T ^ k) i j := fun k ↦ by
    rw [← map_pow_ofReal]; rfl
  simpa [hre_eq] using hre

/-- **Spectral-radius sufficient condition for convergence of `M ^ k`**: if `P * P = P` and
`spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1`, then `1 - T` is a unit,
`T ^ k → 0`, `T.neumannTruncated k → (1 - T)⁻¹`, and `M ^ k → P * (1 - T)⁻¹`. -/
theorem tendsto_iterOp_of_spectralRadius_lt_one {P I_p : Matrix Et Et ℝ} (hP : P * P = P)
    (hrho : spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1) :
    let T : Matrix Et Et ℝ := (1 - I_p) * (1 - P)
    let M : Matrix Et Et ℝ := 1 - I_p * (1 - P)
    IsUnit (1 - T) ∧
      Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ T.neumannTruncated k) atTop (nhds (1 - T)⁻¹) ∧
      Tendsto (fun k : ℕ ↦ M ^ k) atTop (nhds (P * (1 - T)⁻¹)) := by
  dsimp only
  set T : Matrix Et Et ℝ := (1 - I_p) * (1 - P)
  set TC : Matrix Et Et ℂ := T.map Complex.ofReal
  set M : Matrix Et Et ℝ := 1 - I_p * (1 - P)
  have h1TC_unit : IsUnit (1 - TC) := by
    simpa [resolventSet, spectrum, Algebra.algebraMap_eq_smul_one] using
      (spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hrho) :
        (1 : ℂ) ∈ resolventSet ℂ TC)
  have h1T_unit : IsUnit (1 - T) :=
    Matrix.isUnit_map_ofReal_iff.mp ((by rw [map_sub_ofReal, map_one_ofReal] :
      1 - TC = (1 - T).map Complex.ofReal) ▸ h1TC_unit)
  have hT_pow : Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) :=
    tendsto_pow_real_of_complex (((Matrix.tendsto_pow_atTop_nhds_zero_tfae TC).out 1 3).mpr hrho)
  have hT_pow_succ : Tendsto (fun k : ℕ ↦ T ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hT_pow
  have hT_neumann_eq : ∀ k : ℕ, T.neumannTruncated k = (1 - T)⁻¹ * (1 - T ^ (k + 1)) := fun k ↦ by
    rw [← Matrix.one_sub_mul_neumannTruncated T k, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (1 - T) ((1 - T).isUnit_iff_isUnit_det.mp h1T_unit), Matrix.one_mul]
  have hT_neumann : Tendsto (fun k : ℕ ↦ T.neumannTruncated k) atTop (nhds (1 - T)⁻¹) := by
    simp_rw [hT_neumann_eq]
    have hsub : Tendsto (fun k : ℕ ↦ 1 - T ^ (k + 1)) atTop (nhds (1 - (0 : Matrix Et Et ℝ))) :=
      tendsto_const_nhds.sub hT_pow_succ
    rw [sub_zero] at hsub
    simpa only [Function.comp_def, Matrix.mul_one] using
      ((continuous_mul_left_matrix (1 - T)⁻¹).tendsto 1).comp hsub
  have hM_succ : Tendsto (fun k : ℕ ↦ M ^ (k + 1)) atTop (nhds (P * (1 - T)⁻¹)) := by
    rw [show (fun k : ℕ ↦ M ^ (k + 1)) = fun k : ℕ ↦ P * T.neumannTruncated k + T ^ (k + 1) from
      funext fun k ↦ iterOp_pow_succ_eq_neumannTruncated hP I_p k]
    simpa only [Function.comp_def, add_zero] using
      (((continuous_mul_left_matrix P).tendsto (1 - T)⁻¹).comp hT_neumann).add hT_pow_succ
  exact ⟨h1T_unit, hT_pow, hT_neumann, (tendsto_add_atTop_iff_nat 1).mp hM_succ⟩

/-- **Strict eigenvalue bound for non-unit modes of `M`**: if `P * P = P` and
`spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1`, then every complex
eigenvalue `μ ≠ 1` of `(1 - I_p * (1 - P)).map Complex.ofReal` satisfies `‖μ‖ < 1`. -/
theorem eigenvalue_norm_lt_one_of_spectralRadius_lt_one {P I_p : Matrix Et Et ℝ} (hP : P * P = P)
    (hrho : spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1)
    {v : Et → ℂ} {μ : ℂ}
    (hMv : ((1 - I_p * (1 - P)).map Complex.ofReal) *ᵥ v = μ • v) (hv : v ≠ 0) (hμ : μ ≠ 1) :
    ‖μ‖ < 1 :=
  (matrixPow_limit_eigenvalue_dichotomy
    (tendsto_iterOp_of_spectralRadius_lt_one hP hrho).2.2.2 hMv hv).1.resolve_left hμ

section L2NormSufficient
open scoped Matrix.Norms.L2Operator

/-- **Complexification preserves strict `L2Operator` contraction**: if `‖A‖ < 1` for a real
matrix `A : Matrix Et Et ℝ`, then `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem spectralRadius_map_ofReal_lt_one_of_l2_opNorm_lt_one {A : Matrix Et Et ℝ}
    (hA : ‖A‖ < 1) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  rw [Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ x hx hAx
  let u : EuclideanSpace ℝ Et := WithLp.toLp 2 fun i ↦ (x i).re
  let w : EuclideanSpace ℝ Et := WithLp.toLp 2 fun i ↦ (x i).im
  have hdecomp : (A.map Complex.ofReal) *ᵥ x =
      Complex.ofReal ∘ (A *ᵥ u.ofLp) + Complex.I • (Complex.ofReal ∘ (A *ᵥ w.ofLp)) := by
    have hx_eq : x = Complex.ofReal ∘ u.ofLp + Complex.I • (Complex.ofReal ∘ w.ofLp) := by
      funext i; apply Complex.ext <;> simp [u, w]
    nth_rw 1 [hx_eq]; rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hmap : ∀ y : Et → ℝ, (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ y) =
        Complex.ofReal ∘ (A *ᵥ y) := fun y ↦ by
      ext i; exact (Complex.ofRealHom.map_mulVec A y i).symm
    rw [hmap u.ofLp, hmap w.ofLp]
  have hsum_lhs : ∑ i : Et, Complex.normSq (((A.map Complex.ofReal) *ᵥ x) i) =
      ‖μ‖ ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    have hcoord : ∀ i : Et, Complex.normSq (((A.map Complex.ofReal) *ᵥ x) i) =
        ‖μ‖ ^ 2 * ((u.ofLp i) ^ 2 + (w.ofLp i) ^ 2) := fun i ↦ by
      rw [hAx, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; simp [u, w, sq]
    simp_rw [hcoord, ← Finset.mul_sum, Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
  have hsum_rhs : ∑ i : Et, Complex.normSq (((A.map Complex.ofReal) *ᵥ x) i) =
      ‖A.toEuclideanLin u‖ ^ 2 + ‖A.toEuclideanLin w‖ ^ 2 := by
    have hcoord : ∀ i : Et, Complex.normSq (((A.map Complex.ofReal) *ᵥ x) i) =
        ((A *ᵥ u.ofLp) i) ^ 2 + ((A *ᵥ w.ofLp) i) ^ 2 := fun i ↦ by
      rw [hdecomp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.normSq_apply]; simp [sq]
    simp_rw [hcoord, Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    simp [Matrix.toLpLin_apply]
  have hnorm_le : ‖A.toEuclideanLin u‖ ^ 2 + ‖A.toEuclideanLin w‖ ^ 2 ≤
      ‖A‖ ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    have hu : ‖A.toEuclideanLin u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec u) 2
    have hw : ‖A.toEuclideanLin w‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec w) 2
    linarith
  have hpos : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have h0 : 0 < (u.ofLp i₀) ^ 2 + (w.ofLp i₀) ^ 2 := by
      have hsq : 0 < Complex.normSq (x i₀) := Complex.normSq_pos.mpr hi₀
      rwa [Complex.normSq_apply, ← sq, ← sq] at hsq
    have hle1 : (u.ofLp i₀) ^ 2 ≤ ∑ i : Et, ‖u.ofLp i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Et ↦ ‖u.ofLp i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀) |>.trans_eq' (by simp [Real.norm_eq_abs])
    have hle2 : (w.ofLp i₀) ^ 2 ≤ ∑ i : Et, ‖w.ofLp i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Et ↦ ‖w.ofLp i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀) |>.trans_eq' (by simp [Real.norm_eq_abs])
    linarith
  exact ((sq_le_sq₀ (norm_nonneg μ) (norm_nonneg A)).mp
    (by nlinarith [hsum_lhs, hsum_rhs, hnorm_le, hpos])).trans_lt hA

/-- **Operator-norm convergence condition (`‖ε * Q‖ < 1`)**: if `P * P = P` and
`‖(1 - I_p) * (1 - P)‖ < 1`, then `spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) <
1` and `(1 - I_p * (1 - P)) ^ k → P * (1 - (1 - I_p) * (1 - P))⁻¹`. -/
theorem tendsto_iterOp_of_l2_opNorm_mul_lt_one {P I_p : Matrix Et Et ℝ} (hP : P * P = P)
    (hnorm : ‖(1 - I_p) * (1 - P)‖ < 1) :
    spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1 ∧
      Tendsto (fun k : ℕ ↦ (1 - I_p * (1 - P)) ^ k) atTop
        (nhds (P * (1 - (1 - I_p) * (1 - P))⁻¹)) :=
  let hrho := spectralRadius_map_ofReal_lt_one_of_l2_opNorm_lt_one hnorm
  ⟨hrho, (tendsto_iterOp_of_spectralRadius_lt_one hP hrho).2.2.2⟩

/-- **Product-norm convergence condition (`‖ε‖ * ‖Q‖ < 1`)**: if `P * P = P` and
`‖1 - I_p‖ * ‖1 - P‖ < 1`, then `spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1`
and `(1 - I_p * (1 - P)) ^ k → P * (1 - (1 - I_p) * (1 - P))⁻¹`. -/
theorem tendsto_iterOp_of_l2_opNorm_mul_lt_one' {P I_p : Matrix Et Et ℝ} (hP : P * P = P)
    (hnorm : ‖1 - I_p‖ * ‖1 - P‖ < 1) :
    spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1 ∧
      Tendsto (fun k : ℕ ↦ (1 - I_p * (1 - P)) ^ k) atTop
        (nhds (P * (1 - (1 - I_p) * (1 - P))⁻¹)) :=
  tendsto_iterOp_of_l2_opNorm_mul_lt_one hP ((norm_mul_le _ _).trans_lt hnorm)

/-- **Reciprocal-norm convergence condition (`‖ε‖ < 1 / ‖Q‖`)**: if `P * P = P`,
`0 < ‖1 - P‖`, and `‖1 - I_p‖ < 1 / ‖1 - P‖`, then
`spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1` and
`(1 - I_p * (1 - P)) ^ k → P * (1 - (1 - I_p) * (1 - P))⁻¹`. -/
theorem tendsto_iterOp_of_l2_opNorm_lt_inv {P I_p : Matrix Et Et ℝ} (hP : P * P = P)
    (hQ : 0 < ‖1 - P‖) (hnorm : ‖1 - I_p‖ < 1 / ‖1 - P‖) :
    spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1 ∧
      Tendsto (fun k : ℕ ↦ (1 - I_p * (1 - P)) ^ k) atTop
        (nhds (P * (1 - (1 - I_p) * (1 - P))⁻¹)) :=
  tendsto_iterOp_of_l2_opNorm_mul_lt_one' hP ((lt_div_iff₀ hQ).mp hnorm)

/-- **Householder adapted-norm contraction for `ε * Q`**: if `0 ≤ r < 1` bounds every complex
eigenvalue of `((1 - I_p) * (1 - P)).map Complex.ofReal`, there exists a nonsingular `S` such
that `‖S * ((1 - I_p) * (1 - P)).map Complex.ofReal * S⁻¹‖ ≤ (r + 1) / 2 < 1`. -/
theorem exists_isUnit_l2_opNorm_conj_lt_one_of_forall_mem_spectrum {P I_p : Matrix Et Et ℝ}
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hspec : ∀ μ ∈ spectrum ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal), ‖μ‖ ≤ r) :
    ∃ S : Matrix Et Et ℂ, IsUnit S ∧
      ‖S * (((1 - I_p) * (1 - P)).map Complex.ofReal) * S⁻¹‖ ≤ (r + 1) / 2 ∧
      ‖S * (((1 - I_p) * (1 - P)).map Complex.ofReal) * S⁻¹‖ < 1 := by
  obtain ⟨S, hS_unit, hS_le⟩ := Matrix.exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum
    (((1 - I_p) * (1 - P)).map Complex.ofReal) hr0 hspec (ε := (1 - r) / 2) (by linarith)
  rw [show r + (1 - r) / 2 = (r + 1) / 2 by ring] at hS_le
  exact ⟨S, hS_unit, hS_le, hS_le.trans_lt (by linarith)⟩
end L2NormSufficient

/-- **Converse convergence criterion excluding eigenvalue `1` from `ε * Q`**: if `P * P = P`,
`M ^ k → M_inf`, and `1` is not an eigenvalue of `((1 - I_p) * (1 - P)).map Complex.ofReal`, then
`spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1`. -/
theorem spectralRadius_lt_one_of_tendsto_iterOp {P I_p M_inf : Matrix Et Et ℝ} (hP : P * P = P)
    (hlim : Tendsto (fun k : ℕ ↦ (1 - I_p * (1 - P)) ^ k) atTop (nhds M_inf))
    (hno1 : ∀ v : Et → ℂ, v ≠ 0 → (((1 - I_p) * (1 - P)).map Complex.ofReal) *ᵥ v ≠ v) :
    spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1 := by
  rw [Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv hTv
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  set Q : Matrix Et Et ℝ := 1 - P
  set ε : Matrix Et Et ℝ := 1 - I_p
  set T : Matrix Et Et ℝ := ε * Q
  set M : Matrix Et Et ℝ := 1 - I_p * Q
  set QC : Matrix Et Et ℂ := Q.map Complex.ofReal
  set TC : Matrix Et Et ℂ := T.map Complex.ofReal
  have hw_ne : QC *ᵥ v ≠ 0 := fun hw0 ↦
    hv ((smul_eq_zero.mp (show μ • v = 0 by
      rw [← hTv, show TC = ε.map Complex.ofReal * QC from map_mul_ofReal ε Q,
        ← Matrix.mulVec_mulVec, hw0, Matrix.mulVec_zero])).resolve_left hμ0)
  have hQM_eq : ∀ k : ℕ, Q * M ^ (k + 1) = Q * T ^ (k + 1) := fun k ↦ by
    rw [iterOp_pow_succ_eq_neumannTruncated hP I_p k, Matrix.mul_add, ← Matrix.mul_assoc,
      complement_mul_proj_eq_zero hP, Matrix.zero_mul, zero_add]
  have hQM_lim : Tendsto (fun k : ℕ ↦ (Q * M ^ (k + 1)).map Complex.ofReal *ᵥ v) atTop
      (nhds ((Q * M_inf).map Complex.ofReal *ᵥ v)) :=
    (((continuous_mulVec_const v).comp (continuous_map_ofReal.comp
      (continuous_mul_left_matrix Q))).tendsto M_inf).comp ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  have hQT_eval : ∀ k : ℕ, (Q * T ^ (k + 1)).map Complex.ofReal *ᵥ v = μ ^ (k + 1) • (QC *ᵥ v) :=
    fun k ↦ by
      have hpow_v : TC ^ (k + 1) *ᵥ v = μ ^ (k + 1) • v := by
        induction k + 1 with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hTv, smul_smul,
            pow_succ', mul_comm]
      rw [map_mul_ofReal, map_pow_ofReal, ← Matrix.mulVec_mulVec, hpow_v, Matrix.mulVec_smul]
  simp_rw [hQM_eq, hQT_eval] at hQM_lim
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  let c : ℂ := ((Q * M_inf).map Complex.ofReal *ᵥ v) i₀ * ((QC *ᵥ v) i₀)⁻¹
  have hcoord : Tendsto (fun k : ℕ ↦ μ ^ (k + 1) * (QC *ᵥ v) i₀) atTop
      (nhds (((Q * M_inf).map Complex.ofReal *ᵥ v) i₀)) := by
    simpa [Function.comp_def, Pi.smul_apply, smul_eq_mul] using
      ((continuous_apply i₀).tendsto _).comp hQM_lim
  have hpow_succ : Tendsto (fun k : ℕ ↦ μ ^ (k + 1)) atTop (nhds c) := by
    simpa [c, mul_assoc, mul_inv_cancel₀ hi₀] using hcoord.mul_const ((QC *ᵥ v) i₀)⁻¹
  have hpow_μ : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (nhds c) :=
    (tendsto_add_atTop_iff_nat 1).mp hpow_succ
  have hcm : c * μ = c := by
    have h1 := hpow_μ.mul_const μ; simp_rw [← pow_succ] at h1
    exact tendsto_nhds_unique h1 hpow_succ
  by_cases hc : c = 0
  · rw [hc] at hpow_μ; exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow_μ
  · have hμ1 : μ = 1 := mul_left_cancel₀ hc (hcm.trans (mul_one c).symm)
    exact False.elim (hno1 v hv (by simpa [hμ1] using hTv))

/-- **Exact convergence equivalence excluding eigenvalue `1` from `ε * Q`**: if `P * P = P` and
`1` is not an eigenvalue of `((1 - I_p) * (1 - P)).map Complex.ofReal`, then the powers
`(1 - I_p * (1 - P)) ^ k` converge if and only if
`spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1`. -/
theorem exists_tendsto_iterOp_iff_spectralRadius_lt_one {P I_p : Matrix Et Et ℝ} (hP : P * P = P)
    (hno1 : ∀ v : Et → ℂ, v ≠ 0 → (((1 - I_p) * (1 - P)).map Complex.ofReal) *ᵥ v ≠ v) :
    (∃ M_inf : Matrix Et Et ℝ,
        Tendsto (fun k : ℕ ↦ (1 - I_p * (1 - P)) ^ k) atTop (nhds M_inf)) ↔
      spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) < 1 :=
  ⟨fun ⟨_, hlim⟩ ↦ spectralRadius_lt_one_of_tendsto_iterOp hP hlim hno1,
    fun hrho ↦ ⟨_, (tendsto_iterOp_of_spectralRadius_lt_one hP hrho).2.2.2⟩⟩

/-- **End-to-end ghosted-edge convergence and compressible eigenvalue bound**: when
`D * (G * I_NNt) * S * D = D` and `spectralRadius ℂ (((1 - A * B) * Q_Et).map Complex.ofReal) <
1`, the operator `M = 1 - (A * B) * Q_Et` satisfies `M ^ k → P_Et * (1 - (1 - A * B) * Q_Et)⁻¹`
and every compressible eigenvalue `μ ≠ 1` of `(nodalProjection (B * G * I_NNt) S (D * A))_ℂ`
satisfies `‖μ‖ < 1`. -/
theorem ghostEdge_convergence_and_compressible_eigenvalues {V N Nt : Type*} [Fintype V]
    [Fintype N] [Fintype Nt] [DecidableEq V] {A : Matrix Et V ℝ} {B : Matrix V Et ℝ}
    {G : Matrix Et Nt ℝ} {I_NNt : Matrix Nt N ℝ} {S : Matrix N N ℝ} {D : Matrix N Et ℝ}
    (hDGSD : D * (G * I_NNt) * S * D = D)
    (hrho : spectralRadius ℂ
      (((1 - A * B) * ghostEdgeComplement G I_NNt S D).map Complex.ofReal) < 1) :
    let P_Et : Matrix Et Et ℝ := ghostEdgeProjection G I_NNt S D
    let Q_Et : Matrix Et Et ℝ := ghostEdgeComplement G I_NNt S D
    let P_N : Matrix V V ℝ := nodalProjection (B * G * I_NNt) S (D * A)
    let M : Matrix Et Et ℝ := 1 - (A * B) * Q_Et
    Tendsto (fun k : ℕ ↦ M ^ k) atTop (nhds (P_Et * (1 - (1 - A * B) * Q_Et)⁻¹)) ∧
      ∀ (X : V → ℂ) (μ : ℂ), (P_N.map Complex.ofReal) *ᵥ X = μ • X →
        ((D * A).map Complex.ofReal) *ᵥ X ≠ 0 → μ ≠ 1 → ‖μ‖ < 1 := by
  dsimp only
  have hP := ghostEdgeProjection_mul_self hDGSD
  have hQ_eq := ghostEdgeComplement_eq_one_sub G I_NNt S D
  rw [hQ_eq] at hrho ⊢
  refine ⟨(tendsto_iterOp_of_spectralRadius_lt_one hP hrho).2.2.2, fun X μ hPX hcomp hμ ↦ ?_⟩
  obtain ⟨hY_ne, hMY⟩ := eigenvalue_transfer_complex hPX hcomp
  rw [hQ_eq] at hMY
  exact eigenvalue_norm_lt_one_of_spectralRadius_lt_one hP hrho hMY hY_ne hμ
end IterOpConvergence

section StabilitySharpnessCounterexample

/-- **Sharpness counterexample to the literal equivalence**: on `Et = Fin 2` with
`P = diagonal ![1, 0]` and `I_p = diagonal ![1, 0]`, `P` is a nontrivial projection (`P * P = P`,
`P ≠ 0`, `P ≠ 1`), `M = 1 - I_p * (1 - P) = 1` converges (`M ^ k → 1`), yet
`spectralRadius ℂ (((1 - I_p) * (1 - P)).map Complex.ofReal) = 1` (not `< 1`). -/
theorem exists_iterOp_tendsto_with_spectralRadius_one_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let I_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1 - P
    let ε : Matrix (Fin 2) (Fin 2) ℝ := 1 - I_p
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - I_p * Q
    P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ M = 1 ∧
      Tendsto (fun k : ℕ ↦ M ^ k) atTop (nhds 1) ∧
      spectralRadius ℂ ((ε * Q).map Complex.ofReal) = 1 ∧
      ¬ spectralRadius ℂ ((ε * Q).map Complex.ofReal) < 1 := by
  dsimp only
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let I_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1 - P
  let ε : Matrix (Fin 2) (Fin 2) ℝ := 1 - I_p
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - I_p * Q
  have hP_idem : P * P = P := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; simp [P] at h00
  have hP_ne1 : P ≠ 1 := fun h1 ↦ by have h11 := congr_fun (congr_fun h1 1) 1; simp [P] at h11
  have hQ_eq : Q = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, P]
  have hIpQ_eq : I_p * Q = 0 := by
    rw [hQ_eq, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hM_eq : M = 1 := by simp [M, hIpQ_eq]
  have hlim : Tendsto (fun k : ℕ ↦ M ^ k) atTop (nhds 1) := by
    simp_rw [hM_eq, one_pow]; exact tendsto_const_nhds
  have hεQ_eq : (ε * Q).map Complex.ofReal = Matrix.diagonal ![(0 : ℂ), 1] := by
    have hε_eq : ε = Matrix.diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ε, I_p]
    have hmul : ε * Q = Matrix.diagonal ![0, 1] := by
      rw [hε_eq, hQ_eq, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmul]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hrho_eq : spectralRadius ℂ ((ε * Q).map Complex.ofReal) = 1 := by
    rw [hεQ_eq]; set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
    refine le_antisymm ?_ ?_
    · rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
      obtain ⟨v, hv, hDv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have h0 := congr_fun hDv 0; have h1 := congr_fun hDv 1
      simp only [D, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, one_mul, Pi.smul_apply, smul_eq_mul] at h0 h1
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])
        simp [(mul_eq_zero.mp h0.symm).resolve_right hv0]
      · simp [mul_right_cancel₀ hv1 (h1.symm.trans (one_mul (v 1)).symm)]
    · have hv_ne : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 1
      have hDv : D *ᵥ ![(0 : ℂ), 1] = (1 : ℂ) • ![(0 : ℂ), 1] := by
        ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal]
      rw [spectralRadius_eq_of_unital]
      simpa using le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ D) ↦ (‖k‖₊ : ℝ≥0∞)) (1 : ℂ)
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![(0 : ℂ), 1], hv_ne, hDv⟩)
  exact ⟨hP_idem, hP_ne0, hP_ne1, hM_eq, hlim, hrho_eq, by rw [hrho_eq]; exact lt_irrefl 1⟩
end StabilitySharpnessCounterexample

end Papers.arxiv_2306_09957
