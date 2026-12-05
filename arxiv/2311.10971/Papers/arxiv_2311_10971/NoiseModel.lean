module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Tetrationally Compact
   Entanglement Purification", arXiv:2311.10971, https://arxiv.org/abs/2311.10971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Tactic

/-!
# Digitized Pauli Noise Model, Bell Basis, Pauli Twirling, and Decay

Formalization of Section 2.1 ("Noise Model", `main.tex:159-196`) of Craig Gidney,
*Tetrationally Compact Entanglement Purification* (`arXiv:2311.10971`).

## Main definitions

* `Papers.arxiv_2311_10971.Pauli`: the four single-qubit Pauli labels `I`, `X`, `Y`, `Z` and
  their `2 × 2` matrices (`pauliMatrix`), built on `Cslib.Quantum.pauliX` and
  `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2311_10971.bellState`: the orthonormal Bell basis `B_I, B_X, B_Y, B_Z`, built on
  `Cslib.Quantum.bell`.
* `Papers.arxiv_2311_10971.OddsVec`: four-component nonnegative odds vector `[w, x, y, z]` with
  strictly positive total weight `w + x + y + z > 0`.
* `Papers.arxiv_2311_10971.errModelDensityMatrix`: the Bell-diagonal density matrix of
  Equation (1) (`main.tex:174`).
* `Papers.arxiv_2311_10971.pauliTwirl`: the bilateral Pauli twirl
  `ρ ↦ (1/4) ∑_P (P ⊗ P) ρ (P ⊗ P)ᴴ` (`main.tex:180-183`).
* `Papers.arxiv_2311_10971.DecaysViaLOCC`, `Papers.arxiv_2311_10971.DecaysViaPauli`,
  `Papers.arxiv_2311_10971.OddsComponentLE`, `Papers.arxiv_2311_10971.OddsRatioLE`: artificial
  noise decay relations and the componentwise sufficient condition of Equation (2)
  (`main.tex:185-195`).

## Main results

* `isDensityMatrix_errModelDensityMatrix`: Equation (1) defines a valid density matrix.
* `pauliTwirl_eq_errModelDensityMatrix`: bilateral Pauli twirling turns any 2-qubit density matrix
  into an `errModelDensityMatrix` while preserving its Bell fidelity.
* `oddsComponentLE_implies_decaysViaLOCC`: Equation (2) holds via an explicit LOCC mixture with
  separable Bell-edge states whenever the target has infidelity `≤ 1/2`.
* `exists_oddsComponentLE_not_decaysViaLOCC` and `exists_oddsComponentLE_not_decaysViaPauli`:
  sharpness counterexamples showing Equation (2) fails without target infidelity `≤ 1/2` (for LOCC
  artificial noise) and fails at low infidelity if restricted to Pauli-channel noise.
-/

public section

namespace Papers.arxiv_2311_10971

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder BigOperators

/-! ### Pauli matrices and Bell basis -/

/-- The four single-qubit Pauli operators `I`, `X`, `Y`, `Z`. -/
inductive Pauli : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- Explicit `Fintype` enumeration of the four Pauli labels `{I, X, Y, Z}`. -/
instance instFintypePauli : Fintype Pauli where
  elems := {.I, .X, .Y, .Z}
  complete := fun p => by cases p <;> simp

/-- The single-qubit Pauli `Y` matrix `i X Z = [[0, -i], [i, 0]]`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (pauliX * pauliZ)

/-- Matrix representation of a Pauli label on `ℂ^Bool`, extending `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ`. -/
noncomputable def pauliMatrix : Pauli → Matrix Bool Bool ℂ
  | .I => 1
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

@[simp] theorem pauliMatrix_I : pauliMatrix .I = 1 := by rw [pauliMatrix]
@[simp] theorem pauliMatrix_X : pauliMatrix .X = pauliX := by rw [pauliMatrix]
@[simp] theorem pauliMatrix_Y : pauliMatrix .Y = pauliY := by rw [pauliMatrix]
@[simp] theorem pauliMatrix_Z : pauliMatrix .Z = pauliZ := by rw [pauliMatrix]

theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rw [pauliY, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliX_apply, pauliZ_apply]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliY_apply]

theorem pauliY_mem_unitaryGroup : pauliY ∈ unitaryGroup Bool ℂ :=
  Matrix.mem_unitaryGroup_iff.2
    (by rw [star_eq_conjTranspose, pauliY_isHermitian.eq, pauliY_mul_self])

/-- Every Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (P : Pauli) : (pauliMatrix P).IsHermitian := by
  cases P
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

/-- Every Pauli matrix squares to the identity. -/
theorem pauliMatrix_mul_self (P : Pauli) : pauliMatrix P * pauliMatrix P = 1 := by
  cases P
  · exact Matrix.mul_one 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Every Pauli matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup (P : Pauli) : pauliMatrix P ∈ unitaryGroup Bool ℂ := by
  cases P
  · exact (unitaryGroup Bool ℂ).one_mem
  · exact pauliX_mem_unitaryGroup
  · exact pauliY_mem_unitaryGroup
  · exact pauliZ_mem_unitaryGroup

/-- Commutative product on Pauli labels modulo global phase. -/
@[expose] def pauliMul : Pauli → Pauli → Pauli
  | .I, Q => Q
  | P, .I => P
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

@[simp] theorem pauliMul_I_left (P : Pauli) : pauliMul .I P = P := by cases P <;> rfl
@[simp] theorem pauliMul_I_right (P : Pauli) : pauliMul P .I = P := by cases P <;> rfl
@[simp] theorem pauliMul_self (P : Pauli) : pauliMul P P = .I := by cases P <;> rfl
@[simp] theorem pauliMul_X_Y : pauliMul .X .Y = .Z := rfl
@[simp] theorem pauliMul_Y_X : pauliMul .Y .X = .Z := rfl
@[simp] theorem pauliMul_X_Z : pauliMul .X .Z = .Y := rfl
@[simp] theorem pauliMul_Z_X : pauliMul .Z .X = .Y := rfl
@[simp] theorem pauliMul_Y_Z : pauliMul .Y .Z = .X := rfl
@[simp] theorem pauliMul_Z_Y : pauliMul .Z .Y = .X := rfl

/-- Boolean indicator for whether two single-qubit Pauli operators anticommute. -/
@[expose] def pauliAnticomm (P Q : Pauli) : Bool :=
  P != .I && Q != .I && P != Q

/-- Single-qubit Pauli commutation relation `P Q = ± Q P`. -/
theorem pauliMatrix_comm_law (P Q : Pauli) :
    pauliMatrix P * pauliMatrix Q =
      (if pauliAnticomm P Q then (-1 : ℂ) else 1) • (pauliMatrix Q * pauliMatrix P) := by
  ext b c
  cases P <;> cases Q <;> cases b <;> cases c <;>
    simp [pauliMatrix, pauliAnticomm, Matrix.mul_apply,
      pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Normalized Bell basis states `|B_I⟩ = (|00⟩ + |11⟩)/√2`, `|B_X⟩ = (|01⟩ + |10⟩)/√2`,
`|B_Y⟩ = (|01⟩ - |10⟩)/√2`, `|B_Z⟩ = (|00⟩ - |11⟩)/√2`, built directly on `Cslib.Quantum.bell`. -/
noncomputable def bellState : Pauli → EuclideanSpace ℂ (Bool × Bool)
  | .I => bell
  | .X => WithLp.toLp 2 (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX) *ᵥ bell.ofLp)
  | .Y => WithLp.toLp 2 (((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * pauliZ)) *ᵥ bell.ofLp)
  | .Z => WithLp.toLp 2 (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) *ᵥ bell.ofLp)

/-- Explicit amplitudes of each Bell basis state in the computational basis. -/
theorem bellState_apply (P : Pauli) (b c : Bool) :
    (bellState P).ofLp (b, c) =
      let invS : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      match P with
      | .I => if b = c then invS else 0
      | .X => if b = !c then invS else 0
      | .Y => if b = !c then (if b then -invS else invS) else 0
      | .Z => if b = c then (if b then -invS else invS) else 0 := by
  cases P
  · simpa [bellState] using bell_apply b c
  · change (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX) *ᵥ bell.ofLp) (b, c) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    cases b <;> cases c <;> simp [bell_apply, pauliX_apply]
  · change (((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX * pauliZ)) *ᵥ bell.ofLp) (b, c) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    cases b <;> cases c <;> simp [bell_apply, Matrix.mul_apply, pauliX_apply, pauliZ_apply]
  · change (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) *ᵥ bell.ofLp) (b, c) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    cases b <;> cases c <;> simp [bell_apply, pauliZ_apply]

private theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt_two_pow_four : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = (4 : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = (((Real.sqrt 2 : ℂ)⁻¹) ^ 2) ^ 2 := by ring
  rw [h, inv_sqrt_two_sq]
  norm_num

/-- The four Bell basis states are orthonormal. -/
theorem inner_bellState (P Q : Pauli) :
    inner ℂ (bellState P) (bellState Q) = if P = Q then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Pi.star_apply]
  cases P <;> cases Q <;>
    simp [bellState_apply, Complex.conj_ofReal] <;>
    linear_combination 2 * inv_sqrt_two_sq

/-- Every Bell basis state is a unit vector. -/
theorem norm_bellState (P : Pauli) : ‖bellState P‖ = 1 := by
  have h := inner_bellState P P
  simp only [ite_true, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖bellState P‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg (bellState P)]

private theorem bell_pureState_overlap (Q P R : Pauli) :
    star (bellState Q).ofLp ⬝ᵥ (pureState (bellState P) *ᵥ (bellState R).ofLp) =
      if Q = P ∧ P = R then 1 else 0 := by
  have hmv : pureState (bellState P) *ᵥ (bellState R).ofLp =
      (inner ℂ (bellState P) (bellState R)) • (bellState P).ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmv, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_bellState Q P, inner_bellState P R]
  split_ifs <;> simp_all

/-- Each Bell pure state equals `(I ⊗ P) |B_I⟩⟨B_I| (I ⊗ P)ᴴ` (the global phase `i` on `Y`
cancels in the density matrix). -/
theorem pureState_bellState_eq_conj (P : Pauli) :
    pureState (bellState P) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P) * pureState bell *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P)ᴴ := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [pureState_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply]
  cases P <;> cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [pauliMatrix, bellState_apply, bell_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Complex.conj_ofReal] <;>
    ring_nf <;>
    simp [Complex.I_sq]

/-- Completeness of the Bell basis: `∑_P |B_P⟩⟨B_P| = 1`. -/
theorem sum_pureState_bellState :
    ∑ P : Pauli, pureState (bellState P) = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  rw [Matrix.sum_apply]
  have hsum :
      (∑ P : Pauli, pureState (bellState P) (b, c) (b', c')) =
        pureState (bellState .I) (b, c) (b', c') + pureState (bellState .X) (b, c) (b', c') +
        pureState (bellState .Y) (b, c) (b', c') + pureState (bellState .Z) (b, c) (b', c') := by
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = _
    simp [add_assoc]
  rw [hsum]
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [pureState_apply, bellState_apply, Complex.conj_ofReal] <;>
    linear_combination 2 * inv_sqrt_two_sq

/-- Eigenvalue sign of `P ⊗ P` acting on `|B_Q⟩`: `+1` on `B_I` for `I, X, Z`, `-1` on `B_I` for
`Y` (matching Figure 1, `main.tex:215`, and Figure 2, `main.tex:317-320`). -/
@[expose] def bellStabilizerSign (P Q : Pauli) : ℝ :=
  match P, Q with
  | .I, _ => 1
  | .X, .I | .X, .X => 1
  | .X, .Y | .X, .Z => -1
  | .Z, .I | .Z, .Z => 1
  | .Z, .X | .Z, .Y => -1
  | .Y, .X | .Y, .Z => 1
  | .Y, .I | .Y, .Y => -1

/-- Bilateral Pauli action on the Bell basis: `(P ⊗ P) |B_Q⟩ = ± |B_Q⟩`. -/
theorem pauli_kron_pauli_mulVec_bellState (P Q : Pauli) :
    (pauliMatrix P ⊗ₖ pauliMatrix P) *ᵥ (bellState Q).ofLp =
      (bellStabilizerSign P Q : ℂ) • (bellState Q).ofLp := by
  ext ⟨b, c⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  cases P <;> cases Q <;> cases b <;> cases c <;>
    simp [pauliMatrix, bellState_apply, bellStabilizerSign,
      pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Conjugating a Bell pure state by `I ⊗ P` permutes the Bell basis via `pauliMul`. -/
theorem one_kron_pauli_conj_pureState_bellState (P Q : Pauli) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P) * pureState (bellState Q) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P)ᴴ =
      pureState (bellState (pauliMul P Q)) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, pureState_apply]
  cases P <;> cases Q <;> cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [pauliMatrix, pauliMul, bellState_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Complex.conj_ofReal] <;>
    ring_nf <;>
    simp [Complex.I_sq]

/-! ### Odds vectors and `ErrModelDensityMatrix` (Equation 1) -/

/-- Four-dimensional nonnegative odds vector `[w, x, y, z]` describing a noisy EPR pair with
strictly positive total weight `w + x + y + z > 0` (`main.tex:165-175`). -/
@[ext]
structure OddsVec where
  /-- Odds of no Pauli error (`I`). -/
  w : ℝ
  /-- Odds of a bit-flip error (`X`). -/
  x : ℝ
  /-- Odds of a combined bit-phase error (`Y`). -/
  y : ℝ
  /-- Odds of a phase-flip error (`Z`). -/
  z : ℝ
  /-- Nonnegativity of `w`. -/
  w_nonneg : 0 ≤ w
  /-- Nonnegativity of `x`. -/
  x_nonneg : 0 ≤ x
  /-- Nonnegativity of `y`. -/
  y_nonneg : 0 ≤ y
  /-- Nonnegativity of `z`. -/
  z_nonneg : 0 ≤ z
  /-- Total weight is strictly positive so normalization is well-defined. -/
  total_pos : 0 < w + x + y + z

namespace OddsVec

/-- Total unnormalized weight `w + x + y + z`. -/
def total (u : OddsVec) : ℝ := u.w + u.x + u.y + u.z

theorem total_eq (u : OddsVec) : u.total = u.w + u.x + u.y + u.z := by rw [total]

theorem total_pos' (u : OddsVec) : 0 < u.total := u.total_pos

theorem total_ne_zero (u : OddsVec) : u.total ≠ 0 := ne_of_gt u.total_pos

/-- Coordinate of an odds vector indexed by a Pauli label. -/
@[expose] def coord (u : OddsVec) : Pauli → ℝ
  | .I => u.w
  | .X => u.x
  | .Y => u.y
  | .Z => u.z

@[simp] theorem coord_I (u : OddsVec) : u.coord .I = u.w := rfl
@[simp] theorem coord_X (u : OddsVec) : u.coord .X = u.x := rfl
@[simp] theorem coord_Y (u : OddsVec) : u.coord .Y = u.y := rfl
@[simp] theorem coord_Z (u : OddsVec) : u.coord .Z = u.z := rfl

theorem coord_nonneg (u : OddsVec) (P : Pauli) : 0 ≤ u.coord P := by
  cases P
  · exact u.w_nonneg
  · exact u.x_nonneg
  · exact u.y_nonneg
  · exact u.z_nonneg

theorem sum_coord (u : OddsVec) : ∑ P : Pauli, u.coord P = u.total := by
  change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), u.coord P = u.w + u.x + u.y + u.z
  simp [coord, add_assoc]

/-- Normalized probability of each Pauli error `P`. -/
noncomputable def prob (u : OddsVec) (P : Pauli) : ℝ := u.coord P / u.total

theorem prob_eq (u : OddsVec) (P : Pauli) : u.prob P = u.coord P / u.total := by rw [prob]

theorem prob_nonneg (u : OddsVec) (P : Pauli) : 0 ≤ u.prob P :=
  div_nonneg (u.coord_nonneg P) (le_of_lt u.total_pos')

theorem sum_prob (u : OddsVec) : ∑ P : Pauli, u.prob P = 1 := by
  simp only [prob, ← sum_div, sum_coord]
  exact div_self u.total_ne_zero

theorem prob_le_one (u : OddsVec) (P : Pauli) : u.prob P ≤ 1 := by
  have hle : u.coord P ≤ u.total := by
    rw [← sum_coord]
    exact Finset.single_le_sum (fun Q _ => u.coord_nonneg Q) (Finset.mem_univ P)
  exact (div_le_one u.total_pos').2 hle

/-- Fidelity `w / (w + x + y + z)` with the ideal EPR state `|B_I⟩`. -/
noncomputable def fidelity (u : OddsVec) : ℝ := u.w / u.total

theorem fidelity_eq (u : OddsVec) : u.fidelity = u.w / u.total := by rw [fidelity]

/-- Infidelity `(x + y + z) / (w + x + y + z)` relative to `|B_I⟩`. -/
noncomputable def infidelity (u : OddsVec) : ℝ := (u.x + u.y + u.z) / u.total

theorem infidelity_eq (u : OddsVec) : u.infidelity = (u.x + u.y + u.z) / u.total := by
  rw [infidelity]

theorem fidelity_add_infidelity (u : OddsVec) : u.fidelity + u.infidelity = 1 := by
  rw [fidelity, infidelity, ← add_div]
  have h : u.w + (u.x + u.y + u.z) = u.total := by rw [total]; ring
  rw [h, div_self u.total_ne_zero]

theorem infidelity_eq_one_sub_fidelity (u : OddsVec) : u.infidelity = 1 - u.fidelity := by
  linarith [u.fidelity_add_infidelity]

theorem fidelity_nonneg (u : OddsVec) : 0 ≤ u.fidelity := u.prob_nonneg .I

theorem fidelity_le_one (u : OddsVec) : u.fidelity ≤ 1 := u.prob_le_one .I

theorem infidelity_nonneg (u : OddsVec) : 0 ≤ u.infidelity :=
  div_nonneg (by linarith [u.x_nonneg, u.y_nonneg, u.z_nonneg]) (le_of_lt u.total_pos')

theorem infidelity_le_one (u : OddsVec) : u.infidelity ≤ 1 := by
  linarith [u.fidelity_nonneg, u.fidelity_add_infidelity]

theorem infidelity_le_half_iff (u : OddsVec) :
    u.infidelity ≤ 1 / 2 ↔ u.x + u.y + u.z ≤ u.w := by
  rw [infidelity, div_le_div_iff₀ u.total_pos' (by norm_num : (0 : ℝ) < 2), total]
  constructor <;> intro h <;> linarith

theorem infidelity_lt_half_iff (u : OddsVec) :
    u.infidelity < 1 / 2 ↔ u.x + u.y + u.z < u.w := by
  rw [infidelity, div_lt_div_iff₀ u.total_pos' (by norm_num : (0 : ℝ) < 2), total]
  constructor <;> intro h <;> linarith

theorem w_pos_of_infidelity_lt_half {u : OddsVec} (h : u.infidelity < 1 / 2) : 0 < u.w := by
  have h1 := (infidelity_lt_half_iff u).1 h
  linarith [u.x_nonneg, u.y_nonneg, u.z_nonneg]

/-- Positive scaling of an odds vector by `c > 0`. -/
def scale (c : ℝ) (hc : 0 < c) (u : OddsVec) : OddsVec where
  w := c * u.w
  x := c * u.x
  y := c * u.y
  z := c * u.z
  w_nonneg := mul_nonneg (le_of_lt hc) u.w_nonneg
  x_nonneg := mul_nonneg (le_of_lt hc) u.x_nonneg
  y_nonneg := mul_nonneg (le_of_lt hc) u.y_nonneg
  z_nonneg := mul_nonneg (le_of_lt hc) u.z_nonneg
  total_pos := by
    have h : c * u.w + c * u.x + c * u.y + c * u.z = c * u.total := by rw [total]; ring
    rw [h]
    exact mul_pos hc u.total_pos'

theorem prob_scale (c : ℝ) (hc : 0 < c) (u : OddsVec) (P : Pauli) :
    (u.scale c hc).prob P = u.prob P := by
  have htot : (u.scale c hc).total = c * u.total := by simp [total, scale]; ring
  have hcoord : (u.scale c hc).coord P = c * u.coord P := by cases P <;> rfl
  rw [prob, prob, htot, hcoord, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- Construct an odds vector `[1, x, y, z]` normalized with `w = 1`. -/
def mkNorm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : OddsVec where
  w := 1
  x := x
  y := y
  z := z
  w_nonneg := zero_le_one
  x_nonneg := hx
  y_nonneg := hy
  z_nonneg := hz
  total_pos := by linarith

@[simp] theorem mkNorm_w (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).w = 1 := by rw [mkNorm]

@[simp] theorem mkNorm_x (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).x = x := by rw [mkNorm]

@[simp] theorem mkNorm_y (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).y = y := by rw [mkNorm]

@[simp] theorem mkNorm_z (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).z = z := by rw [mkNorm]

/-- Depolarizing odds vector `[1, a, a, a]` with equal `X`, `Y`, `Z` error odds `a`. -/
def depolarizing (a : ℝ) (ha : 0 ≤ a) : OddsVec :=
  mkNorm a a a ha ha ha

@[simp] theorem depolarizing_w (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).w = 1 := by
  rw [depolarizing, mkNorm_w]

@[simp] theorem depolarizing_x (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).x = a := by
  rw [depolarizing, mkNorm_x]

@[simp] theorem depolarizing_y (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).y = a := by
  rw [depolarizing, mkNorm_y]

@[simp] theorem depolarizing_z (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).z = a := by
  rw [depolarizing, mkNorm_z]

/-- The ideal noiseless EPR odds vector `[1, 0, 0, 0]`. -/
def ideal : OddsVec := depolarizing 0 le_rfl

/-- Canonical `Inhabited` instance via the ideal noiseless EPR pair `[1, 0, 0, 0]`. -/
instance instInhabited : Inhabited OddsVec := ⟨ideal⟩

/-- `X`-error to identity odds ratio `x / w`. -/
noncomputable def xRatio (u : OddsVec) : ℝ := u.x / u.w

/-- `Y`-error to identity odds ratio `y / w`. -/
noncomputable def yRatio (u : OddsVec) : ℝ := u.y / u.w

/-- `Z`-error to identity odds ratio `z / w`. -/
noncomputable def zRatio (u : OddsVec) : ℝ := u.z / u.w

theorem xRatio_eq (u : OddsVec) : u.xRatio = u.x / u.w := by rw [xRatio]
theorem yRatio_eq (u : OddsVec) : u.yRatio = u.y / u.w := by rw [yRatio]
theorem zRatio_eq (u : OddsVec) : u.zRatio = u.z / u.w := by rw [zRatio]

theorem xRatio_nonneg (u : OddsVec) : 0 ≤ u.xRatio := div_nonneg u.x_nonneg u.w_nonneg
theorem yRatio_nonneg (u : OddsVec) : 0 ≤ u.yRatio := div_nonneg u.y_nonneg u.w_nonneg
theorem zRatio_nonneg (u : OddsVec) : 0 ≤ u.zRatio := div_nonneg u.z_nonneg u.w_nonneg

theorem infidelity_le_sum_ratios {u : OddsVec} (hw : 0 < u.w) :
    u.infidelity ≤ u.xRatio + u.yRatio + u.zRatio := by
  rw [infidelity, xRatio, yRatio, zRatio, ← add_div, ← add_div]
  have hle : u.w ≤ u.total := by
    rw [total]; linarith [u.x_nonneg, u.y_nonneg, u.z_nonneg]
  exact div_le_div_of_nonneg_left (by linarith [u.x_nonneg, u.y_nonneg, u.z_nonneg]) hw hle

end OddsVec

/-- Equation (1) (`main.tex:174`): the Bell-diagonal density matrix of an odds vector `u`,
`ErrModelDensityMatrix([w, x, y, z]) = (w |B_I⟩⟨B_I| + x |B_X⟩⟨B_X| + y |B_Y⟩⟨B_Y| + z |B_Z⟩⟨B_Z|)
/ (w + x + y + z)`. -/
noncomputable def errModelDensityMatrix (u : OddsVec) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ∑ P : Pauli, (u.prob P : ℂ) • pureState (bellState P)

/-- Bell-basis spectral expansion of `errModelDensityMatrix`. -/
theorem errModelDensityMatrix_eq_sum (u : OddsVec) :
    errModelDensityMatrix u = ∑ P : Pauli, (u.prob P : ℂ) • pureState (bellState P) := by
  rw [errModelDensityMatrix]

/-- Explicit unnormalized-sum form of Equation (1). -/
theorem errModelDensityMatrix_eq_div (u : OddsVec) :
    errModelDensityMatrix u =
      ((u.total : ℂ)⁻¹) • ∑ P : Pauli, (u.coord P : ℂ) • pureState (bellState P) := by
  rw [errModelDensityMatrix, Finset.smul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [smul_smul, OddsVec.prob]
  push_cast
  rw [div_eq_inv_mul]

/-- Positive scaling of an odds vector leaves `errModelDensityMatrix` invariant (`main.tex:170`). -/
theorem errModelDensityMatrix_scale (c : ℝ) (hc : 0 < c) (u : OddsVec) :
    errModelDensityMatrix (u.scale c hc) = errModelDensityMatrix u := by
  simp only [errModelDensityMatrix, OddsVec.prob_scale]

/-- `errModelDensityMatrix u` is a valid density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_errModelDensityMatrix (u : OddsVec) :
    IsDensityMatrix (errModelDensityMatrix u) := by
  constructor
  · rw [errModelDensityMatrix]
    refine Matrix.posSemidef_sum Finset.univ fun P _ => ?_
    have hnn : (0 : ℂ) ≤ (u.prob P : ℂ) := by
      exact_mod_cast u.prob_nonneg P
    exact (posSemidef_pureState (bellState P)).smul hnn
  · rw [errModelDensityMatrix, Matrix.trace_sum]
    have hterm : ∀ P : Pauli,
        ((u.prob P : ℂ) • pureState (bellState P)).trace = (u.prob P : ℂ) := fun P => by
      rw [Matrix.trace_smul, trace_pureState, norm_bellState]
      simp
    simp_rw [hterm]
    exact_mod_cast u.sum_prob

/-- Expectation value `⟨B_P | ρ(u) | B_P⟩` equals the normalized Pauli error probability
`u.prob P`. -/
theorem bellOverlap_errModelDensityMatrix (u : OddsVec) (P : Pauli) :
    star (bellState P).ofLp ⬝ᵥ (errModelDensityMatrix u *ᵥ (bellState P).ofLp) =
      (u.prob P : ℂ) := by
  rw [errModelDensityMatrix, Matrix.sum_mulVec, dotProduct_sum]
  have hterm (Q : Pauli) :
      star (bellState P).ofLp ⬝ᵥ (((u.prob Q : ℂ) • pureState (bellState Q)) *ᵥ
        (bellState P).ofLp) = if P = Q then (u.prob Q : ℂ) else 0 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, bell_pureState_overlap P Q P]
    by_cases h : P = Q
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  simp

/-- Fidelity `⟨B_I | ρ(u) | B_I⟩` of `errModelDensityMatrix u` equals `u.fidelity`. -/
theorem fidelity_eq_bellOverlap (u : OddsVec) :
    star bell.ofLp ⬝ᵥ (errModelDensityMatrix u *ᵥ bell.ofLp) = (u.fidelity : ℂ) := by
  simpa [bellState, OddsVec.fidelity, OddsVec.prob] using bellOverlap_errModelDensityMatrix u .I

/-- Two odds vectors have the same density matrix iff their normalized probabilities agree. -/
theorem errModelDensityMatrix_eq_iff (u v : OddsVec) :
    errModelDensityMatrix u = errModelDensityMatrix v ↔ ∀ P : Pauli, u.prob P = v.prob P := by
  constructor
  · intro h P
    have hov := congrArg (fun M => star (bellState P).ofLp ⬝ᵥ (M *ᵥ (bellState P).ofLp)) h
    rw [bellOverlap_errModelDensityMatrix, bellOverlap_errModelDensityMatrix] at hov
    exact Complex.ofReal_injective hov
  · intro h
    simp only [errModelDensityMatrix, h]

/-! ### Pauli Twirling (`main.tex:180-183`) -/

/-- Bilateral Pauli twirl `ρ ↦ (1/4) ∑_{P ∈ {I,X,Y,Z}} (P ⊗ P) ρ (P ⊗ P)ᴴ` (`main.tex:180-183`).
Alice and Bob sample `P` uniformly at random, apply `P` to both qubits, and forget `P`. -/
noncomputable def pauliTwirl (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ((4 : ℂ)⁻¹) • ∑ P : Pauli,
    (pauliMatrix P ⊗ₖ pauliMatrix P) * ρ * (pauliMatrix P ⊗ₖ pauliMatrix P)ᴴ

/-- Bell-basis diagonal expectation `⟨B_Q | ρ | B_Q⟩.re` of a density matrix `ρ`. -/
noncomputable def bellDiagProb (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ) (Q : Pauli) : ℝ :=
  (star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState Q).ofLp)).re

theorem bellDiagProb_nonneg {ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (Q : Pauli) : 0 ≤ bellDiagProb ρ Q := by
  have h0 : 0 ≤ star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState Q).ofLp) :=
    hρ.posSemidef.dotProduct_mulVec_nonneg (bellState Q).ofLp
  exact (Complex.le_def.mp h0).1

theorem bellDiagProb_im_eq_zero {ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (Q : Pauli) :
    (star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState Q).ofLp)).im = 0 := by
  have h0 : 0 ≤ star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState Q).ofLp) :=
    hρ.posSemidef.dotProduct_mulVec_nonneg (bellState Q).ofLp
  exact (Complex.le_def.mp h0).2.symm

theorem sum_bellDiagProb {ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : ∑ Q : Pauli, bellDiagProb ρ Q = 1 := by
  have htr : ∑ Q : Pauli, star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState Q).ofLp) = ρ.trace := by
    have hterm (Q : Pauli) :
        star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState Q).ofLp) =
          (ρ * pureState (bellState Q)).trace := by
      simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        pureState_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm]
    rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_pureState_bellState, Matrix.mul_one]
  have hre := congrArg Complex.re htr
  rw [Complex.re_sum, hρ.trace_eq_one, Complex.one_re] at hre
  exact hre

/-- Odds vector produced by Pauli-twirling an arbitrary 2-qubit density matrix `ρ`. -/
noncomputable def twirlOdds (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hρ : IsDensityMatrix ρ) : OddsVec where
  w := bellDiagProb ρ .I
  x := bellDiagProb ρ .X
  y := bellDiagProb ρ .Y
  z := bellDiagProb ρ .Z
  w_nonneg := bellDiagProb_nonneg hρ .I
  x_nonneg := bellDiagProb_nonneg hρ .X
  y_nonneg := bellDiagProb_nonneg hρ .Y
  z_nonneg := bellDiagProb_nonneg hρ .Z
  total_pos := by
    have hs := sum_bellDiagProb hρ
    change ∑ Q ∈ ({.I, .X, .Y, .Z} : Finset Pauli), bellDiagProb ρ Q = 1 at hs
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hs
    linarith

private theorem sum_bellStabilizerSign_mul (Q R : Pauli) :
    ∑ P : Pauli, (bellStabilizerSign P Q : ℂ) * (bellStabilizerSign P R : ℂ) =
      if Q = R then 4 else 0 := by
  have hsum :
      (∑ P : Pauli, (bellStabilizerSign P Q : ℂ) * (bellStabilizerSign P R : ℂ)) =
        (bellStabilizerSign .I Q : ℂ) * bellStabilizerSign .I R +
        (bellStabilizerSign .X Q : ℂ) * bellStabilizerSign .X R +
        (bellStabilizerSign .Y Q : ℂ) * bellStabilizerSign .Y R +
        (bellStabilizerSign .Z Q : ℂ) * bellStabilizerSign .Z R := by
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = _
    simp [add_assoc]
  rw [hsum]
  cases Q <;> cases R <;> norm_num [bellStabilizerSign]

private theorem matrix_eq_of_bell_entries {A B : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (h : ∀ Q R : Pauli,
      star (bellState Q).ofLp ⬝ᵥ (A *ᵥ (bellState R).ofLp) =
      star (bellState Q).ofLp ⬝ᵥ (B *ᵥ (bellState R).ofLp)) : A = B := by
  have h1 : A = (∑ Q : Pauli, pureState (bellState Q)) * A *
      (∑ R : Pauli, pureState (bellState R)) := by
    rw [sum_pureState_bellState, Matrix.one_mul, Matrix.mul_one]
  have h2 : B = (∑ Q : Pauli, pureState (bellState Q)) * B *
      (∑ R : Pauli, pureState (bellState R)) := by
    rw [sum_pureState_bellState, Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun Q _ => ?_
  ext i j
  have hcalc (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
      (pureState (bellState Q) * M * pureState (bellState R)) i j =
        (bellState Q).ofLp i *
          (star (bellState Q).ofLp ⬝ᵥ (M *ᵥ (bellState R).ofLp)) *
          star ((bellState R).ofLp j) := by
    simp only [Matrix.mul_apply, pureState_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hcalc A, hcalc B, h Q R]

/-- Bilateral Pauli twirling converts any 2-qubit density matrix (including coherent errors) into a
Bell-diagonal state in the digitized noise model (`main.tex:180-183`). -/
theorem pauliTwirl_eq_errModelDensityMatrix {ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    pauliTwirl ρ = errModelDensityMatrix (twirlOdds ρ hρ) := by
  refine matrix_eq_of_bell_entries fun Q R => ?_
  -- Step 1: Bell-basis matrix element of `pauliTwirl ρ`.
  have hterm (P : Pauli) :
      star (bellState Q).ofLp ⬝ᵥ
        (((pauliMatrix P ⊗ₖ pauliMatrix P) * ρ * (pauliMatrix P ⊗ₖ pauliMatrix P)ᴴ) *ᵥ
          (bellState R).ofLp) =
      (bellStabilizerSign P Q : ℂ) * (bellStabilizerSign P R : ℂ) *
        (star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState R).ofLp)) := by
    have hH : (pauliMatrix P ⊗ₖ pauliMatrix P)ᴴ = pauliMatrix P ⊗ₖ pauliMatrix P := by
      rw [conjTranspose_kronecker, (pauliMatrix_isHermitian P).eq]
    rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      pauli_kron_pauli_mulVec_bellState P R, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    have hleft :
        star (bellState Q).ofLp ⬝ᵥ
          ((pauliMatrix P ⊗ₖ pauliMatrix P) *ᵥ (ρ *ᵥ (bellState R).ofLp)) =
        star ((pauliMatrix P ⊗ₖ pauliMatrix P) *ᵥ (bellState Q).ofLp) ⬝ᵥ
          (ρ *ᵥ (bellState R).ofLp) := by
      rw [dotProduct_mulVec]
      have hvm : star (bellState Q).ofLp ᵥ* (pauliMatrix P ⊗ₖ pauliMatrix P) =
          star ((pauliMatrix P ⊗ₖ pauliMatrix P) *ᵥ (bellState Q).ofLp) := by
        ext k
        simp only [vecMul, mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun x _ => ?_
        have hent : star ((pauliMatrix P ⊗ₖ pauliMatrix P) k x) =
            (pauliMatrix P ⊗ₖ pauliMatrix P) x k := by
          rw [← Matrix.conjTranspose_apply, hH]
        rw [hent, mul_comm]
      rw [hvm]
    rw [hleft, pauli_kron_pauli_mulVec_bellState P Q, star_smul, Complex.star_def,
      Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
    ring
  have hlhs :
      star (bellState Q).ofLp ⬝ᵥ (pauliTwirl ρ *ᵥ (bellState R).ofLp) =
        if Q = R then (bellDiagProb ρ Q : ℂ) else 0 := by
    rw [pauliTwirl, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [hterm, ← Finset.sum_mul, sum_bellStabilizerSign_mul]
    split_ifs with hQR
    · subst hQR
      have hre : star (bellState Q).ofLp ⬝ᵥ (ρ *ᵥ (bellState Q).ofLp) = (bellDiagProb ρ Q : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using bellDiagProb_im_eq_zero hρ Q
      rw [hre]
      ring
    · simp
  -- Step 2: Bell-basis matrix element of `errModelDensityMatrix (twirlOdds ρ hρ)`.
  have hrhs :
      star (bellState Q).ofLp ⬝ᵥ
        (errModelDensityMatrix (twirlOdds ρ hρ) *ᵥ (bellState R).ofLp) =
        if Q = R then (bellDiagProb ρ Q : ℂ) else 0 := by
    have htot : (twirlOdds ρ hρ).total = 1 := by
      rw [← OddsVec.sum_coord]
      have hcoord : ∀ P : Pauli, (twirlOdds ρ hρ).coord P = bellDiagProb ρ P := fun P => by
        cases P <;> rfl
      simp_rw [hcoord]
      exact sum_bellDiagProb hρ
    rw [errModelDensityMatrix, Matrix.sum_mulVec, dotProduct_sum]
    have htermR (P : Pauli) :
        star (bellState Q).ofLp ⬝ᵥ
          ((((twirlOdds ρ hρ).prob P : ℂ) • pureState (bellState P)) *ᵥ (bellState R).ofLp) =
        if Q = P ∧ P = R then (bellDiagProb ρ P : ℂ) else 0 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, bell_pureState_overlap Q P R,
        OddsVec.prob, htot, div_one]
      have hc : (twirlOdds ρ hρ).coord P = bellDiagProb ρ P := by cases P <;> rfl
      rw [hc]
      split_ifs <;> simp
    simp_rw [htermR]
    by_cases hQR : Q = R
    · subst hQR
      have : (∑ P : Pauli, if Q = P ∧ P = Q then (bellDiagProb ρ P : ℂ) else 0) =
          (bellDiagProb ρ Q : ℂ) := by
        rw [Finset.sum_eq_single Q]
        · simp
        · intro P _ hPQ; simp [Ne.symm hPQ]
        · simp
      simpa using this
    · simp only [hQR, ite_false]
      refine Finset.sum_eq_zero fun P _ => ?_
      have : ¬(Q = P ∧ P = R) := fun ⟨h1, h2⟩ => hQR (h1.trans h2)
      simp [this]
  rw [hlhs, hrhs]

/-- Pauli twirling preserves the fidelity `⟨B_I | ρ | B_I⟩` with the ideal EPR pair. -/
theorem pauliTwirl_preserves_fidelity {ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (twirlOdds ρ hρ).fidelity = bellDiagProb ρ .I := by
  have htot : (twirlOdds ρ hρ).total = 1 := by
    rw [← OddsVec.sum_coord]
    have hc : ∀ P : Pauli, (twirlOdds ρ hρ).coord P = bellDiagProb ρ P := fun P => by
      cases P <;> rfl
    simp_rw [hc]
    exact sum_bellDiagProb hρ
  rw [OddsVec.fidelity, htot, div_one]
  rfl

/-! ### Artificial Noise Decay and Equation (2) (`main.tex:185-195`) -/

/-- A separable product pure state `|ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|` on two qubits. -/
noncomputable def prodPureState (ψ φ : EuclideanSpace ℂ Bool) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  pureState ψ ⊗ₖ pureState φ

/-- Single-qubit `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def plusKet : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Single-qubit `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def minusKet : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b => if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Single-qubit `|+i⟩ = (|0⟩ + i |1⟩) / √2`. -/
noncomputable def plusIKet : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Single-qubit `|-i⟩ = (|0⟩ - i |1⟩) / √2`. -/
noncomputable def minusIKet : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then -Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The separable Bell-edge mixture `σ_{I,Z} = (1/2)(|B_I⟩⟨B_I| + |B_Z⟩⟨B_Z|)
= (1/2)(|00⟩⟨00| + |11⟩⟨11|)`. -/
theorem bellEdge_IZ_separable :
    ((2 : ℂ)⁻¹) • (pureState (bellState .I) + pureState (bellState .Z)) =
      ((2 : ℂ)⁻¹) • (prodPureState (ket false) (ket false) +
        prodPureState (ket true) (ket true)) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [prodPureState, pureState_apply, bellState_apply, ket_apply, Complex.conj_ofReal] <;>
    linear_combination 2 * inv_sqrt_two_sq

/-- The separable Bell-edge mixture `σ_{I,X} = (1/2)(|B_I⟩⟨B_I| + |B_X⟩⟨B_X|)
= (1/2)(|++⟩⟨++| + |--⟩⟨--|)` . -/
theorem bellEdge_IX_separable :
    ((2 : ℂ)⁻¹) • (pureState (bellState .I) + pureState (bellState .X)) =
      ((2 : ℂ)⁻¹) • (prodPureState plusKet plusKet + prodPureState minusKet minusKet) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [prodPureState, pureState_apply, bellState_apply, plusKet, minusKet,
      Complex.conj_ofReal] <;>
    linear_combination inv_sqrt_two_sq - 2 * inv_sqrt_two_pow_four

/-- The separable Bell-edge mixture `σ_{I,Y} = (1/2)(|B_I⟩⟨B_I| + |B_Y⟩⟨B_Y|)
= (1/2)(|+i,-i⟩⟨+i,-i| + |-i,+i⟩⟨-i,+i|)`. -/
theorem bellEdge_IY_separable :
    ((2 : ℂ)⁻¹) • (pureState (bellState .I) + pureState (bellState .Y)) =
      ((2 : ℂ)⁻¹) • (prodPureState plusIKet minusIKet + prodPureState minusIKet plusIKet) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [prodPureState, pureState_apply, bellState_apply, plusIKet, minusIKet,
      Complex.conj_ofReal] <;>
    ring_nf <;>
    simp only [Complex.I_sq, Complex.I_pow_four, inv_sqrt_two_sq, inv_sqrt_two_pow_four] <;>
    norm_num

/-- A separable Bell-diagonal state: probability weights `(p_I, p_X, p_Y, p_Z)` summing to `1`
with every weight `≤ 1/2` (equivalently a convex combination of the six separable Bell-edge
mixtures). -/
@[ext]
structure SeparableBellMix where
  /-- Probability assigned to each Bell state. -/
  prob : Pauli → ℝ
  /-- Every probability is nonnegative. -/
  prob_nonneg : ∀ P, 0 ≤ prob P
  /-- Probabilities sum to `1`. -/
  sum_prob : ∑ P : Pauli, prob P = 1
  /-- Separability bound: no Bell overlap exceeds `1/2`. -/
  prob_le_half : ∀ P, prob P ≤ 1 / 2

/-- Density matrix of a separable Bell-diagonal state. -/
noncomputable def SeparableBellMix.densityMatrix (s : SeparableBellMix) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ∑ P : Pauli, (s.prob P : ℂ) • pureState (bellState P)

/-- Bell-basis expansion of a separable Bell-diagonal mixture. -/
theorem SeparableBellMix.densityMatrix_eq_sum (s : SeparableBellMix) :
    s.densityMatrix = ∑ P : Pauli, (s.prob P : ℂ) • pureState (bellState P) := by
  rw [SeparableBellMix.densityMatrix]

/-- Every separable Bell-diagonal state with `prob I = 1/2` is an explicit convex combination of
the three product-state mixtures `σ_{I,X}`, `σ_{I,Y}`, `σ_{I,Z}`. -/
theorem SeparableBellMix.densityMatrix_eq_edges (s : SeparableBellMix) (hI : s.prob .I = 1 / 2) :
    s.densityMatrix =
      ((2 * s.prob .X : ℝ) : ℂ) •
        (((2 : ℂ)⁻¹) • (pureState (bellState .I) + pureState (bellState .X))) +
      ((2 * s.prob .Y : ℝ) : ℂ) •
        (((2 : ℂ)⁻¹) • (pureState (bellState .I) + pureState (bellState .Y))) +
      ((2 * s.prob .Z : ℝ) : ℂ) •
        (((2 : ℂ)⁻¹) • (pureState (bellState .I) + pureState (bellState .Z))) := by
  have hsum := s.sum_prob
  change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), s.prob P = 1 at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum
  have hxyz : s.prob .X + s.prob .Y + s.prob .Z = 1 / 2 := by linarith
  rw [SeparableBellMix.densityMatrix]
  have h4 :
      (∑ P : Pauli, (s.prob P : ℂ) • pureState (bellState P)) =
        (s.prob .I : ℂ) • pureState (bellState .I) +
        (s.prob .X : ℂ) • pureState (bellState .X) +
        (s.prob .Y : ℂ) • pureState (bellState .Y) +
        (s.prob .Z : ℂ) • pureState (bellState .Z) := by
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = _
    simp [add_assoc]
  rw [h4, hI]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hxyzC : (s.prob .X : ℂ) + (s.prob .Y : ℂ) + (s.prob .Z : ℂ) = (2 : ℂ)⁻¹ := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hxyz
    simpa using h
  push_cast
  linear_combination (pureState (bellState .I) i j) * (-hxyzC)

/-- Explicit LOCC artificial-noise decay: `u` can be converted to `v` by keeping `u` with
probability `λ ∈ [0, 1]` and otherwise replacing it with a locally preparable separable
Bell-diagonal state `s`. -/
def DecaysViaLOCC (u v : OddsVec) : Prop :=
  ∃ (lam : ℝ) (s : SeparableBellMix),
    0 ≤ lam ∧ lam ≤ 1 ∧
      errModelDensityMatrix v =
        (lam : ℂ) • errModelDensityMatrix u + ((1 - lam : ℝ) : ℂ) • s.densityMatrix

theorem decaysViaLOCC_iff (u v : OddsVec) :
    DecaysViaLOCC u v ↔
      ∃ (lam : ℝ) (s : SeparableBellMix),
        0 ≤ lam ∧ lam ≤ 1 ∧
          errModelDensityMatrix v =
            (lam : ℂ) • errModelDensityMatrix u + ((1 - lam : ℝ) : ℂ) • s.densityMatrix := by
  rw [DecaysViaLOCC]

/-- Pauli-channel artificial-noise decay: `u` can be converted to `v` by applying a random local
Pauli channel `ρ ↦ ∑_P q_P (I ⊗ P) ρ (I ⊗ P)ᴴ`. -/
def DecaysViaPauli (u v : OddsVec) : Prop :=
  ∃ q : Pauli → ℝ,
    (∀ P, 0 ≤ q P) ∧ (∑ P : Pauli, q P = 1) ∧
      errModelDensityMatrix v =
        ∑ P : Pauli, (q P : ℂ) •
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P) * errModelDensityMatrix u *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P)ᴴ)

theorem decaysViaPauli_iff (u v : OddsVec) :
    DecaysViaPauli u v ↔
      ∃ q : Pauli → ℝ,
        (∀ P, 0 ≤ q P) ∧ (∑ P : Pauli, q P = 1) ∧
          errModelDensityMatrix v =
            ∑ P : Pauli, (q P : ℂ) •
              (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P) * errModelDensityMatrix u *
                ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P)ᴴ) := by
  rw [DecaysViaPauli]

/-- Literal componentwise sufficient condition of Equation (2) (`main.tex:190`):
`w₁ ≥ w₂ ∧ x₁ ≤ x₂ ∧ y₁ ≤ y₂ ∧ z₁ ≤ z₂`. -/
def OddsComponentLE (u v : OddsVec) : Prop :=
  v.w ≤ u.w ∧ u.x ≤ v.x ∧ u.y ≤ v.y ∧ u.z ≤ v.z

theorem oddsComponentLE_iff (u v : OddsVec) :
    OddsComponentLE u v ↔ v.w ≤ u.w ∧ u.x ≤ v.x ∧ u.y ≤ v.y ∧ u.z ≤ v.z := by
  rw [OddsComponentLE]

/-- Scale-invariant ratio ordering `x₁/w₁ ≤ x₂/w₂ ∧ y₁/w₁ ≤ y₂/w₂ ∧ z₁/w₁ ≤ z₂/w₂`
(cleared of denominators). -/
def OddsRatioLE (u v : OddsVec) : Prop :=
  0 < u.w ∧ 0 < v.w ∧ v.w * u.x ≤ u.w * v.x ∧ v.w * u.y ≤ u.w * v.y ∧ v.w * u.z ≤ u.w * v.z

theorem oddsRatioLE_iff (u v : OddsVec) :
    OddsRatioLE u v ↔
      0 < u.w ∧ 0 < v.w ∧
        v.w * u.x ≤ u.w * v.x ∧ v.w * u.y ≤ u.w * v.y ∧ v.w * u.z ≤ u.w * v.z := by
  rw [OddsRatioLE]

theorem oddsComponentLE_implies_oddsRatioLE {u v : OddsVec} (h : OddsComponentLE u v)
    (hv : 0 < v.w) : OddsRatioLE u v := by
  rcases h with ⟨hw, hx, hy, hz⟩
  refine ⟨lt_of_lt_of_le hv hw, hv, ?_, ?_, ?_⟩
  · exact mul_le_mul hw hx u.x_nonneg u.w_nonneg
  · exact mul_le_mul hw hy u.y_nonneg u.w_nonneg
  · exact mul_le_mul hw hz u.z_nonneg u.w_nonneg

theorem oddsRatioLE_fidelity_ge {u v : OddsVec} (h : OddsRatioLE u v) :
    v.fidelity ≤ u.fidelity := by
  rcases h with ⟨_, _, hx, hy, hz⟩
  rw [OddsVec.fidelity, OddsVec.fidelity,
    div_le_div_iff₀ v.total_pos' u.total_pos', OddsVec.total, OddsVec.total]
  linarith

/-- Bell-basis coordinate formula for `DecaysViaLOCC`. -/
theorem decaysViaLOCC_prob_eq {u v : OddsVec} {lam : ℝ} {s : SeparableBellMix}
    (heq : errModelDensityMatrix v =
      (lam : ℂ) • errModelDensityMatrix u + ((1 - lam : ℝ) : ℂ) • s.densityMatrix)
    (P : Pauli) :
    v.prob P = lam * u.prob P + (1 - lam) * s.prob P := by
  have hov := congrArg (fun M => star (bellState P).ofLp ⬝ᵥ (M *ᵥ (bellState P).ofLp)) heq
  have hsov :
      star (bellState P).ofLp ⬝ᵥ (s.densityMatrix *ᵥ (bellState P).ofLp) =
        (s.prob P : ℂ) := by
    rw [SeparableBellMix.densityMatrix, Matrix.sum_mulVec, dotProduct_sum]
    have hterm (Q : Pauli) :
        star (bellState P).ofLp ⬝ᵥ (((s.prob Q : ℂ) • pureState (bellState Q)) *ᵥ
          (bellState P).ofLp) = if P = Q then (s.prob Q : ℂ) else 0 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, bell_pureState_overlap P Q P]
      by_cases hQ : P = Q
      · subst hQ; simp
      · simp [hQ, Ne.symm hQ]
    simp_rw [hterm]
    simp
  rw [bellOverlap_errModelDensityMatrix, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, bellOverlap_errModelDensityMatrix, hsov] at hov
  exact_mod_cast hov

/-- Mixing with separable states cannot strictly increase fidelity above `1/2`. -/
theorem decaysViaLOCC_fidelity_ge {u v : OddsVec} (h : DecaysViaLOCC u v)
    (hv : 1 / 2 < v.fidelity) : v.fidelity ≤ u.fidelity := by
  rcases h with ⟨lam, s, hlam0, hlam1, heq⟩
  have hreal : v.fidelity = lam * u.fidelity + (1 - lam) * s.prob .I :=
    decaysViaLOCC_prob_eq heq .I
  have hsI : s.prob .I ≤ 1 / 2 := s.prob_le_half .I
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos <;> nlinarith

/-- Repaired Equation (2) (`main.tex:190-195`): whenever `u` dominates `v` in the scale-invariant
odds ratio order (in particular whenever `OddsComponentLE u v` with `0 < v.w`) and the target state
`v` has infidelity `≤ 1/2`, `u` decays to `v` via an explicit LOCC mixture with separable Bell-edge
states. -/
theorem oddsRatioLE_implies_decaysViaLOCC {u v : OddsVec} (h : OddsRatioLE u v)
    (hv : v.infidelity ≤ 1 / 2) : DecaysViaLOCC u v := by
  have hfid_ge : v.fidelity ≤ u.fidelity := oddsRatioLE_fidelity_ge h
  have hfv_ge : 1 / 2 ≤ v.fidelity := by linarith [v.fidelity_add_infidelity]
  have hfu_ge : 1 / 2 ≤ u.fidelity := le_trans hfv_ge hfid_ge
  rcases eq_or_lt_of_le hfid_ge with heq_fid | hlt_fid
  · -- Equal fidelity + `OddsRatioLE` implies identical normalized probabilities.
    have hprob_eq : ∀ P : Pauli, u.prob P = v.prob P := by
      rcases h with ⟨huw, hvw, hx, hy, hz⟩
      have htot_eq : v.w * u.total = u.w * v.total := by
        rw [OddsVec.fidelity, OddsVec.fidelity, div_eq_div_iff v.total_ne_zero u.total_ne_zero]
          at heq_fid
        linarith
      have hsum_eq : v.w * (u.x + u.y + u.z) = u.w * (v.x + v.y + v.z) := by
        rw [OddsVec.total, OddsVec.total] at htot_eq
        linarith
      have hx' : v.w * u.x = u.w * v.x := by linarith
      have hy' : v.w * u.y = u.w * v.y := by linarith
      have hz' : v.w * u.z = u.w * v.z := by linarith
      intro P
      rw [OddsVec.prob, OddsVec.prob, div_eq_div_iff u.total_ne_zero v.total_ne_zero]
      have hcoord_eq : v.w * u.coord P = u.w * v.coord P := by
        cases P
        · exact mul_comm _ _
        · exact hx'
        · exact hy'
        · exact hz'
      have hmul : u.w * (u.coord P * v.total) = u.w * (v.coord P * u.total) := by
        calc u.w * (u.coord P * v.total)
            = u.coord P * (u.w * v.total) := by ring
          _ = u.coord P * (v.w * u.total) := by rw [← htot_eq]
          _ = (v.w * u.coord P) * u.total := by ring
          _ = (u.w * v.coord P) * u.total := by rw [hcoord_eq]
          _ = u.w * (v.coord P * u.total) := by ring
      exact mul_left_cancel₀ (ne_of_gt huw) hmul
    refine ⟨1, ⟨fun _ => 1 / 4, fun _ => by norm_num, ?_, fun _ => by norm_num⟩,
      zero_le_one, le_rfl, ?_⟩
    · change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), (1 / 4 : ℝ) = 1
      norm_num
    · rw [sub_self, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_one, one_smul]
      exact (errModelDensityMatrix_eq_iff v u).2 (fun P => (hprob_eq P).symm)
  · -- Strictly lower fidelity: explicit convex parameter `lam = (2*F_v - 1) / (2*F_u - 1)`.
    have hden_pos : 0 < 2 * u.fidelity - 1 := by linarith
    set lam : ℝ := (2 * v.fidelity - 1) / (2 * u.fidelity - 1) with hlam_def
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hlam_lt : lam < 1 := (div_lt_one hden_pos).2 (by linarith)
    have h1m_pos : 0 < 1 - lam := by linarith
    have hlam_le_ratio : lam ≤ v.fidelity / u.fidelity := by
      rw [hlam_def, div_le_div_iff₀ hden_pos (by linarith : 0 < u.fidelity)]
      nlinarith
    have hs_I : (v.prob .I - lam * u.prob .I) / (1 - lam) = 1 / 2 := by
      have hfu : u.prob .I = u.fidelity := rfl
      have hfv : v.prob .I = v.fidelity := rfl
      rw [hfu, hfv, div_eq_div_iff (ne_of_gt h1m_pos) (by norm_num : (2 : ℝ) ≠ 0)]
      have hmul : lam * (2 * u.fidelity - 1) = 2 * v.fidelity - 1 := by
        rw [hlam_def, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
      linarith
    have hs_nonneg : ∀ P : Pauli, 0 ≤ (v.prob P - lam * u.prob P) / (1 - lam) := by
      intro P
      refine div_nonneg ?_ (le_of_lt h1m_pos)
      have hle_P : lam * u.prob P ≤ v.prob P := by
        rcases h with ⟨huw, hvw, hx, hy, hz⟩
        have hstep1 : lam * u.prob P ≤ (v.fidelity / u.fidelity) * u.prob P :=
          mul_le_mul_of_nonneg_right hlam_le_ratio (u.prob_nonneg P)
        have hstep2 : (v.fidelity / u.fidelity) * u.prob P ≤ v.prob P := by
          rw [OddsVec.fidelity, OddsVec.fidelity, OddsVec.prob, OddsVec.prob]
          have hsimp :
              (v.w / v.total / (u.w / u.total)) * (u.coord P / u.total) =
                (v.w * u.coord P) / (u.w * v.total) := by
            field_simp [ne_of_gt huw, u.total_ne_zero, v.total_ne_zero]
          rw [hsimp, div_le_div_iff₀ (mul_pos huw v.total_pos') v.total_pos']
          have hP : v.w * u.coord P ≤ u.w * v.coord P := by
            cases P
            · exact le_of_eq (mul_comm _ _)
            · exact hx
            · exact hy
            · exact hz
          nlinarith [v.total_pos']
        exact le_trans hstep1 hstep2
      linarith
    have hs_sum : ∑ P : Pauli, (v.prob P - lam * u.prob P) / (1 - lam) = 1 := by
      rw [← sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, u.sum_prob, v.sum_prob, mul_one]
      exact div_self (ne_of_gt h1m_pos)
    have hs_le_half : ∀ P : Pauli, (v.prob P - lam * u.prob P) / (1 - lam) ≤ 1 / 2 := by
      intro P
      cases P
      · exact le_of_eq hs_I
      · have htot := hs_sum
        change ∑ Q ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = 1 at htot
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at htot
        linarith [hs_I, hs_nonneg .Y, hs_nonneg .Z]
      · have htot := hs_sum
        change ∑ Q ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = 1 at htot
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at htot
        linarith [hs_I, hs_nonneg .X, hs_nonneg .Z]
      · have htot := hs_sum
        change ∑ Q ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = 1 at htot
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at htot
        linarith [hs_I, hs_nonneg .X, hs_nonneg .Y]
    refine ⟨lam, ⟨fun P => (v.prob P - lam * u.prob P) / (1 - lam),
      hs_nonneg, hs_sum, hs_le_half⟩, hlam0, le_of_lt hlam_lt, ?_⟩
    rw [errModelDensityMatrix, errModelDensityMatrix, SeparableBellMix.densityMatrix,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    have hreal :
        v.prob P = lam * u.prob P + (1 - lam) * ((v.prob P - lam * u.prob P) / (1 - lam)) := by
      field_simp [ne_of_gt h1m_pos]
      ring
    exact_mod_cast hreal

/-- Repaired Equation (2) directly in terms of `OddsComponentLE`. -/
theorem oddsComponentLE_implies_decaysViaLOCC {u v : OddsVec} (h : OddsComponentLE u v)
    (hv_pos : 0 < v.w) (hv_inf : v.infidelity ≤ 1 / 2) : DecaysViaLOCC u v :=
  oddsRatioLE_implies_decaysViaLOCC (oddsComponentLE_implies_oddsRatioLE h hv_pos) hv_inf

/-- Counterexample showing Equation (2) (`main.tex:190-195`) fails for LOCC artificial noise
without the target infidelity bound `v.infidelity ≤ 1/2`: `u = [1, 0, 1/10, 0]` and
`v = [1, 100, 1/10, 0]` satisfy `OddsComponentLE u v`, yet `v` has Bell-state overlap
`p_X(v) = 1000/1011 > 10/11 = max_P p_P(u)`, which cannot arise from any LOCC mixture with a
separable state. -/
theorem exists_oddsComponentLE_not_decaysViaLOCC :
    ∃ u v : OddsVec, 0 < v.w ∧ OddsComponentLE u v ∧ ¬ DecaysViaLOCC u v := by
  let u : OddsVec := OddsVec.mkNorm 0 (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num)
  let v : OddsVec := OddsVec.mkNorm 100 (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, v, by norm_num [v, OddsVec.mkNorm], ?_, ?_⟩
  · refine ⟨by norm_num [u, v, OddsVec.mkNorm], by norm_num [u, v, OddsVec.mkNorm],
      by norm_num [u, v, OddsVec.mkNorm], by norm_num [u, v, OddsVec.mkNorm]⟩
  · rintro ⟨lam, s, hlam0, hlam1, heq⟩
    have hX := decaysViaLOCC_prob_eq heq .X
    have huX : u.prob .X = 0 := by
      simp [u, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord]
    have hvX : v.prob .X = 1000 / 1011 := by
      simp [v, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord, OddsVec.total]
      norm_num
    have hsX : s.prob .X ≤ 1 / 2 := s.prob_le_half .X
    rw [huX, hvX] at hX
    nlinarith

/-- Bell-basis convolution formula for `DecaysViaPauli`. -/
theorem decaysViaPauli_prob_eq {u v : OddsVec} {q : Pauli → ℝ}
    (heq : errModelDensityMatrix v =
      ∑ P : Pauli, (q P : ℂ) •
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P) * errModelDensityMatrix u *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P)ᴴ))
    (R : Pauli) :
    v.prob R = ∑ P : Pauli, q P * u.prob (pauliMul P R) := by
  have hov := congrArg (fun M => star (bellState R).ofLp ⬝ᵥ (M *ᵥ (bellState R).ofLp)) heq
  rw [bellOverlap_errModelDensityMatrix] at hov
  have hpauli_rhs :
      (∑ P : Pauli, (q P : ℂ) •
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P) * errModelDensityMatrix u *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix P)ᴴ)) =
      ∑ P : Pauli, ∑ Q : Pauli,
        ((q P * u.prob Q : ℝ) : ℂ) • pureState (bellState (pauliMul P Q)) := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [errModelDensityMatrix, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      one_kron_pauli_conj_pureState_bellState P Q]
    push_cast
    rfl
  rw [hpauli_rhs, Matrix.sum_mulVec, dotProduct_sum] at hov
  have hterm (P : Pauli) :
      star (bellState R).ofLp ⬝ᵥ
        ((∑ Q : Pauli, ((q P * u.prob Q : ℝ) : ℂ) •
          pureState (bellState (pauliMul P Q))) *ᵥ (bellState R).ofLp) =
        ((q P * u.prob (pauliMul P R) : ℝ) : ℂ) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hinner (Q : Pauli) :
        star (bellState R).ofLp ⬝ᵥ
          ((((q P * u.prob Q : ℝ) : ℂ) • pureState (bellState (pauliMul P Q))) *ᵥ
            (bellState R).ofLp) =
        if pauliMul P Q = R then ((q P * u.prob Q : ℝ) : ℂ) else 0 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        bell_pureState_overlap R (pauliMul P Q) R]
      by_cases hPQ : pauliMul P Q = R
      · simp [hPQ]
      · simp [hPQ, Ne.symm hPQ]
    simp_rw [hinner]
    have huniq : ∀ Q : Pauli, pauliMul P Q = R ↔ Q = pauliMul P R := fun Q => by
      cases P <;> cases Q <;> cases R <;> decide
    simp_rw [huniq]
    simp
  simp_rw [hterm] at hov
  exact_mod_cast hov

/-- Counterexample showing Equation (2) (`main.tex:190-195`) fails even at low infidelity
(`< 1/5`) if artificial noise is restricted to local Pauli channels (`DecaysViaPauli`):
`u = [1, 1/10, 0, 0]` and `v = [1, 1/10, 1/10, 0]` satisfy `OddsComponentLE u v` and
`v.infidelity = 1/6 < 1/2`, yet no Pauli channel maps `u` to `v`. -/
theorem exists_oddsComponentLE_not_decaysViaPauli :
    ∃ u v : OddsVec, u.infidelity < 1 / 2 ∧ v.infidelity < 1 / 2 ∧
      OddsComponentLE u v ∧ ¬ DecaysViaPauli u v := by
  let u : OddsVec := OddsVec.mkNorm (1 / 10) 0 0 (by norm_num) (by norm_num) (by norm_num)
  let v : OddsVec := OddsVec.mkNorm (1 / 10) (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · rw [OddsVec.infidelity_lt_half_iff]; norm_num [u, OddsVec.mkNorm]
  · rw [OddsVec.infidelity_lt_half_iff]; norm_num [v, OddsVec.mkNorm]
  · refine ⟨by norm_num [u, v, OddsVec.mkNorm], by norm_num [u, v, OddsVec.mkNorm],
      by norm_num [u, v, OddsVec.mkNorm], by norm_num [u, v, OddsVec.mkNorm]⟩
  · rintro ⟨q, hq_nonneg, _, heq⟩
    have hZ := decaysViaPauli_prob_eq heq .Z
    have hY := decaysViaPauli_prob_eq heq .Y
    change v.prob .Z = ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), q P * u.prob (pauliMul P .Z) at hZ
    change v.prob .Y = ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), q P * u.prob (pauliMul P .Y) at hY
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, pauliMul] at hZ hY
    have huI : u.prob .I = 10 / 11 := by
      simp [u, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord, OddsVec.total]; norm_num
    have huX : u.prob .X = 1 / 11 := by
      simp [u, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord, OddsVec.total]; norm_num
    have huY : u.prob .Y = 0 := by simp [u, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord]
    have huZ : u.prob .Z = 0 := by simp [u, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord]
    have hvZ : v.prob .Z = 0 := by simp [v, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord]
    have hvY : v.prob .Y = 1 / 12 := by
      simp [v, OddsVec.prob, OddsVec.mkNorm, OddsVec.coord, OddsVec.total]; norm_num
    rw [huI, huX, huY, huZ, hvZ] at hZ
    rw [huI, huX, huY, huZ, hvY] at hY
    nlinarith [hq_nonneg .Y, hq_nonneg .Z]

end Papers.arxiv_2311_10971
