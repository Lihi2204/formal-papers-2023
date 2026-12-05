module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W J P van Tonder, J Links, "Supersymmetry
   and integrability for a class of XY central spin models", arXiv:2303.17837 (v1),
   https://arxiv.org/abs/2303.17837. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17837.Integrability
public import Papers.arxiv_2303_17837.BetheAnsatz

/-!
# Operator Quadratic Identities for Spin-$1/2$ Bath and Joint Non-Vacuity

This module proves from first principles the operator quadratic identities for the modified
conserved operators $\tilde{Q}_j$ in a spin-$1/2$ bath (Section 4, Eq. (9), lines 198–206 of
`draft_v3.tex`) of W. J. P. van Tonder and J. Links, *"Supersymmetry and integrability for a class
of $XY$ central spin models"*, `arXiv:2303.17837v1`, and connects them directly to the eigenvalue
relations, the Bethe Ansatz equations, and a concrete multi-qubit eigenstate witness:

1. **Bath spin-$1/2$ Pauli algebra**: product identities
   $S_j^\alpha S_j^\beta = \frac{i}{2}\varepsilon^{\alpha\beta\gamma} S_j^\gamma$ under
   `sys.IsSpinHalfBath`, and the squaring identity
   $(S_j^x X + S_j^y Y + S_j^z Z)^2 = \frac{1}{4}(X^2 + Y^2 + Z^2) + \frac{i}{2}(S_j^z[X,Y] +
   S_j^x[Y,Z] + S_j^y[Z,X])$.
2. **Operator quadratic identity** (`modifiedConservedQ_sq_of_isSpinHalfBath`) and its
   **simultaneous-eigenstate corollary**
   (`quadraticEigenvalueRelation_of_modifiedConservedQ_eigenstate`).
3. **End-to-end non-vacuity witness** (`exists_qubit_bethe_witness`): concrete non-degenerate
   anisotropic central spin system on `QuantumInformation.QubitSpace 3` ($L = 2$,
   $\beta = 1$, $\gamma = \sqrt{313/16}$, $\lambda = \sqrt{77/16}$, $\mu = 1$,
   $\epsilon = (2, 4)$, complex-conjugate Bethe roots $v = (4 + 2i, 4 - 2i)$, $\alpha_+ = 2$)
   jointly realizing `p.WellFormed`, `IsSpinHalfBath`, `QuadraticEigenvalueRelation`,
   `BetheAnsatzEquation`, `SummedBetheEquation`, and exact $H^2$ eigenvalue $E^2 = 359 / 8$.
-/

public section

namespace Papers.arxiv_2303_17837

open Complex BigOperators Finset QuantumInformation

variable {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-! ## Section 4.0: Spin-$1/2$ Bath Pauli Products and Squaring Identity -/

private lemma eq_half_smul_of_sub_of_add_zero {x y z : A}
    (hsub : x - y = z) (hadd : x + y = 0) :
    x = ((1 / 2 : ℝ) : ℂ) • z := by
  have h2 : (2 : ℂ) • x = z := by
    calc (2 : ℂ) • x = ((1 : ℂ) + (1 : ℂ)) • x := by norm_num
      _ = x + x := by rw [add_smul, one_smul]
      _ = (x - y) + (x + y) := by abel
      _ = z := by rw [hsub, hadd, add_zero]
  calc x = (1 : ℂ) • x := (one_smul ℂ x).symm
    _ = (((1 / 2 : ℝ) : ℂ) * (2 : ℂ)) • x := by push_cast; norm_num
    _ = ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • x) := mul_smul _ _ _
    _ = ((1 / 2 : ℝ) : ℂ) • z := by rw [h2]

private lemma bath_comm_same (sys : CentralSpinSystem L A) (j : Fin L) (a b : SpinAxis) :
    sys.S j a * sys.S j b - sys.S j b * sys.S j a =
      Complex.I • ∑ c : SpinAxis, (leviCivita a b c : ℂ) • sys.S j c := by
  simpa using sys.comm_S j j a b

private lemma bath_comm_ne (sys : CentralSpinSystem L A) {j k : Fin L} (hjk : j ≠ k)
    (a b : SpinAxis) :
    sys.S j a * sys.S k b = sys.S k b * sys.S j a :=
  sub_eq_zero.mp (by simpa [hjk] using sys.comm_S j k a b)

private lemma bath_x_mul_y (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath) (j : Fin L) :
    sys.S j .x * sys.S j .y = ((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S j .z) := by
  apply eq_half_smul_of_sub_of_add_zero
  · have h := bath_comm_same sys j .x .y
    rw [sum_spinAxis] at h
    simpa using h
  · exact hBath.S_anticomm j (by decide)

private lemma bath_y_mul_x (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath) (j : Fin L) :
    sys.S j .y * sys.S j .x = -(((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S j .z)) := by
  rw [eq_neg_of_add_eq_zero_right (hBath.S_anticomm j (by decide : SpinAxis.x ≠ .y)),
    bath_x_mul_y sys hBath j]

private lemma bath_y_mul_z (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath) (j : Fin L) :
    sys.S j .y * sys.S j .z = ((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S j .x) := by
  apply eq_half_smul_of_sub_of_add_zero
  · have h := bath_comm_same sys j .y .z
    rw [sum_spinAxis] at h
    simpa using h
  · exact hBath.S_anticomm j (by decide)

private lemma bath_z_mul_y (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath) (j : Fin L) :
    sys.S j .z * sys.S j .y = -(((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S j .x)) := by
  rw [eq_neg_of_add_eq_zero_right (hBath.S_anticomm j (by decide : SpinAxis.y ≠ .z)),
    bath_y_mul_z sys hBath j]

private lemma bath_z_mul_x (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath) (j : Fin L) :
    sys.S j .z * sys.S j .x = ((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S j .y) := by
  apply eq_half_smul_of_sub_of_add_zero
  · have h := bath_comm_same sys j .z .x
    rw [sum_spinAxis] at h
    simpa using h
  · exact hBath.S_anticomm j (by decide)

private lemma bath_x_mul_z (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath) (j : Fin L) :
    sys.S j .x * sys.S j .z = -(((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S j .y)) := by
  rw [eq_neg_of_add_eq_zero_right (hBath.S_anticomm j (by decide : SpinAxis.z ≠ .x)),
    bath_z_mul_x sys hBath j]

private lemma spin_dot_sq (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath) (j : Fin L)
    (X Y Z : A)
    (hX : ∀ a : SpinAxis, X * sys.S j a = sys.S j a * X)
    (hY : ∀ a : SpinAxis, Y * sys.S j a = sys.S j a * Y)
    (hZ : ∀ a : SpinAxis, Z * sys.S j a = sys.S j a * Z) :
    (sys.S j .x * X + sys.S j .y * Y + sys.S j .z * Z) *
        (sys.S j .x * X + sys.S j .y * Y + sys.S j .z * Z) =
      ((1 / 4 : ℝ) : ℂ) • (X * X + Y * Y + Z * Z) +
        ((1 / 2 : ℝ) : ℂ) • (Complex.I • (sys.S j .z * (X * Y - Y * X) +
          sys.S j .x * (Y * Z - Z * Y) + sys.S j .y * (Z * X - X * Z))) := by
  have h1 : ∀ (a b : SpinAxis) (U V : A), (U * sys.S j b = sys.S j b * U) →
      (sys.S j a * U) * (sys.S j b * V) = (sys.S j a * sys.S j b) * (U * V) := by
    intro a b U V hU
    calc (sys.S j a * U) * (sys.S j b * V)
        = sys.S j a * (U * sys.S j b) * V := by simp only [mul_assoc]
      _ = sys.S j a * (sys.S j b * U) * V := by rw [hU]
      _ = (sys.S j a * sys.S j b) * (U * V) := by simp only [mul_assoc]
  have hexp :
      (sys.S j .x * X + sys.S j .y * Y + sys.S j .z * Z) *
          (sys.S j .x * X + sys.S j .y * Y + sys.S j .z * Z) =
        (sys.S j .x * X) * (sys.S j .x * X) + (sys.S j .y * Y) * (sys.S j .y * Y) +
          (sys.S j .z * Z) * (sys.S j .z * Z) +
          ((sys.S j .x * X) * (sys.S j .y * Y) + (sys.S j .y * Y) * (sys.S j .x * X)) +
          ((sys.S j .y * Y) * (sys.S j .z * Z) + (sys.S j .z * Z) * (sys.S j .y * Y)) +
          ((sys.S j .z * Z) * (sys.S j .x * X) + (sys.S j .x * X) * (sys.S j .z * Z)) := by
    noncomm_ring
  rw [hexp,
    h1 .x .x X X (hX .x), h1 .y .y Y Y (hY .y), h1 .z .z Z Z (hZ .z),
    h1 .x .y X Y (hX .y), h1 .y .x Y X (hY .x),
    h1 .y .z Y Z (hY .z), h1 .z .y Z Y (hZ .y),
    h1 .z .x Z X (hZ .x), h1 .x .z X Z (hX .z),
    hBath.S_sq j .x, hBath.S_sq j .y, hBath.S_sq j .z,
    bath_x_mul_y sys hBath j, bath_y_mul_x sys hBath j,
    bath_y_mul_z sys hBath j, bath_z_mul_y sys hBath j,
    bath_z_mul_x sys hBath j, bath_x_mul_z sys hBath j]
  simp only [smul_mul_assoc, one_mul, neg_mul, smul_add, mul_sub, smul_sub]
  abel

/-! ## Section 4.1: Decomposition of $\tilde{Q}_j$ and Proof of Operator Eq. (9) -/

private noncomputable def opX (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  ((2 * p.γ / p.fPlus j : ℝ) : ℂ) • (1 : A) +
    ∑ k ∈ univ.erase j, ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • sys.S k .x

private noncomputable def opY (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • (1 : A) +
    ∑ k ∈ univ.erase j, ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • sys.S k .y

private noncomputable def opZ (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  -((2 : ℂ) • sys.S0 .z) +
    ∑ k ∈ univ.erase j, ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • sys.S k .z

private noncomputable def opW (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  sys.S j .x * opX sys p j + sys.S j .y * opY sys p j + sys.S j .z * opZ sys p j

private noncomputable def coeffC (p : ModelParams L) (j k : Fin L) : ℝ :=
  p.fPlus k * p.fMinus k / (p.ε j - p.ε k)

private noncomputable def shiftD (p : ModelParams L) (j : Fin L) : ℝ :=
  ∑ k ∈ univ.erase j, coeffC p j k

private lemma opX_comm_S (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L)
    (a : SpinAxis) : opX sys p j * sys.S j a = sys.S j a * opX sys p j := by
  rw [opX, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [smul_mul_assoc, mul_smul_comm, bath_comm_ne sys (ne_of_mem_erase hk) .x a]

private lemma opY_comm_S (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L)
    (a : SpinAxis) : opY sys p j * sys.S j a = sys.S j a * opY sys p j := by
  rw [opY, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [smul_mul_assoc, mul_smul_comm, bath_comm_ne sys (ne_of_mem_erase hk) .y a]

private lemma opZ_comm_S (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L)
    (a : SpinAxis) : opZ sys p j * sys.S j a = sys.S j a * opZ sys p j := by
  rw [opZ, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    S0_mul_S sys .z a j, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [smul_mul_assoc, mul_smul_comm, bath_comm_ne sys (ne_of_mem_erase hk) .z a]

private lemma modifiedConservedQ_eq_opW_sub_shiftD
    (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath)
    (p : ModelParams L) (j : Fin L) :
    modifiedConservedQ sys p j =
      opW sys p j - (((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) • (1 : A) := by
  rw [modifiedConservedQ_eq_of_isSpinHalfBath sys hBath p j, opW, opX, opY, opZ, shiftD]
  simp only [mul_add, mul_neg, mul_smul_comm, mul_one, Finset.mul_sum, Finset.smul_sum,
    smul_add, smul_sub, smul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    S0_mul_S sys .z .z j]
  have hx :
      ∑ k ∈ univ.erase j,
          ((2 : ℂ) * (((1 / (p.ε j - p.ε k) : ℝ) : ℂ) * ((p.fPlus j * p.fMinus k : ℝ) : ℂ))) •
            (sys.S j .x * sys.S k .x) =
        ∑ k ∈ univ.erase j,
          ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (sys.S j .x * sys.S k .x) := by
    refine sum_congr rfl fun k _ => ?_
    congr 1; push_cast; ring
  have hy :
      ∑ k ∈ univ.erase j,
          ((2 : ℂ) * (((1 / (p.ε j - p.ε k) : ℝ) : ℂ) * ((p.fMinus j * p.fPlus k : ℝ) : ℂ))) •
            (sys.S j .y * sys.S k .y) =
        ∑ k ∈ univ.erase j,
          ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (sys.S j .y * sys.S k .y) := by
    refine sum_congr rfl fun k _ => ?_
    congr 1; push_cast; ring
  have hz :
      ∑ k ∈ univ.erase j,
          ((2 : ℂ) * ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ)) •
            (sys.S j .z * sys.S k .z) =
        ∑ k ∈ univ.erase j,
          ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (sys.S j .z * sys.S k .z) := by
    refine sum_congr rfl fun k _ => ?_
    congr 1; push_cast; ring
  have h1 :
      ∑ k ∈ univ.erase j,
          ((2 : ℂ) * (((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) *
            ((1 / 4 : ℝ) : ℂ))) • (1 : A) =
        ((∑ k ∈ univ.erase j, (1 / 2 : ℝ) * coeffC p j k : ℝ) : ℂ) • (1 : A) := by
    push_cast
    rw [Finset.sum_smul]
    refine sum_congr rfl fun k _ => ?_
    congr 1; rw [coeffC]; push_cast; ring
  rw [hx, hy, hz, h1]
  abel

private lemma comm_linear_sum (sys : CentralSpinSystem L A) (j : Fin L) (a b : SpinAxis)
    (c₁ c₂ : ℂ) (f g : Fin L → ℂ) :
    (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) *
        (c₂ • (1 : A) + ∑ l ∈ univ.erase j, g l • sys.S l b) -
      (c₂ • (1 : A) + ∑ l ∈ univ.erase j, g l • sys.S l b) *
        (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) =
      ∑ k ∈ univ.erase j, (f k * g k) • (sys.S k a * sys.S k b - sys.S k b * sys.S k a) := by
  have h1 :
      (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) *
          (c₂ • (1 : A) + ∑ l ∈ univ.erase j, g l • sys.S l b) =
        (c₁ * c₂) • (1 : A) + c₂ • (∑ k ∈ univ.erase j, f k • sys.S k a) +
          c₁ • (∑ l ∈ univ.erase j, g l • sys.S l b) +
          ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S k a * sys.S l b) := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm]
    abel
  have h2 :
      (c₂ • (1 : A) + ∑ l ∈ univ.erase j, g l • sys.S l b) *
          (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) =
        (c₁ * c₂) • (1 : A) + c₂ • (∑ k ∈ univ.erase j, f k • sys.S k a) +
          c₁ • (∑ l ∈ univ.erase j, g l • sys.S l b) +
          ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S l b * sys.S k a) := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, mul_comm c₂ c₁, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (g _) (f _)]
    abel
  rw [h1, h2]
  have hsub :
      (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S k a * sys.S l b)) -
        (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S l b * sys.S k a)) =
      ∑ k ∈ univ.erase j, (f k * g k) • (sys.S k a * sys.S k b - sys.S k b * sys.S k a) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · rw [smul_sub]
    · intro l _ hlk
      rw [bath_comm_ne sys hlk.symm a b, sub_self]
    · intro hnot; exact (hnot hk).elim
  calc _ = (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S k a * sys.S l b)) -
          (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S l b * sys.S k a)) := by
          abel
    _ = _ := hsub

private lemma comm_linear_sum_S0 (sys : CentralSpinSystem L A) (j : Fin L) (a b : SpinAxis)
    (c₁ : ℂ) (f g : Fin L → ℂ) :
    (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) *
        (-((2 : ℂ) • sys.S0 .z) + ∑ l ∈ univ.erase j, g l • sys.S l b) -
      (-((2 : ℂ) • sys.S0 .z) + ∑ l ∈ univ.erase j, g l • sys.S l b) *
        (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) =
      ∑ k ∈ univ.erase j, (f k * g k) • (sys.S k a * sys.S k b - sys.S k b * sys.S k a) := by
  have hS0 : ∀ k, sys.S k a * sys.S0 .z = sys.S0 .z * sys.S k a := fun k =>
    (S0_mul_S sys .z a k).symm
  have h1 :
      (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) *
          (-((2 : ℂ) • sys.S0 .z) + ∑ l ∈ univ.erase j, g l • sys.S l b) =
        -(c₁ • ((2 : ℂ) • sys.S0 .z)) -
          (2 : ℂ) • (sys.S0 .z * ∑ k ∈ univ.erase j, f k • sys.S k a) +
          c₁ • (∑ l ∈ univ.erase j, g l • sys.S l b) +
          ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S k a * sys.S l b) := by
    rw [add_mul, mul_add, mul_add, mul_neg, mul_neg, smul_mul_assoc, one_mul,
      smul_mul_assoc, one_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_mul_assoc, smul_smul, hS0]
    simp_rw [mul_comm (g _) (f _)]
    abel
  have h2 :
      (-((2 : ℂ) • sys.S0 .z) + ∑ l ∈ univ.erase j, g l • sys.S l b) *
          (c₁ • (1 : A) + ∑ k ∈ univ.erase j, f k • sys.S k a) =
        -(c₁ • ((2 : ℂ) • sys.S0 .z)) -
          (2 : ℂ) • (sys.S0 .z * ∑ k ∈ univ.erase j, f k • sys.S k a) +
          c₁ • (∑ l ∈ univ.erase j, g l • sys.S l b) +
          ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S l b * sys.S k a) := by
    rw [add_mul, mul_add, mul_add, neg_mul, neg_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, mul_smul_comm, mul_one, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (g _) (f _)]
    abel
  rw [h1, h2]
  have hsub :
      (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S k a * sys.S l b)) -
        (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S l b * sys.S k a)) =
      ∑ k ∈ univ.erase j, (f k * g k) • (sys.S k a * sys.S k b - sys.S k b * sys.S k a) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · rw [smul_sub]
    · intro l _ hlk
      rw [bath_comm_ne sys hlk.symm a b, sub_self]
    · intro hnot; exact (hnot hk).elim
  calc _ = (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S k a * sys.S l b)) -
          (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase j, (f k * g l) • (sys.S l b * sys.S k a)) := by
          abel
    _ = _ := hsub

private lemma op_comm_terms (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    ((1 / 2 : ℝ) : ℂ) • (Complex.I • (sys.S j .z * (opX sys p j * opY sys p j -
          opY sys p j * opX sys p j) +
        sys.S j .x * (opY sys p j * opZ sys p j - opZ sys p j * opY sys p j) +
        sys.S j .y * (opZ sys p j * opX sys p j - opX sys p j * opZ sys p j))) =
      ∑ k ∈ univ.erase j, (coeffC p j k : ℂ) •
        (((2 * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
            (sys.S k .x * sys.S j .x) +
         ((2 * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
            (sys.S k .y * sys.S j .y) +
         ((2 * (p.fPlus j * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
            (sys.S k .z * sys.S j .z)) := by
  have hXY : opX sys p j * opY sys p j - opY sys p j * opX sys p j =
      Complex.I • ∑ k ∈ univ.erase j,
        ((4 * (p.fPlus j * p.fMinus j) * (p.fPlus k * p.fMinus k) /
          (p.ε j - p.ε k) ^ 2 : ℝ) : ℂ) • sys.S k .z := by
    rw [opX, opY, comm_linear_sum, Finset.smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc := bath_comm_same sys k .x .y
    rw [sum_spinAxis] at hc
    simp only [leviCivita_self_outer, leviCivita_self_right, leviCivita_x_y_z,
      Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul] at hc
    rw [hc, smul_smul, smul_smul, mul_comm Complex.I]
    congr 1
    have hr : (2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) *
        (2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) =
        4 * (p.fPlus j * p.fMinus j) * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) ^ 2 := by
      rw [div_mul_div_comm, ← sq]; ring
    exact congrArg (· * Complex.I) (by exact_mod_cast hr)
  have hYZ : opY sys p j * opZ sys p j - opZ sys p j * opY sys p j =
      Complex.I • ∑ k ∈ univ.erase j,
        ((4 * (p.fMinus j * p.fPlus k) * (p.fPlus k * p.fMinus k) /
          (p.ε j - p.ε k) ^ 2 : ℝ) : ℂ) • sys.S k .x := by
    rw [opY, opZ, comm_linear_sum_S0, Finset.smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc := bath_comm_same sys k .y .z
    rw [sum_spinAxis] at hc
    simp only [leviCivita_self_outer, leviCivita_self_right, leviCivita_y_z_x,
      Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_one, one_smul] at hc
    rw [hc, smul_smul, smul_smul, mul_comm Complex.I]
    congr 1
    have hr : (2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) *
        (2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k)) =
        4 * (p.fMinus j * p.fPlus k) * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) ^ 2 := by
      rw [div_mul_div_comm, ← sq]; ring
    exact congrArg (· * Complex.I) (by exact_mod_cast hr)
  have hZX : opZ sys p j * opX sys p j - opX sys p j * opZ sys p j =
      Complex.I • ∑ k ∈ univ.erase j,
        ((4 * (p.fPlus j * p.fMinus k) * (p.fPlus k * p.fMinus k) /
          (p.ε j - p.ε k) ^ 2 : ℝ) : ℂ) • sys.S k .y := by
    have hXZ := comm_linear_sum_S0 sys j .x .z
      ((2 * p.γ / p.fPlus j : ℝ) : ℂ)
      (fun k => ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ))
      (fun k => ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ))
    have hswap : opZ sys p j * opX sys p j - opX sys p j * opZ sys p j =
        -(opX sys p j * opZ sys p j - opZ sys p j * opX sys p j) := by abel
    rw [hswap, opX, opZ, hXZ, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hc := bath_comm_same sys k .x .z
    rw [sum_spinAxis] at hc
    simp only [leviCivita_self_outer, leviCivita_self_right, leviCivita_x_z_y,
      Complex.ofReal_zero, zero_smul, zero_add, add_zero, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul] at hc
    rw [hc, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul, mul_comm Complex.I]
    congr 1
    have hr : (2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) *
        (2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k)) =
        4 * (p.fPlus j * p.fMinus k) * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) ^ 2 := by
      rw [div_mul_div_comm, ← sq]; ring
    exact congrArg (· * Complex.I) (by exact_mod_cast hr)
  rw [hXY, hYZ, hZX]
  simp only [mul_smul_comm, smul_smul, Finset.mul_sum, Finset.smul_sum, smul_add,
    Finset.sum_add_distrib]
  have h1 :
      ∑ k ∈ univ.erase j,
          (((1 / 2 : ℝ) : ℂ) * (Complex.I * (Complex.I *
            ((4 * (p.fPlus j * p.fMinus j) * (p.fPlus k * p.fMinus k) /
              (p.ε j - p.ε k) ^ 2 : ℝ) : ℂ)))) • (sys.S j .z * sys.S k .z) =
        ∑ k ∈ univ.erase j,
          ((coeffC p j k : ℂ) *
            ((2 * (p.fPlus j * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ)) •
              (sys.S k .z * sys.S j .z) := by
    refine sum_congr rfl fun k hk => ?_
    rw [bath_comm_ne sys (ne_of_mem_erase hk).symm .z .z]
    congr 1; rw [coeffC, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
    have hsub : p.ε k - p.ε j = -(p.ε j - p.ε k) := by ring
    have hr : (1 / 2 : ℝ) * (-1 * (4 * (p.fPlus j * p.fMinus j) * (p.fPlus k * p.fMinus k) /
        (p.ε j - p.ε k) ^ 2)) =
        (p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) *
          (2 * (p.fPlus j * p.fMinus j) / (p.ε k - p.ε j)) := by
      rw [hsub, div_neg, mul_neg, div_mul_div_comm, ← sq]; ring
    exact_mod_cast hr
  have h2 :
      ∑ k ∈ univ.erase j,
          (((1 / 2 : ℝ) : ℂ) * (Complex.I * (Complex.I *
            ((4 * (p.fMinus j * p.fPlus k) * (p.fPlus k * p.fMinus k) /
              (p.ε j - p.ε k) ^ 2 : ℝ) : ℂ)))) • (sys.S j .x * sys.S k .x) =
        ∑ k ∈ univ.erase j,
          ((coeffC p j k : ℂ) *
            ((2 * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ)) •
              (sys.S k .x * sys.S j .x) := by
    refine sum_congr rfl fun k hk => ?_
    rw [bath_comm_ne sys (ne_of_mem_erase hk).symm .x .x]
    congr 1; rw [coeffC, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
    have hsub : p.ε k - p.ε j = -(p.ε j - p.ε k) := by ring
    have hr : (1 / 2 : ℝ) * (-1 * (4 * (p.fMinus j * p.fPlus k) * (p.fPlus k * p.fMinus k) /
        (p.ε j - p.ε k) ^ 2)) =
        (p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) *
          (2 * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j)) := by
      rw [hsub, div_neg, mul_neg, div_mul_div_comm, ← sq]; ring
    exact_mod_cast hr
  have h3 :
      ∑ k ∈ univ.erase j,
          (((1 / 2 : ℝ) : ℂ) * (Complex.I * (Complex.I *
            ((4 * (p.fPlus j * p.fMinus k) * (p.fPlus k * p.fMinus k) /
              (p.ε j - p.ε k) ^ 2 : ℝ) : ℂ)))) • (sys.S j .y * sys.S k .y) =
        ∑ k ∈ univ.erase j,
          ((coeffC p j k : ℂ) *
            ((2 * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j) : ℝ) : ℂ)) •
              (sys.S k .y * sys.S j .y) := by
    refine sum_congr rfl fun k hk => ?_
    rw [bath_comm_ne sys (ne_of_mem_erase hk).symm .y .y]
    congr 1; rw [coeffC, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
    have hsub : p.ε k - p.ε j = -(p.ε j - p.ε k) := by ring
    have hr : (1 / 2 : ℝ) * (-1 * (4 * (p.fPlus j * p.fMinus k) * (p.fPlus k * p.fMinus k) /
        (p.ε j - p.ε k) ^ 2)) =
        (p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) *
          (2 * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j)) := by
      rw [hsub, div_neg, mul_neg, div_mul_div_comm, ← sq]; ring
    exact_mod_cast hr
  rw [h1, h2, h3]
  abel

omit [Algebra ℂ A] in
private lemma sum_double_erase_symm_A (s : Finset (Fin L)) (f : Fin L → Fin L → A) :
    ∑ k ∈ s, ∑ l ∈ s.erase k, f k l = ∑ k ∈ s, ∑ l ∈ s.erase k, f l k := by
  have herase : ∀ (k : Fin L) (g : Fin L → A),
      ∑ l ∈ s.erase k, g l = ∑ l ∈ s, if l = k then 0 else g l := fun k g => by
    by_cases hk : k ∈ s
    · rw [← sum_erase_add s (fun l => if l = k then 0 else g l) hk]
      simp only [↓reduceIte, add_zero]
      refine sum_congr rfl fun l hl => by simp [ne_of_mem_erase hl]
    · rw [erase_eq_of_notMem hk]
      refine sum_congr rfl fun l hl => by
        have hlk : l ≠ k := fun h => hk (h ▸ hl)
        simp [hlk]
  simp_rw [herase]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · subst hkl; rfl
  · simp [hkl, Ne.symm hkl]

private lemma sum_double_erase_eq_half_A (s : Finset (Fin L)) (f : Fin L → Fin L → A) :
    ∑ k ∈ s, ∑ l ∈ s.erase k, f k l =
      ((1 / 2 : ℝ) : ℂ) • ∑ k ∈ s, ∑ l ∈ s.erase k, (f k l + f l k) := by
  have hsym := sum_double_erase_symm_A s f
  have h2 :
      ∑ k ∈ s, ∑ l ∈ s.erase k, (f k l + f l k) =
        (2 : ℂ) • ∑ k ∈ s, ∑ l ∈ s.erase k, f k l := by
    simp_rw [Finset.sum_add_distrib]
    rw [← hsym, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [h2, smul_smul]
  push_cast
  norm_num

private lemma sq_sum_bath_spin (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath)
    (j : Fin L) (a : SpinAxis) (f : Fin L → ℂ) :
    (∑ k ∈ univ.erase j, f k • sys.S k a) * (∑ l ∈ univ.erase j, f l • sys.S l a) =
      (∑ k ∈ univ.erase j, (f k * f k * ((1 / 4 : ℝ) : ℂ)) • (1 : A)) +
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          (f k * f l) • (sys.S k a * sys.S l a) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum, ← add_sum_erase (univ.erase j) _ hk]
  simp only [smul_mul_smul_comm, hBath.S_sq k a, smul_smul]

private lemma triple_ε_ne_zero {p : ModelParams L} (hp : p.WellFormed)
    {j k l : Fin L} (hk : k ∈ univ.erase j) (hl : l ∈ (univ.erase j).erase k) :
    k ≠ l ∧ p.ε j - p.ε k ≠ 0 ∧ p.ε j - p.ε l ≠ 0 ∧ p.ε k - p.ε l ≠ 0 := by
  have hkl : k ≠ l := (ne_of_mem_erase hl).symm
  exact ⟨hkl,
    sub_ne_zero.mpr (hp.ε_injective.ne (ne_of_mem_erase hk).symm),
    sub_ne_zero.mpr (hp.ε_injective.ne (ne_of_mem_erase (mem_of_mem_erase hl)).symm),
    sub_ne_zero.mpr (hp.ε_injective.ne hkl)⟩

private lemma quarter_opX_sq (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    ((1 / 4 : ℝ) : ℂ) • (opX sys p j * opX sys p j) =
      (((p.γ ^ 2 / p.fPlus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A)) +
        (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) •
          (((2 * p.γ / p.fPlus k : ℝ) : ℂ) • sys.S k .x)) +
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .x * sys.S l .x) := by
  rw [opX, add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, sq_sum_bath_spin sys hBath j .x]
  have htwo : ∀ (c : ℂ) (x : A), c • x + c • x = (2 : ℂ) • (c • x) := fun c x => by
    rw [← add_smul, ← mul_smul]; ring_nf
  have h1 :
      ((1 / 4 : ℝ) : ℂ) •
          ((((2 * p.γ / p.fPlus j : ℝ) : ℂ) * ((2 * p.γ / p.fPlus j : ℝ) : ℂ)) • (1 : A) +
            ∑ k ∈ univ.erase j,
              (((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((1 / 4 : ℝ) : ℂ)) • (1 : A)) =
        (((p.γ ^ 2 / p.fPlus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A)) := by
    rw [smul_add, smul_smul, Finset.smul_sum, Finset.mul_sum]
    push_cast
    rw [add_smul, Finset.sum_smul]
    congr 1
    · congr 1; ring
    · refine sum_congr rfl fun k _ => ?_
      rw [smul_smul]; congr 1; ring
  have h2 :
      ((1 / 4 : ℝ) : ℂ) •
          ((2 : ℂ) • (((2 * p.γ / p.fPlus j : ℝ) : ℂ) •
            ∑ k ∈ univ.erase j,
              ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • sys.S k .x)) =
        ∑ k ∈ univ.erase j,
          (coeffC p j k : ℂ) • (((2 * p.γ / p.fPlus k : ℝ) : ℂ) • sys.S k .x) := by
    simp only [Finset.smul_sum, smul_smul]
    refine sum_congr rfl fun k _ => ?_
    have hfpj := p.fPlus_ne_zero (hp := hp) j
    have hfpk := p.fPlus_ne_zero (hp := hp) k
    congr 1; rw [coeffC]
    have hreal : (1 / 4 : ℝ) * (2 * ((2 * p.γ / p.fPlus j) *
        (2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)))) =
        (p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) * (2 * p.γ / p.fPlus k) := by
      field_simp; ring
    exact_mod_cast hreal
  have h3 :
      ((1 / 4 : ℝ) : ℂ) •
          (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
            (((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
              ((2 * (p.fPlus j * p.fMinus l) / (p.ε j - p.ε l) : ℝ) : ℂ)) •
              (sys.S k .x * sys.S l .x)) =
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .x * sys.S l .x) := by
    rw [sum_double_erase_eq_half_A (univ.erase j) (fun k l =>
      ((coeffC p j k * (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
        (sys.S k .x * sys.S l .x))]
    simp only [Finset.smul_sum]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    obtain ⟨hkl, hjk, hjl, hkle⟩ := triple_ε_ne_zero hp hk hl
    rw [bath_comm_ne sys hkl.symm .x .x, ← add_smul, smul_smul, smul_smul]
    congr 1; rw [coeffC, coeffC]
    have hlk : p.ε l - p.ε k = -(p.ε k - p.ε l) := by ring
    have hfj := p.fPlus_sq (hp := hp) j
    have hfk := p.fPlus_sq (hp := hp) k
    have hfl := p.fPlus_sq (hp := hp) l
    have hreal :
        (1 / 4 : ℝ) * ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) *
            (2 * (p.fPlus j * p.fMinus l) / (p.ε j - p.ε l))) =
          (1 / 2 : ℝ) * ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) *
              (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l)) +
            (p.fPlus l * p.fMinus l / (p.ε j - p.ε l)) *
              (2 * (p.fPlus l * p.fMinus k) / (p.ε l - p.ε k))) := by
      rw [hlk]; field_simp
      linear_combination
        (4 * p.fMinus k * p.fMinus l * (p.ε k - p.ε l)) * hfj -
        (4 * p.fMinus k * p.fMinus l * (p.ε j - p.ε l)) * hfk +
        (4 * p.fMinus k * p.fMinus l * (p.ε j - p.ε k)) * hfl
    exact_mod_cast hreal
  calc _ = ((1 / 4 : ℝ) : ℂ) •
          ((((2 * p.γ / p.fPlus j : ℝ) : ℂ) * ((2 * p.γ / p.fPlus j : ℝ) : ℂ)) • (1 : A) +
            ∑ k ∈ univ.erase j,
              (((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((1 / 4 : ℝ) : ℂ)) • (1 : A)) +
          ((1 / 4 : ℝ) : ℂ) •
            ((2 : ℂ) • (((2 * p.γ / p.fPlus j : ℝ) : ℂ) •
              ∑ k ∈ univ.erase j,
                ((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • sys.S k .x)) +
          ((1 / 4 : ℝ) : ℂ) •
            (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
              (((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((2 * (p.fPlus j * p.fMinus l) / (p.ε j - p.ε l) : ℝ) : ℂ)) •
                (sys.S k .x * sys.S l .x)) := by
          rw [← htwo]; simp only [smul_add]; abel
    _ = _ := by rw [h1, h2, h3]

private lemma quarter_opY_sq (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    ((1 / 4 : ℝ) : ℂ) • (opY sys p j * opY sys p j) =
      (((p.«λ» ^ 2 / p.fMinus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A)) +
        (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) •
          (((2 * p.«λ» / p.fMinus k : ℝ) : ℂ) • sys.S k .y)) +
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .y * sys.S l .y) := by
  rw [opY, add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, sq_sum_bath_spin sys hBath j .y]
  have htwo : ∀ (c : ℂ) (x : A), c • x + c • x = (2 : ℂ) • (c • x) := fun c x => by
    rw [← add_smul, ← mul_smul]; ring_nf
  have h1 :
      ((1 / 4 : ℝ) : ℂ) •
          ((((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) * ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ)) • (1 : A) +
            ∑ k ∈ univ.erase j,
              (((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((1 / 4 : ℝ) : ℂ)) • (1 : A)) =
        (((p.«λ» ^ 2 / p.fMinus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A)) := by
    rw [smul_add, smul_smul, Finset.smul_sum, Finset.mul_sum]
    push_cast
    rw [add_smul, Finset.sum_smul]
    congr 1
    · congr 1; ring
    · refine sum_congr rfl fun k _ => ?_
      rw [smul_smul]; congr 1; ring
  have h2 :
      ((1 / 4 : ℝ) : ℂ) •
          ((2 : ℂ) • (((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) •
            ∑ k ∈ univ.erase j,
              ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • sys.S k .y)) =
        ∑ k ∈ univ.erase j,
          (coeffC p j k : ℂ) • (((2 * p.«λ» / p.fMinus k : ℝ) : ℂ) • sys.S k .y) := by
    simp only [Finset.smul_sum, smul_smul]
    refine sum_congr rfl fun k _ => ?_
    have hfmj := p.fMinus_ne_zero (hp := hp) j
    have hfmk := p.fMinus_ne_zero (hp := hp) k
    congr 1; rw [coeffC]
    have hreal : (1 / 4 : ℝ) * (2 * ((2 * p.«λ» / p.fMinus j) *
        (2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)))) =
        (p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) * (2 * p.«λ» / p.fMinus k) := by
      field_simp; ring
    exact_mod_cast hreal
  have h3 :
      ((1 / 4 : ℝ) : ℂ) •
          (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
            (((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
              ((2 * (p.fMinus j * p.fPlus l) / (p.ε j - p.ε l) : ℝ) : ℂ)) •
              (sys.S k .y * sys.S l .y)) =
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .y * sys.S l .y) := by
    rw [sum_double_erase_eq_half_A (univ.erase j) (fun k l =>
      ((coeffC p j k * (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
        (sys.S k .y * sys.S l .y))]
    simp only [Finset.smul_sum]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    obtain ⟨hkl, hjk, hjl, hkle⟩ := triple_ε_ne_zero hp hk hl
    rw [bath_comm_ne sys hkl.symm .y .y, ← add_smul, smul_smul, smul_smul]
    congr 1; rw [coeffC, coeffC]
    have hlk : p.ε l - p.ε k = -(p.ε k - p.ε l) := by ring
    have hfj := p.fMinus_sq (hp := hp) j
    have hfk := p.fMinus_sq (hp := hp) k
    have hfl := p.fMinus_sq (hp := hp) l
    have hreal :
        (1 / 4 : ℝ) * ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) *
            (2 * (p.fMinus j * p.fPlus l) / (p.ε j - p.ε l))) =
          (1 / 2 : ℝ) * ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) *
              (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l)) +
            (p.fPlus l * p.fMinus l / (p.ε j - p.ε l)) *
              (2 * (p.fMinus l * p.fPlus k) / (p.ε l - p.ε k))) := by
      rw [hlk]; field_simp
      linear_combination
        (4 * p.fPlus k * p.fPlus l * (p.ε k - p.ε l)) * hfj -
        (4 * p.fPlus k * p.fPlus l * (p.ε j - p.ε l)) * hfk +
        (4 * p.fPlus k * p.fPlus l * (p.ε j - p.ε k)) * hfl
    exact_mod_cast hreal
  calc _ = ((1 / 4 : ℝ) : ℂ) •
          ((((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) * ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ)) • (1 : A) +
            ∑ k ∈ univ.erase j,
              (((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((1 / 4 : ℝ) : ℂ)) • (1 : A)) +
          ((1 / 4 : ℝ) : ℂ) •
            ((2 : ℂ) • (((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) •
              ∑ k ∈ univ.erase j,
                ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • sys.S k .y)) +
          ((1 / 4 : ℝ) : ℂ) •
            (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
              (((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((2 * (p.fMinus j * p.fPlus l) / (p.ε j - p.ε l) : ℝ) : ℂ)) •
                (sys.S k .y * sys.S l .y)) := by
          rw [← htwo]; simp only [smul_add]; abel
    _ = _ := by rw [h1, h2, h3]

private lemma quarter_opZ_sq (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    ((1 / 4 : ℝ) : ℂ) • (opZ sys p j * opZ sys p j) =
      ((((1 / 4 : ℝ) +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j, (coeffC p j k) ^ 2 : ℝ) : ℂ) • (1 : A)) +
        (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • (-((2 : ℂ) • (sys.S0 .z * sys.S k .z)))) +
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .z * sys.S l .z) := by
  have hS0 : ∀ k, sys.S k .z * sys.S0 .z = sys.S0 .z * sys.S k .z := fun k =>
    (S0_mul_S sys .z .z k).symm
  have hZsq : (-((2 : ℂ) • sys.S0 .z)) * (-((2 : ℂ) • sys.S0 .z)) = 1 := by
    rw [neg_mul_neg, smul_mul_smul_comm, sys.S0_sq .z, smul_smul]; push_cast; norm_num
  have hcross :
      (-((2 : ℂ) • sys.S0 .z)) *
          (∑ k ∈ univ.erase j, ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
            sys.S k .z) +
        (∑ k ∈ univ.erase j, ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
            sys.S k .z) * (-((2 : ℂ) • sys.S0 .z)) =
      ∑ k ∈ univ.erase j,
        (-((4 : ℂ) * ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ))) •
          (sys.S0 .z * sys.S k .z) := by
    rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, hS0, smul_smul, ← neg_smul, ← add_smul]
    congr 1; ring
  rw [opZ, add_mul, mul_add, mul_add, hZsq, sq_sum_bath_spin sys hBath j .z]
  have h1 :
      ((1 / 4 : ℝ) : ℂ) •
          ((1 : A) + ∑ k ∈ univ.erase j,
            (((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
              ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
              ((1 / 4 : ℝ) : ℂ)) • (1 : A)) =
        ((((1 / 4 : ℝ) +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j, (coeffC p j k) ^ 2 : ℝ) : ℂ) • (1 : A)) := by
    rw [smul_add, Finset.smul_sum, Finset.mul_sum]
    push_cast
    rw [add_smul, Finset.sum_smul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [smul_smul]; congr 1; rw [coeffC]; push_cast; ring
  have h2 :
      ((1 / 4 : ℝ) : ℂ) •
          (∑ k ∈ univ.erase j,
            (-((4 : ℂ) * ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ))) •
              (sys.S0 .z * sys.S k .z)) =
        ∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • (-((2 : ℂ) • (sys.S0 .z * sys.S k .z))) := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_neg, smul_smul, smul_smul, ← neg_smul]
    congr 1; rw [coeffC]; push_cast; ring
  have h3 :
      ((1 / 4 : ℝ) : ℂ) •
          (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
            (((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
              ((2 * (p.fPlus l * p.fMinus l) / (p.ε j - p.ε l) : ℝ) : ℂ)) •
              (sys.S k .z * sys.S l .z)) =
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .z * sys.S l .z) := by
    rw [sum_double_erase_eq_half_A (univ.erase j) (fun k l =>
      ((coeffC p j k * (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
        (sys.S k .z * sys.S l .z))]
    simp only [Finset.smul_sum]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    obtain ⟨hkl, hjk, hjl, hkle⟩ := triple_ε_ne_zero hp hk hl
    rw [bath_comm_ne sys hkl.symm .z .z, ← add_smul, smul_smul, smul_smul]
    congr 1; rw [coeffC, coeffC]
    have hlk : p.ε l - p.ε k = -(p.ε k - p.ε l) := by ring
    have hreal :
        (1 / 4 : ℝ) * ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k)) *
            (2 * (p.fPlus l * p.fMinus l) / (p.ε j - p.ε l))) =
          (1 / 2 : ℝ) * ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) *
              (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l)) +
            (p.fPlus l * p.fMinus l / (p.ε j - p.ε l)) *
              (2 * (p.fPlus k * p.fMinus k) / (p.ε l - p.ε k))) := by
      rw [hlk]; field_simp; ring
    exact_mod_cast hreal
  calc _ = ((1 / 4 : ℝ) : ℂ) •
          ((1 : A) + ∑ k ∈ univ.erase j,
            (((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
              ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
              ((1 / 4 : ℝ) : ℂ)) • (1 : A)) +
          ((1 / 4 : ℝ) : ℂ) •
            (∑ k ∈ univ.erase j,
              (-((4 : ℂ) * ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ))) •
                (sys.S0 .z * sys.S k .z)) +
          ((1 / 4 : ℝ) : ℂ) •
            (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
              (((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) *
                ((2 * (p.fPlus l * p.fMinus l) / (p.ε j - p.ε l) : ℝ) : ℂ)) •
                (sys.S k .z * sys.S l .z)) := by
          rw [← hcross]; simp only [smul_add]; abel
    _ = _ := by rw [h1, h2, h3]

private lemma scalar_shift_identity (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
        ((p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2 +
          (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2 + (coeffC p j k) ^ 2) =
      (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
          ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) ^ 2 +
        (1 / 4 : ℝ) * shiftD p j ^ 2 -
        (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k := by
  have hsq : shiftD p j ^ 2 =
      (∑ k ∈ univ.erase j, coeffC p j k ^ 2) +
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k, coeffC p j k * coeffC p j l :=
    sq_sum_eq_sum_sq_add_sum_erase (univ.erase j) (coeffC p j)
  have hsplit :
      ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k =
        (∑ k ∈ univ.erase j, coeffC p j k * coeffC p k j) +
          ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k, coeffC p j k * coeffC p k l := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [shiftD, sum_univ_erase_eq_add_erase_erase hk, mul_add, mul_sum]
  have hoff :
      (1 / 4 : ℝ) * (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          coeffC p j k * coeffC p j l) -
        (1 / 2 : ℝ) * (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          coeffC p j k * coeffC p k l) = 0 := by
    rw [sum_erase_eq_half_sum_add (univ.erase j) (fun k l => coeffC p j k * coeffC p k l)]
    have hmatch :
        ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k, coeffC p j k * coeffC p j l =
          ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
            (coeffC p j k * coeffC p k l + coeffC p j l * coeffC p l k) := by
      refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
      obtain ⟨_, hjk, hjl, hkle⟩ := triple_ε_ne_zero hp hk hl
      rw [coeffC, coeffC, coeffC, coeffC]
      have hlk : p.ε l - p.ε k = -(p.ε k - p.ε l) := by ring
      rw [hlk]; field_simp; ring
    rw [hmatch]; ring
  have hdiag :
      (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
          ((p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2 +
            (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2 + (coeffC p j k) ^ 2) =
        (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) ^ 2 +
          (1 / 4 : ℝ) * (∑ k ∈ univ.erase j, coeffC p j k ^ 2) -
          (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * coeffC p k j := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hjk : p.ε j - p.ε k ≠ 0 :=
      sub_ne_zero.mpr (hp.ε_injective.ne (ne_of_mem_erase hk).symm)
    rw [coeffC, coeffC]
    have hkj : p.ε k - p.ε j = -(p.ε j - p.ε k) := by ring
    rw [hkj]; field_simp; ring
  linarith

private lemma sum_coeffC_mul_opW (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    ∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • opW sys p k =
      (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) •
          (((2 * p.γ / p.fPlus k : ℝ) : ℂ) • sys.S k .x)) +
        (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) •
          (((2 * p.«λ» / p.fMinus k : ℝ) : ℂ) • sys.S k .y)) +
        (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • (-((2 : ℂ) • (sys.S0 .z * sys.S k .z)))) +
        (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) •
          (((2 * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
              (sys.S k .x * sys.S j .x) +
           ((2 * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
              (sys.S k .y * sys.S j .y) +
           ((2 * (p.fPlus j * p.fMinus j) / (p.ε k - p.ε j) : ℝ) : ℂ) •
              (sys.S k .z * sys.S j .z))) +
        (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .x * sys.S l .x)) +
        (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .y * sys.S l .y)) +
        (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
          ((coeffC p j k * (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l)) : ℝ) : ℂ) •
            (sys.S k .z * sys.S l .z)) := by
  have hsplit : ∀ (k : Fin L) (hk : k ∈ univ.erase j) (g : Fin L → A),
      ∑ l ∈ univ.erase k, g l = g j + ∑ l ∈ (univ.erase j).erase k, g l := fun k hk g => by
    have hjk : j ≠ k := (ne_of_mem_erase hk).symm
    have hj_mem : j ∈ univ.erase k := mem_erase.mpr ⟨hjk, mem_univ j⟩
    rw [← add_sum_erase (univ.erase k) g hj_mem, erase_right_comm]
  simp only [← Finset.sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [opW, opX, opY, opZ, hsplit k hk, hsplit k hk, hsplit k hk]
  simp only [mul_add, mul_neg, mul_smul_comm, mul_one, Finset.mul_sum, Finset.smul_sum,
    smul_add, smul_neg, smul_smul, S0_mul_S sys .z .z k]
  push_cast
  abel

/-- **Operator quadratic identity for the modified conserved operators $\tilde{Q}_j$ in a spin-$1/2$
bath** (Section 4, Eq. (9), lines 198–206 of `draft_v3.tex`):
$$\tilde{Q}_j^2 = \left(\frac{1}{4} + \frac{\gamma^2}{(f_j^+)^2} + \frac{\lambda^2}{(f_j^-)^2}
+ \frac{1}{4}\sum_{k\ne j}\left(\frac{f_j^+ f_k^- - f_j^- f_k^+}{\epsilon_j - \epsilon_k}\right)^2
\right)I - \sum_{k\ne j} f_k^+ f_k^- \frac{\tilde{Q}_j - \tilde{Q}_k}{\epsilon_j - \epsilon_k}.$$ -/
theorem modifiedConservedQ_sq_of_isSpinHalfBath
    (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath)
    (p : ModelParams L) (hp : p.WellFormed) (j : Fin L) :
    modifiedConservedQ sys p j * modifiedConservedQ sys p j =
      (((1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) /
              (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A) -
        ∑ k ∈ univ.erase j,
          ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (modifiedConservedQ sys p j - modifiedConservedQ sys p k) := by
  have hWsq : opW sys p j * opW sys p j =
      (((1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) /
              (p.ε j - p.ε k)) ^ 2 +
          (1 / 4 : ℝ) * shiftD p j ^ 2 -
          (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A) +
        ∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • opW sys p k := by
    rw [opW, spin_dot_sq sys hBath j _ _ _ (opX_comm_S sys p j) (opY_comm_S sys p j)
      (opZ_comm_S sys p j), smul_add, smul_add,
      quarter_opX_sq sys hBath p hp j, quarter_opY_sq sys hBath p hp j,
      quarter_opZ_sq sys hBath p hp j, op_comm_terms sys p j, sum_coeffC_mul_opW sys p j]
    have hscalar := scalar_shift_identity p hp j
    have hsum3 :
        ∑ k ∈ univ.erase j,
            ((p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2 +
              (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2 + (coeffC p j k) ^ 2) =
          (∑ k ∈ univ.erase j, (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2) +
            (∑ k ∈ univ.erase j, (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2) +
            ∑ k ∈ univ.erase j, (coeffC p j k) ^ 2 := by
      simp only [Finset.sum_add_distrib]
    have hI :
        (((p.γ ^ 2 / p.fPlus j ^ 2 +
            (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
              (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A)) +
          (((p.«λ» ^ 2 / p.fMinus j ^ 2 +
            (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
              (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A)) +
          ((((1 / 4 : ℝ) +
            (1 / 4 : ℝ) * ∑ k ∈ univ.erase j, (coeffC p j k) ^ 2 : ℝ) : ℂ) • (1 : A)) =
        (((1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) /
              (p.ε j - p.ε k)) ^ 2 +
          (1 / 4 : ℝ) * shiftD p j ^ 2 -
          (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A) := by
      rw [← add_smul, ← add_smul]
      congr 1
      have hreal :
          (p.γ ^ 2 / p.fPlus j ^ 2 +
              (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
                (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) ^ 2) +
            (p.«λ» ^ 2 / p.fMinus j ^ 2 +
              (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
                (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) ^ 2) +
            ((1 / 4 : ℝ) + (1 / 4 : ℝ) * ∑ k ∈ univ.erase j, (coeffC p j k) ^ 2) =
          (1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
            (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
              ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) ^ 2 +
            (1 / 4 : ℝ) * shiftD p j ^ 2 -
            (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k := by
        rw [hsum3] at hscalar
        linarith
      exact_mod_cast hreal
    rw [← hI]
    abel
  have hLHS :
      modifiedConservedQ sys p j * modifiedConservedQ sys p j =
        opW sys p j * opW sys p j - (shiftD p j : ℂ) • opW sys p j +
          (((1 / 4 : ℝ) * shiftD p j ^ 2 : ℝ) : ℂ) • (1 : A) := by
    rw [modifiedConservedQ_eq_opW_sub_shiftD sys hBath p j]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul]
    have h2 :
        (((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) • opW sys p j +
          (((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) • opW sys p j =
        (shiftD p j : ℂ) • opW sys p j := by
      rw [← add_smul]; congr 1; push_cast; ring
    have hsq :
        (((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) * (((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) =
          (((1 / 4 : ℝ) * shiftD p j ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsq]
    calc _ = opW sys p j * opW sys p j -
            ((((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) • opW sys p j +
              (((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) • opW sys p j) +
            (((1 / 4 : ℝ) * shiftD p j ^ 2 : ℝ) : ℂ) • (1 : A) := by abel
      _ = _ := by rw [h2]
  have hRHS_sum :
      ∑ k ∈ univ.erase j,
          ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (modifiedConservedQ sys p j - modifiedConservedQ sys p k) =
        (shiftD p j : ℂ) • opW sys p j -
          (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • opW sys p k) -
          (((1 / 2 : ℝ) * shiftD p j ^ 2 -
            (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A) := by
    have hterm :
        ∑ k ∈ univ.erase j,
            ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (modifiedConservedQ sys p j - modifiedConservedQ sys p k) =
          (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • opW sys p j) -
            (∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • opW sys p k) -
            (∑ k ∈ univ.erase j,
              (((1 / 2 : ℝ) * coeffC p j k * shiftD p j : ℝ) : ℂ) • (1 : A)) +
            (∑ k ∈ univ.erase j,
              (((1 / 2 : ℝ) * coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [modifiedConservedQ_eq_opW_sub_shiftD sys hBath p j,
        modifiedConservedQ_eq_opW_sub_shiftD sys hBath p k, coeffC]
      simp only [smul_sub, smul_smul]
      have h1 :
          ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) *
              (((1 / 2 : ℝ) * shiftD p j : ℝ) : ℂ) =
            (((1 / 2 : ℝ) * (p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) * shiftD p j : ℝ) : ℂ) := by
        push_cast; ring
      have h2 :
          ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) *
              (((1 / 2 : ℝ) * shiftD p k : ℝ) : ℂ) =
            (((1 / 2 : ℝ) * (p.fPlus k * p.fMinus k / (p.ε j - p.ε k)) * shiftD p k : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2]
      abel
    have hD1 : ∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • opW sys p j =
        (shiftD p j : ℂ) • opW sys p j := by
      rw [← Finset.sum_smul, shiftD]; push_cast; rfl
    have hD2 :
        (∑ k ∈ univ.erase j, (((1 / 2 : ℝ) * coeffC p j k * shiftD p j : ℝ) : ℂ) • (1 : A)) =
          (((1 / 2 : ℝ) * shiftD p j ^ 2 : ℝ) : ℂ) • (1 : A) := by
      rw [← Finset.sum_smul]
      congr 1
      have hreal : ∑ k ∈ univ.erase j, (1 / 2 : ℝ) * coeffC p j k * shiftD p j =
          (1 / 2 : ℝ) * shiftD p j ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← shiftD]; ring
      exact_mod_cast hreal
    have hD3 :
        (∑ k ∈ univ.erase j, (((1 / 2 : ℝ) * coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A)) =
          (((1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A) := by
      rw [← Finset.sum_smul]
      congr 1
      have hreal : ∑ k ∈ univ.erase j, (1 / 2 : ℝ) * coeffC p j k * shiftD p k =
          (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun k _ => by ring
      exact_mod_cast hreal
    rw [hterm, hD1, hD2, hD3]
    push_cast
    rw [sub_smul]
    abel
  rw [hLHS, hWsq, hRHS_sum]
  have h1comb :
      (((1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) /
              (p.ε j - p.ε k)) ^ 2 +
          (1 / 4 : ℝ) * shiftD p j ^ 2 -
          (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A) +
        (((1 / 4 : ℝ) * shiftD p j ^ 2 : ℝ) : ℂ) • (1 : A) =
      (((1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
          (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
            ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) /
              (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A) +
        (((1 / 2 : ℝ) * shiftD p j ^ 2 -
          (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A) := by
    rw [← add_smul, ← add_smul]
    congr 1
    push_cast
    ring
  calc _ = ((((1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
            (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
              ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) /
                (p.ε j - p.ε k)) ^ 2 +
            (1 / 4 : ℝ) * shiftD p j ^ 2 -
            (1 / 2 : ℝ) * ∑ k ∈ univ.erase j, coeffC p j k * shiftD p k : ℝ) : ℂ) • (1 : A) +
          (((1 / 4 : ℝ) * shiftD p j ^ 2 : ℝ) : ℂ) • (1 : A)) +
          ((∑ k ∈ univ.erase j, (coeffC p j k : ℂ) • opW sys p k) -
            (shiftD p j : ℂ) • opW sys p j) := by abel
    _ = _ := by rw [h1comb]; abel

/-- **Simultaneous-eigenstate derivation of the quadratic eigenvalue relations (Eq. (9))**:
for any nonzero simultaneous eigenstate $\psi \in V$ of the modified conserved operators
$\tilde{Q}_j$ in a spin-$1/2$ bath with complex eigenvalues $\{\tilde{q}_j\} \subset \mathbb{C}$,
the eigenvalues necessarily satisfy `QuadraticEigenvalueRelation p q` (Section 4, lines 198–206
of `draft_v3.tex`). -/
theorem quadraticEigenvalueRelation_of_modifiedConservedQ_eigenstate
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    (sys : CentralSpinSystem L A) (hBath : sys.IsSpinHalfBath)
    (p : ModelParams L) (hp : p.WellFormed)
    (q : Fin L → ℂ) (ψ : V) (hψ_ne : ψ ≠ 0)
    (hψ : ∀ j : Fin L, modifiedConservedQ sys p j • ψ = q j • ψ) :
    QuadraticEigenvalueRelation p q := by
  rw [quadraticEigenvalueRelation_iff]
  intro j
  have hop := congrArg (fun op : A => op • ψ)
    (modifiedConservedQ_sq_of_isSpinHalfBath sys hBath p hp j)
  have hLHS : (modifiedConservedQ sys p j * modifiedConservedQ sys p j) • ψ =
      (q j ^ 2) • ψ := by
    rw [mul_smul, hψ j, smul_comm_of_tower, hψ j, smul_smul, sq]
  have hRHS :
      ((((1 / 4 : ℝ) + p.γ ^ 2 / p.fPlus j ^ 2 + p.«λ» ^ 2 / p.fMinus j ^ 2 +
            (1 / 4 : ℝ) * ∑ k ∈ univ.erase j,
              ((p.fPlus j * p.fMinus k - p.fMinus j * p.fPlus k) /
                (p.ε j - p.ε k)) ^ 2 : ℝ) : ℂ) • (1 : A) -
          ∑ k ∈ univ.erase j,
            ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (modifiedConservedQ sys p j - modifiedConservedQ sys p k)) • ψ =
        (quadraticRelationRHS p q j) • ψ := by
    rw [sub_smul, smul_assoc, one_smul, Finset.sum_smul]
    have hsum :
        ∑ k ∈ univ.erase j,
            (((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (modifiedConservedQ sys p j - modifiedConservedQ sys p k)) • ψ =
          (∑ k ∈ univ.erase j,
            (p.fPlus k : ℂ) * (p.fMinus k : ℂ) *
              ((q j - q k) / ((p.ε j : ℂ) - (p.ε k : ℂ)))) • ψ := by
      rw [Finset.sum_smul]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_assoc, sub_smul, hψ j, hψ k, ← sub_smul, smul_smul]
      congr 1; push_cast; ring
    rw [hsum, ← sub_smul, quadraticRelationRHS_def]
    congr 1; push_cast; ring
  rw [hLHS, hRHS] at hop
  have hsub : (q j ^ 2 - quadraticRelationRHS p q j) • ψ = 0 := by
    rw [sub_smul, hop, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hψ_ne)

/-! ## Section 4.2: Concrete Joint Non-Vacuity Witness on `QubitSpace 3` ($L = 2$) -/

/-- **Joint non-vacuity witness** for the full anisotropic $XY$ central spin Bethe Ansatz pipeline
on `QuantumInformation.QubitSpace 3` ($L = 2$, $\gamma = \sqrt{313/16}$, $\lambda = \sqrt{77/16}$,
$\mu = 1$, $\beta = 1$, $\epsilon = (2, 4)$, complex-conjugate Bethe roots
$v = (4 + 2i, 4 - 2i)$, bright-state parameter $\alpha_+ = 2$): `p.WellFormed`, `IsSpinHalfBath`,
injectivity of $\epsilon$ and $v$, non-empty off-diagonal bath sums/products, distinctness of
$v_m$ from $\epsilon_j$ and $\pm\beta$, `QuadraticEigenvalueRelation`, `BetheAnsatzEquation`,
`SummedBetheEquation`, and exact $E^2 = 359 / 8$ all hold jointly. -/
theorem exists_qubit_bethe_witness :
    let p : ModelParams 2 :=
      ⟨Real.sqrt (313 / 16), Real.sqrt (77 / 16), 1, 1, ![2, 4]⟩
    let v : Fin 2 → ℂ := ![4 + 2 * Complex.I, 4 - 2 * Complex.I]
    let α : ℂ := (alphaParam 2 true : ℂ)
    p.WellFormed ∧ p.β ≠ 0 ∧ (qubitCentralSpinSystem 2).IsSpinHalfBath ∧
      Function.Injective v ∧ (∀ j m : Fin 2, (p.ε j : ℂ) ≠ v m) ∧
      (∀ l : Fin 2, v l ≠ (p.β : ℂ) ∧ v l ≠ -(p.β : ℂ)) ∧
      QuadraticEigenvalueRelation p (paramEigenvalue p α v) ∧
      BetheAnsatzEquation p α v ∧
      SummedBetheEquation p α v ∧
      energySqFormula p α v = (359 / 8 : ℂ) := by
  dsimp only
  let p : ModelParams 2 :=
    ⟨Real.sqrt (313 / 16), Real.sqrt (77 / 16), 1, 1, ![2, 4]⟩
  let v : Fin 2 → ℂ := ![4 + 2 * Complex.I, 4 - 2 * Complex.I]
  let α : ℂ := (alphaParam 2 true : ℂ)
  have hp : p.WellFormed := by
    refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_⟩
    · fin_cases j <;> simp [p]
    · fin_cases j <;> simp [p] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have hβ : p.β ≠ 0 := by simp [p]
  have hv : Function.Injective v := by
    intro i j hij
    have him := congrArg Complex.im hij
    fin_cases i <;> fin_cases j <;> simp [v] at him ⊢ <;> norm_num at him
  have hεv : ∀ j m : Fin 2, (p.ε j : ℂ) ≠ v m := by
    intro j m h
    have him := congrArg Complex.im h
    fin_cases j <;> fin_cases m <;> simp [p, v] at him
  have hvβ : ∀ l : Fin 2, v l ≠ (p.β : ℂ) ∧ v l ≠ -(p.β : ℂ) := by
    intro l
    constructor <;> intro h <;> have him := congrArg Complex.im h <;>
      fin_cases l <;> simp [p, v] at him
  have hγsq : (p.γ : ℂ) ^ 2 = (313 / 16 : ℂ) := by
    have hreal : p.γ ^ 2 = 313 / 16 := Real.sq_sqrt (by norm_num)
    simpa using congrArg Complex.ofReal hreal
  have hlamSq : (p.«λ» : ℂ) ^ 2 = (77 / 16 : ℂ) := by
    have hreal : p.«λ» ^ 2 = 77 / 16 := Real.sq_sqrt (by norm_num)
    simpa using congrArg Complex.ofReal hreal
  have hα : α = 2 := by
    dsimp [α]; rw [alphaParam_true, alphaPlus_def]; push_cast; norm_num
  have hS : ∀ j : Fin 2, betheRatS p α v (p.ε j : ℂ) = 0 := by
    intro j
    rw [betheRatS_def, hα, hγsq, hlamSq]
    have herase0 : (univ.erase (0 : Fin 2)) = {1} := by decide
    have herase1 : (univ.erase (1 : Fin 2)) = {0} := by decide
    fin_cases j <;>
    · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, p, v, herase0, herase1, Finset.sum_singleton]
      norm_num [Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply, sq]
  have hQuad : QuadraticEigenvalueRelation p (paramEigenvalue p α v) :=
    (quadraticEigenvalueRelation_paramEigenvalue_iff p hp true v hv hεv).mpr hS
  have hQS : bethePolyQS p α v = betheLinearF p α v * bethePolyP p.ε := by
    refine bethePolyQS_eq_betheLinearF_mul_bethePolyP p hp hβ α v fun j => ?_
    rw [eval_bethePolyQS_eq_mul_betheRatS p α v (p.ε j : ℂ) (hεv j), hS j, mul_zero]
  have hBAE : BetheAnsatzEquation p α v :=
    betheAnsatzEquation_of_bethePolyQS_eq p hp α v hQS hv hvβ hεv
  have hSum : SummedBetheEquation p α v :=
    summedBetheEquation_of_betheAnsatzEquation p hp α v hv hvβ hεv hBAE
  have hE : energySqFormula p α v = (359 / 8 : ℂ) := by
    rw [energySqFormula_def, hα, eval_bethePolyQ, eval_bethePolyP]
    simp only [hγsq, hlamSq, Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, p, v]
    norm_num [Complex.ext_iff, Complex.div_re, Complex.div_im]
  exact ⟨hp, hβ, qubitCentralSpinSystem_isSpinHalfBath 2, hv, hεv, hvβ, hQuad, hBAE, hSum, hE⟩

end Papers.arxiv_2303_17837
