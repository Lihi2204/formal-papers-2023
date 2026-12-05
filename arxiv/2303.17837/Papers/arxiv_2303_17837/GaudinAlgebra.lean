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

public import Papers.arxiv_2303_17837.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

/-!
# Generalized Gaudin Operator Algebra and Mutual Commutativity

This module formalizes the scalar partial-fraction identities for $f_j^\pm$ and the mutual
commutativity $[Q_j^\pm, Q_k^\pm] = 0$ of the generalized Gaudin operators from Section 3 of
W. J. P. van Tonder and J. Links, *"Supersymmetry and integrability for a class of $XY$ central
spin models"*, `arXiv:2303.17837v1`:

1. **Scalar partial-fraction identities for $f_j^\pm$** (Section 3, lines 163–168):
   `f_identity_first_upper`, `f_identity_first_lower`, `f_identity_second_upper`, and
   `f_identity_second_lower`.
2. **Two-site and three-site commutator cancellations** for the generalized Gaudin operators
   $Q_j^\pm$ across arbitrary bath spin representations.
3. **Mutual commutativity $[Q_j^\pm, Q_k^\pm] = 0$** (Section 3, Eq. (5) and line 172):
   `comm_gaudinBathCore`, `comm_gaudinPlus`, and `comm_gaudinMinus`.
-/

public section

namespace Papers.arxiv_2303_17837

open Complex BigOperators Finset

variable {L : ℕ} {A : Type*} [Ring A]

/-! ## Section 3.1: Scalar Partial-Fraction Identities for $f_j^\pm$ -/

private theorem sub_ε_ne_zero {p : ModelParams L} (hp : p.WellFormed) {i j : Fin L}
    (hij : i ≠ j) : p.ε i - p.ε j ≠ 0 :=
  sub_ne_zero.mpr (hp.ε_injective.ne hij)

private theorem fPlus_sq_sub_fPlus_sq {p : ModelParams L} (hp : p.WellFormed) (j k : Fin L) :
    p.fPlus j * p.fPlus j - p.fPlus k * p.fPlus k = p.ε j - p.ε k := by
  rw [p.fPlus_mul_self (hp := hp) j, p.fPlus_mul_self (hp := hp) k]
  ring

private theorem fMinus_sq_sub_fMinus_sq {p : ModelParams L} (hp : p.WellFormed) (j k : Fin L) :
    p.fMinus j * p.fMinus j - p.fMinus k * p.fMinus k = p.ε j - p.ε k := by
  rw [p.fMinus_mul_self (hp := hp) j, p.fMinus_mul_self (hp := hp) k]
  ring

/-- First scalar partial-fraction identity for $f_j^\pm$ with the upper sign choice (Section 3,
lines 163–165):
$$0 = \frac{f_i^- f_j^+}{\epsilon_i - \epsilon_j}\frac{f_j^- f_k^+}{\epsilon_j - \epsilon_k}
- \frac{f_i^- f_k^+}{\epsilon_i - \epsilon_k}\frac{f_j^+ f_j^-}{\epsilon_j - \epsilon_k}
- \frac{f_i^- f_k^+}{\epsilon_i - \epsilon_k}\frac{f_j^+ f_j^-}{\epsilon_i - \epsilon_j}.$$ -/
theorem f_identity_first_upper {p : ModelParams L} (hp : p.WellFormed) {i j k : Fin L}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (p.fMinus i * p.fPlus j / (p.ε i - p.ε j)) * (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) -
      (p.fMinus i * p.fPlus k / (p.ε i - p.ε k)) * (p.fPlus j * p.fMinus j / (p.ε j - p.ε k)) -
      (p.fMinus i * p.fPlus k / (p.ε i - p.ε k)) * (p.fPlus j * p.fMinus j / (p.ε i - p.ε j)) =
      0 := by
  have h1 : p.ε i - p.ε j ≠ 0 := sub_ε_ne_zero hp hij
  have h2 : p.ε j - p.ε k ≠ 0 := sub_ε_ne_zero hp hjk
  have h3 : p.ε i - p.ε k ≠ 0 := sub_ε_ne_zero hp hik
  field_simp
  ring

/-- First scalar partial-fraction identity for $f_j^\pm$ with the lower sign choice (Section 3,
lines 163–165):
$$0 = \frac{f_i^+ f_j^-}{\epsilon_i - \epsilon_j}\frac{f_j^+ f_k^-}{\epsilon_j - \epsilon_k}
- \frac{f_i^+ f_k^-}{\epsilon_i - \epsilon_k}\frac{f_j^+ f_j^-}{\epsilon_j - \epsilon_k}
- \frac{f_i^+ f_k^-}{\epsilon_i - \epsilon_k}\frac{f_j^+ f_j^-}{\epsilon_i - \epsilon_j}.$$ -/
theorem f_identity_first_lower {p : ModelParams L} (hp : p.WellFormed) {i j k : Fin L}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (p.fPlus i * p.fMinus j / (p.ε i - p.ε j)) * (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) -
      (p.fPlus i * p.fMinus k / (p.ε i - p.ε k)) * (p.fPlus j * p.fMinus j / (p.ε j - p.ε k)) -
      (p.fPlus i * p.fMinus k / (p.ε i - p.ε k)) * (p.fPlus j * p.fMinus j / (p.ε i - p.ε j)) =
      0 := by
  have h1 : p.ε i - p.ε j ≠ 0 := sub_ε_ne_zero hp hij
  have h2 : p.ε j - p.ε k ≠ 0 := sub_ε_ne_zero hp hjk
  have h3 : p.ε i - p.ε k ≠ 0 := sub_ε_ne_zero hp hik
  field_simp
  ring

/-- Second scalar partial-fraction identity for $f_j^\pm$ with the upper sign choice (Section 3,
lines 166–168):
$$0 = \frac{f_j^+ f_j^-}{\epsilon_i - \epsilon_j}\frac{f_j^- f_k^+}{\epsilon_j - \epsilon_k}
- \frac{f_k^+ f_k^-}{\epsilon_i - \epsilon_k}\frac{f_j^+ f_k^-}{\epsilon_j - \epsilon_k}
- \frac{f_i^- f_k^+}{\epsilon_i - \epsilon_k}\frac{f_i^- f_j^+}{\epsilon_i - \epsilon_j}.$$ -/
theorem f_identity_second_upper {p : ModelParams L} (hp : p.WellFormed) {i j k : Fin L}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (p.fPlus j * p.fMinus j / (p.ε i - p.ε j)) * (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) -
      (p.fPlus k * p.fMinus k / (p.ε i - p.ε k)) * (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) -
      (p.fMinus i * p.fPlus k / (p.ε i - p.ε k)) * (p.fMinus i * p.fPlus j / (p.ε i - p.ε j)) =
      0 := by
  have h1 : p.ε i - p.ε j ≠ 0 := sub_ε_ne_zero hp hij
  have h2 : p.ε j - p.ε k ≠ 0 := sub_ε_ne_zero hp hjk
  have h3 : p.ε i - p.ε k ≠ 0 := sub_ε_ne_zero hp hik
  have hfi : p.fMinus i ^ 2 = p.ε i - p.β := p.fMinus_sq (hp := hp) i
  have hfj : p.fMinus j ^ 2 = p.ε j - p.β := p.fMinus_sq (hp := hp) j
  have hfk : p.fMinus k ^ 2 = p.ε k - p.β := p.fMinus_sq (hp := hp) k
  field_simp
  rw [hfi, hfj, hfk]
  ring

/-- Second scalar partial-fraction identity for $f_j^\pm$ with the lower sign choice (Section 3,
lines 166–168):
$$0 = \frac{f_j^+ f_j^-}{\epsilon_i - \epsilon_j}\frac{f_j^+ f_k^-}{\epsilon_j - \epsilon_k}
- \frac{f_k^+ f_k^-}{\epsilon_i - \epsilon_k}\frac{f_j^- f_k^+}{\epsilon_j - \epsilon_k}
- \frac{f_i^+ f_k^-}{\epsilon_i - \epsilon_k}\frac{f_i^+ f_j^-}{\epsilon_i - \epsilon_j}.$$ -/
theorem f_identity_second_lower {p : ModelParams L} (hp : p.WellFormed) {i j k : Fin L}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (p.fPlus j * p.fMinus j / (p.ε i - p.ε j)) * (p.fPlus j * p.fMinus k / (p.ε j - p.ε k)) -
      (p.fPlus k * p.fMinus k / (p.ε i - p.ε k)) * (p.fMinus j * p.fPlus k / (p.ε j - p.ε k)) -
      (p.fPlus i * p.fMinus k / (p.ε i - p.ε k)) * (p.fPlus i * p.fMinus j / (p.ε i - p.ε j)) =
      0 := by
  have h1 : p.ε i - p.ε j ≠ 0 := sub_ε_ne_zero hp hij
  have h2 : p.ε j - p.ε k ≠ 0 := sub_ε_ne_zero hp hjk
  have h3 : p.ε i - p.ε k ≠ 0 := sub_ε_ne_zero hp hik
  have hfi : p.fPlus i ^ 2 = p.ε i + p.β := p.fPlus_sq (hp := hp) i
  have hfj : p.fPlus j ^ 2 = p.ε j + p.β := p.fPlus_sq (hp := hp) j
  have hfk : p.fPlus k ^ 2 = p.ε k + p.β := p.fPlus_sq (hp := hp) k
  field_simp
  rw [hfi, hfj, hfk]
  ring

/-! ## Section 3.2: Commutator Infrastructure and Spin Algebra Identities -/

private def commOp (x y : A) : A := x * y - y * x

private theorem commOp_def (x y : A) : commOp x y = x * y - y * x := rfl

private theorem commOp_self (x : A) : commOp x x = 0 := sub_self (x * x)

private theorem commOp_eq_zero_iff (x y : A) : commOp x y = 0 ↔ x * y = y * x := sub_eq_zero

private theorem commOp_swap (x y : A) : commOp x y = -commOp y x := by
  simp [commOp]

private theorem commOp_add_left (x₁ x₂ y : A) :
    commOp (x₁ + x₂) y = commOp x₁ y + commOp x₂ y := by
  noncomm_ring [commOp]

private theorem commOp_add_right (x y₁ y₂ : A) :
    commOp x (y₁ + y₂) = commOp x y₁ + commOp x y₂ := by
  noncomm_ring [commOp]

private theorem commOp_sub_left (x₁ x₂ y : A) :
    commOp (x₁ - x₂) y = commOp x₁ y - commOp x₂ y := by
  noncomm_ring [commOp]

private theorem commOp_sub_right (x y₁ y₂ : A) :
    commOp x (y₁ - y₂) = commOp x y₁ - commOp x y₂ := by
  noncomm_ring [commOp]

private theorem commOp_neg_left (x y : A) : commOp (-x) y = -commOp x y := by
  noncomm_ring [commOp]

private theorem commOp_neg_right (x y : A) : commOp x (-y) = -commOp x y := by
  noncomm_ring [commOp]

private theorem commOp_zero_left (x : A) : commOp 0 x = 0 := by
  simp [commOp]

private theorem commOp_zero_right (x : A) : commOp x 0 = 0 := by
  simp [commOp]

private theorem commOp_one_left (x : A) : commOp 1 x = 0 := by
  simp [commOp]

private theorem commOp_one_right (x : A) : commOp x 1 = 0 := by
  simp [commOp]

private theorem commOp_sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    commOp (∑ i ∈ s, f i) y = ∑ i ∈ s, commOp (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commOp_zero_left]
  | @insert a s ha ih => rw [sum_insert ha, commOp_add_left, ih, sum_insert ha]

private theorem commOp_sum_right {ι : Type*} (s : Finset ι) (x : A) (f : ι → A) :
    commOp x (∑ i ∈ s, f i) = ∑ i ∈ s, commOp x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commOp_zero_right]
  | @insert a s ha ih => rw [sum_insert ha, commOp_add_right, ih, sum_insert ha]

private theorem commOp_mul_left (x y z : A) :
    commOp (x * y) z = x * commOp y z + commOp x z * y := by
  noncomm_ring [commOp]

private theorem commOp_mul_right (x y z : A) :
    commOp x (y * z) = y * commOp x z + commOp x y * z := by
  noncomm_ring [commOp]

private theorem commOp_mul_left_zero {x y z : A} (hxz : commOp x z = 0) (hyz : commOp y z = 0) :
    commOp (x * y) z = 0 := by
  rw [commOp_mul_left, hxz, hyz, mul_zero, zero_mul, add_zero]

private theorem commOp_mul_right_zero {x y z : A} (hxy : commOp x y = 0) (hxz : commOp x z = 0) :
    commOp x (y * z) = 0 := by
  rw [commOp_mul_right, hxy, hxz, mul_zero, zero_mul, add_zero]

private theorem neg_mul_A (x y : A) : (-x) * y = -(x * y) := neg_mul x y

private theorem mul_neg_A (x y : A) : x * (-y) = -(x * y) := mul_neg x y

variable [Algebra ℂ A]

private theorem commOp_smul_left (c : ℂ) (x y : A) :
    commOp (c • x) y = c • commOp x y := by
  simp [commOp, smul_sub]

private theorem commOp_smul_right (c : ℂ) (x y : A) :
    commOp x (c • y) = c • commOp x y := by
  simp [commOp, smul_sub]

private theorem commOp_smul_smul (c₁ c₂ : ℂ) (x y : A) :
    commOp (c₁ • x) (c₂ • y) = (c₁ * c₂) • commOp x y := by
  rw [commOp_smul_left, commOp_smul_right, smul_smul]

private theorem commOp_S_ne (sys : CentralSpinSystem L A) {j k : Fin L} (hjk : j ≠ k)
    (a b : SpinAxis) : commOp (sys.S j a) (sys.S k b) = 0 := by
  rw [commOp_def, sys.comm_S j k a b]
  simp [hjk]

private theorem mul_S_comm (sys : CentralSpinSystem L A) {j k : Fin L} (hjk : j ≠ k)
    (a b : SpinAxis) : sys.S j a * sys.S k b = sys.S k b * sys.S j a :=
  sub_eq_zero.mp (commOp_S_ne sys hjk a b)

private theorem commOp_S_self (sys : CentralSpinSystem L A) (j : Fin L) (a : SpinAxis) :
    commOp (sys.S j a) (sys.S j a) = 0 :=
  commOp_self _

private theorem commOp_S_x_y (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .x) (sys.S j .y) = Complex.I • sys.S j .z := by
  rw [commOp_def, sys.comm_S j j .x .y, sum_spinAxis]
  simp

private theorem commOp_S_y_z (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .y) (sys.S j .z) = Complex.I • sys.S j .x := by
  rw [commOp_def, sys.comm_S j j .y .z, sum_spinAxis]
  simp

private theorem commOp_S_z_x (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .z) (sys.S j .x) = Complex.I • sys.S j .y := by
  rw [commOp_def, sys.comm_S j j .z .x, sum_spinAxis]
  simp

private theorem commOp_S_y_x (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .y) (sys.S j .x) = -(Complex.I • sys.S j .z) := by
  rw [commOp_swap, commOp_S_x_y]

private theorem commOp_S_z_y (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .z) (sys.S j .y) = -(Complex.I • sys.S j .x) := by
  rw [commOp_swap, commOp_S_y_z]

private theorem commOp_S_x_z (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .x) (sys.S j .z) = -(Complex.I • sys.S j .y) := by
  rw [commOp_swap, commOp_S_z_x]

private def anticommS (sys : CentralSpinSystem L A) (j : Fin L) (a b : SpinAxis) : A :=
  sys.S j a * sys.S j b + sys.S j b * sys.S j a

private theorem commOp_S_sq_x_y (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .x * sys.S j .x) (sys.S j .y) = Complex.I • anticommS sys j .x .z := by
  rw [commOp_mul_left, commOp_S_x_y, mul_smul_comm, smul_mul_assoc, ← smul_add, anticommS]

private theorem commOp_S_sq_x_z (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .x * sys.S j .x) (sys.S j .z) = -(Complex.I • anticommS sys j .x .y) := by
  rw [commOp_mul_left, commOp_S_x_z, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, ← neg_add,
    ← smul_add, anticommS]

private theorem commOp_S_sq_y_x (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .y * sys.S j .y) (sys.S j .x) = -(Complex.I • anticommS sys j .y .z) := by
  rw [commOp_mul_left, commOp_S_y_x, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, ← neg_add,
    ← smul_add, anticommS]

private theorem commOp_S_sq_y_z (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .y * sys.S j .y) (sys.S j .z) = Complex.I • anticommS sys j .x .y := by
  rw [commOp_mul_left, commOp_S_y_z, mul_smul_comm, smul_mul_assoc, ← smul_add, add_comm,
    anticommS]

private theorem commOp_S_y_sq_x (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .y) (sys.S j .x * sys.S j .x) = -(Complex.I • anticommS sys j .x .z) := by
  rw [commOp_swap, commOp_S_sq_x_y]

private theorem commOp_S_z_sq_x (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .z) (sys.S j .x * sys.S j .x) = Complex.I • anticommS sys j .x .y := by
  rw [commOp_swap, commOp_S_sq_x_z, neg_neg]

private theorem commOp_S_x_sq_y (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .x) (sys.S j .y * sys.S j .y) = Complex.I • anticommS sys j .y .z := by
  rw [commOp_swap, commOp_S_sq_y_x, neg_neg]

private theorem commOp_S_z_sq_y (sys : CentralSpinSystem L A) (j : Fin L) :
    commOp (sys.S j .z) (sys.S j .y * sys.S j .y) = -(Complex.I • anticommS sys j .x .y) := by
  rw [commOp_swap, commOp_S_sq_y_z]

/-! ## Section 3.3: Purely Imaginary Scalar Multiplication Helper `iSmul` -/

private noncomputable def iSmul (r : ℝ) (x : A) : A :=
  ((r : ℂ) * Complex.I) • x

private theorem iSmul_add (r₁ r₂ : ℝ) (x : A) :
    iSmul r₁ x + iSmul r₂ x = iSmul (r₁ + r₂) x := by
  dsimp [iSmul]
  rw [← add_smul]
  push_cast
  ring_nf

private theorem iSmul_zero (x : A) : iSmul 0 x = 0 := by
  simp [iSmul]

private theorem iSmul_eq_neg_of_add_eq_zero {r₁ r₂ : ℝ} (h : r₁ + r₂ = 0) (x : A) :
    iSmul r₁ x = -iSmul r₂ x := by
  rw [← sub_eq_zero, sub_neg_eq_add, iSmul_add, h, iSmul_zero]

private theorem iSmul_eq_neg_add_of_add_eq_zero {r₁ r₂ r₃ : ℝ}
    (h : r₁ + r₂ + r₃ = 0) (x : A) :
    iSmul r₁ x = -(iSmul r₂ x + iSmul r₃ x) := by
  rw [← sub_eq_zero, sub_neg_eq_add, ← add_assoc, iSmul_add, iSmul_add, h, iSmul_zero]

private theorem smul_I_eq_iSmul (r : ℝ) (x : A) :
    (r : ℂ) • (Complex.I • x) = iSmul r x := by
  rw [smul_smul, iSmul]

private theorem smul_neg_I_eq_iSmul (r : ℝ) (x : A) :
    (r : ℂ) • -(Complex.I • x) = iSmul (-r) x := by
  rw [smul_neg, smul_smul, ← neg_smul, iSmul]
  push_cast
  ring_nf

private theorem mul_smul_I_eq_iSmul (r₁ r₂ : ℝ) (x : A) :
    ((r₁ : ℂ) * (r₂ : ℂ)) • (Complex.I • x) = iSmul (r₁ * r₂) x := by
  rw [← Complex.ofReal_mul, smul_I_eq_iSmul]

private theorem mul_smul_neg_I_eq_iSmul (r₁ r₂ : ℝ) (x : A) :
    ((r₁ : ℂ) * (r₂ : ℂ)) • -(Complex.I • x) = iSmul (-(r₁ * r₂)) x := by
  rw [← Complex.ofReal_mul, smul_neg_I_eq_iSmul]

private theorem commOp_three_sum_of_diag_zero (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : A)
    (hxx : commOp X₁ X₂ = 0) (hyy : commOp Y₁ Y₂ = 0) (hzz : commOp Z₁ Z₂ = 0) :
    commOp (((a₁ : ℂ) • X₁ + (a₂ : ℂ) • Y₁) + (a₃ : ℂ) • Z₁)
        (((b₁ : ℂ) • X₂ + (b₂ : ℂ) • Y₂) + (b₃ : ℂ) • Z₂) =
      (((a₁ * b₂ : ℝ) : ℂ) • commOp X₁ Y₂ + ((a₁ * b₃ : ℝ) : ℂ) • commOp X₁ Z₂) +
        (((a₂ * b₁ : ℝ) : ℂ) • commOp Y₁ X₂ + ((a₂ * b₃ : ℝ) : ℂ) • commOp Y₁ Z₂) +
        (((a₃ * b₁ : ℝ) : ℂ) • commOp Z₁ X₂ + ((a₃ * b₂ : ℝ) : ℂ) • commOp Z₁ Y₂) := by
  simp only [commOp_add_left, commOp_add_right, commOp_smul_smul, hxx, hyy, hzz, smul_zero,
    add_zero, zero_add]
  push_cast
  abel

/-! ## Section 3.4: Decomposition of $Q_j^\pm$ into Single-Site, Pair, and Central Parts -/

private noncomputable def gaudinSingle0 (sys : CentralSpinSystem L A)
    (p : ModelParams L) (j : Fin L) : A :=
  ((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x +
    ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y +
    ((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x) +
    ((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y)

private noncomputable def gaudinPair (sys : CentralSpinSystem L A)
    (p : ModelParams L) (j m : Fin L) : A :=
  ((2 * (p.fPlus j * p.fMinus m) / (p.ε j - p.ε m) : ℝ) : ℂ) • (sys.S j .x * sys.S m .x) +
    ((2 * (p.fMinus j * p.fPlus m) / (p.ε j - p.ε m) : ℝ) : ℂ) • (sys.S j .y * sys.S m .y) +
    ((2 * (p.fPlus m * p.fMinus m) / (p.ε j - p.ε m) : ℝ) : ℂ) • (sys.S j .z * sys.S m .z)

private theorem gaudinPair_symm_right (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k : Fin L} (hjk : j ≠ k) :
    gaudinPair sys p k j =
      ((-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
        ((-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • (sys.S j .y * sys.S k .y) +
        ((-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k) : ℝ) : ℂ) •
          (sys.S j .z * sys.S k .z) := by
  dsimp [gaudinPair]
  rw [mul_S_comm sys hjk.symm .x .x, mul_S_comm sys hjk.symm .y .y, mul_S_comm sys hjk.symm .z .z]
  have hsub : p.ε k - p.ε j = -(p.ε j - p.ε k) := by ring
  congr 1
  · congr 1
    · congr 1; congr 1; rw [hsub, div_neg]; ring
    · congr 1; congr 1; rw [hsub, div_neg]; ring
  · congr 1; congr 1; rw [hsub, div_neg]; ring

private theorem gaudinBathCore_eq_single_add_pair_sub (sys : CentralSpinSystem L A)
    (p : ModelParams L) (j : Fin L) :
    gaudinBathCore sys p j =
      (gaudinSingle0 sys p j + ∑ m ∈ univ.erase j, gaudinPair sys p j m) -
        ((∑ m ∈ univ.erase j,
            (p.fPlus m * p.fMinus m / (p.ε j - p.ε m) / 2 : ℝ)) : ℂ) • (1 : A) := by
  rw [gaudinBathCore_def]
  dsimp [gaudinSingle0, gaudinPair]
  have h1 :
      (2 : ℂ) • ∑ k ∈ univ.erase j,
          ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
              ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) =
        ∑ k ∈ univ.erase j,
          (((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
            ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (sys.S j .y * sys.S k .y)) := by
    rw [smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> · congr 1; push_cast; ring
  have h2 :
      (2 : ℂ) • ∑ k ∈ univ.erase j,
          ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A)) =
        (∑ k ∈ univ.erase j,
          ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • (sys.S j .z * sys.S k .z)) -
        ((∑ k ∈ univ.erase j,
          (p.fPlus k * p.fMinus k / (p.ε j - p.ε k) / 2 : ℝ)) : ℂ) • (1 : A) := by
    rw [smul_sum]
    push_cast
    rw [sum_smul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1 <;> · congr 1; ring
  have h3 :
      (∑ k ∈ univ.erase j,
          (((2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
            ((2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
              (sys.S j .y * sys.S k .y))) +
        (∑ k ∈ univ.erase j,
          ((2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (sys.S j .z * sys.S k .z)) =
        ∑ m ∈ univ.erase j,
          (((2 * (p.fPlus j * p.fMinus m) / (p.ε j - p.ε m) : ℝ) : ℂ) • (sys.S j .x * sys.S m .x) +
            ((2 * (p.fMinus j * p.fPlus m) / (p.ε j - p.ε m) : ℝ) : ℂ) •
              (sys.S j .y * sys.S m .y) +
            ((2 * (p.fPlus m * p.fMinus m) / (p.ε j - p.ε m) : ℝ) : ℂ) •
              (sys.S j .z * sys.S m .z)) := by
    rw [← sum_add_distrib]
  rw [h1, h2, ← h3]
  abel

/-! ## Section 3.5: Disjoint-Site Commutativity Lemmas -/

private theorem commOp_gaudinSingle0_S_ne (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k : Fin L} (hjk : j ≠ k) (b : SpinAxis) :
    commOp (gaudinSingle0 sys p j) (sys.S k b) = 0 := by
  dsimp [gaudinSingle0]
  simp only [commOp_add_left, commOp_smul_left,
    commOp_mul_left_zero (commOp_S_ne sys hjk _ b) (commOp_S_ne sys hjk _ b),
    commOp_S_ne sys hjk _ b, smul_zero, add_zero]

private theorem commOp_S_gaudinSingle0_ne (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k : Fin L} (hjk : j ≠ k) (a : SpinAxis) :
    commOp (sys.S j a) (gaudinSingle0 sys p k) = 0 := by
  rw [commOp_swap, commOp_gaudinSingle0_S_ne sys p hjk.symm a, neg_zero]

private theorem commOp_gaudinSingle0_ne (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k : Fin L} (hjk : j ≠ k) :
    commOp (gaudinSingle0 sys p j) (gaudinSingle0 sys p k) = 0 := by
  nth_rw 2 [gaudinSingle0]
  simp only [commOp_add_right, commOp_smul_right,
    commOp_mul_right_zero (commOp_gaudinSingle0_S_ne sys p hjk _)
      (commOp_gaudinSingle0_S_ne sys p hjk _),
    commOp_gaudinSingle0_S_ne sys p hjk _, smul_zero, add_zero]

private theorem commOp_S_gaudinPair_disjoint (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k l : Fin L} (hjk : j ≠ k) (hjl : j ≠ l) (a : SpinAxis) :
    commOp (sys.S j a) (gaudinPair sys p k l) = 0 := by
  dsimp [gaudinPair]
  simp only [commOp_add_right, commOp_smul_right,
    commOp_mul_right_zero (commOp_S_ne sys hjk a _) (commOp_S_ne sys hjl a _),
    smul_zero, add_zero]

private theorem commOp_gaudinPair_S_disjoint (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j l k : Fin L} (hjk : j ≠ k) (hlk : l ≠ k) (b : SpinAxis) :
    commOp (gaudinPair sys p j l) (sys.S k b) = 0 := by
  rw [commOp_swap, commOp_S_gaudinPair_disjoint sys p hjk.symm hlk.symm b, neg_zero]

private theorem commOp_gaudinSingle0_gaudinPair_disjoint (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k l : Fin L} (hjk : j ≠ k) (hjl : j ≠ l) :
    commOp (gaudinSingle0 sys p j) (gaudinPair sys p k l) = 0 := by
  dsimp [gaudinSingle0]
  simp only [commOp_add_left, commOp_smul_left,
    commOp_mul_left_zero (commOp_S_gaudinPair_disjoint sys p hjk hjl _)
      (commOp_S_gaudinPair_disjoint sys p hjk hjl _),
    commOp_S_gaudinPair_disjoint sys p hjk hjl _, smul_zero, add_zero]

private theorem commOp_gaudinPair_gaudinSingle0_disjoint (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j l k : Fin L} (hjk : j ≠ k) (hlk : l ≠ k) :
    commOp (gaudinPair sys p j l) (gaudinSingle0 sys p k) = 0 := by
  rw [commOp_swap, commOp_gaudinSingle0_gaudinPair_disjoint sys p hjk.symm hlk.symm, neg_zero]

private theorem commOp_gaudinPair_disjoint (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j l₁ k l₂ : Fin L}
    (hjk : j ≠ k) (hjl₂ : j ≠ l₂) (hl₁k : l₁ ≠ k) (hl₁l₂ : l₁ ≠ l₂) :
    commOp (gaudinPair sys p j l₁) (gaudinPair sys p k l₂) = 0 := by
  nth_rw 1 [gaudinPair]
  simp only [commOp_add_left, commOp_smul_left,
    commOp_mul_left_zero (commOp_S_gaudinPair_disjoint sys p hjk hjl₂ _)
      (commOp_S_gaudinPair_disjoint sys p hl₁k hl₁l₂ _),
    smul_zero, add_zero]

/-! ## Section 3.6: Two-Site Commutator Cancellation -/

private theorem commOp_S_mul_S_right (sys : CentralSpinSystem L A) {j k : Fin L} (hjk : j ≠ k)
    (a b : SpinAxis) :
    commOp (sys.S j a) (sys.S j b * sys.S k b) = commOp (sys.S j a) (sys.S j b) * sys.S k b := by
  rw [commOp_mul_right, commOp_S_ne sys hjk a b, mul_zero, zero_add]

private theorem commOp_S_mul_S_left (sys : CentralSpinSystem L A) {j k : Fin L} (hjk : j ≠ k)
    (a b : SpinAxis) :
    commOp (sys.S j a * sys.S k a) (sys.S k b) = sys.S j a * commOp (sys.S k a) (sys.S k b) := by
  rw [commOp_mul_left, commOp_S_ne sys hjk a b, zero_mul, add_zero]

private theorem commOp_S_sq_mul_S_right (sys : CentralSpinSystem L A) {j k : Fin L} (hjk : j ≠ k)
    (a b : SpinAxis) :
    commOp (sys.S j a * sys.S j a) (sys.S j b * sys.S k b) =
      commOp (sys.S j a * sys.S j a) (sys.S j b) * sys.S k b := by
  rw [commOp_mul_right,
    commOp_mul_left_zero (commOp_S_ne sys hjk a b) (commOp_S_ne sys hjk a b),
    mul_zero, zero_add]

private theorem commOp_S_mul_S_sq_left (sys : CentralSpinSystem L A) {j k : Fin L} (hjk : j ≠ k)
    (a b : SpinAxis) :
    commOp (sys.S j a * sys.S k a) (sys.S k b * sys.S k b) =
      sys.S j a * commOp (sys.S k a) (sys.S k b * sys.S k b) := by
  rw [commOp_mul_left,
    commOp_mul_right_zero (commOp_S_ne sys hjk a b) (commOp_S_ne sys hjk a b),
    zero_mul, add_zero]

private theorem commOp_S_z_gaudinPair_cancel (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k : Fin L} (hjk : j ≠ k) :
    commOp (sys.S j .z) (gaudinPair sys p k j) +
      commOp (gaudinPair sys p j k) (sys.S k .z) = 0 := by
  rw [gaudinPair_symm_right sys p hjk, gaudinPair]
  simp only [commOp_add_right, commOp_add_left, commOp_smul_right, commOp_smul_left,
    commOp_S_mul_S_right sys hjk, commOp_S_mul_S_left sys hjk, commOp_S_self,
    commOp_S_z_x, commOp_S_z_y, commOp_S_x_z, commOp_S_y_z,
    zero_mul, mul_zero, smul_zero, add_zero, smul_mul_assoc, mul_smul_comm,
    neg_mul_A (A := A), mul_neg_A (A := A),
    smul_I_eq_iSmul, smul_neg_I_eq_iSmul]
  have h1 :
      iSmul (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) (sys.S j .y * sys.S k .x) =
        -iSmul (2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) (sys.S j .y * sys.S k .x) :=
    iSmul_eq_neg_of_add_eq_zero (by ring) _
  have h2 :
      iSmul (-(-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k))) (sys.S j .x * sys.S k .y) =
        -iSmul (-(2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k))) (sys.S j .x * sys.S k .y) :=
    iSmul_eq_neg_of_add_eq_zero (by ring) _
  rw [h1, h2]
  abel

private theorem two_smul_commOp_tensor {x₁ x₂ y₁ y₂ : A}
    (hx₁y₂ : x₁ * y₂ = y₂ * x₁) (hy₁x₂ : y₁ * x₂ = x₂ * y₁) :
    (2 : ℂ) • commOp (x₁ * y₁) (x₂ * y₂) =
      commOp x₁ x₂ * (y₁ * y₂ + y₂ * y₁) + (x₁ * x₂ + x₂ * x₁) * commOp y₁ y₂ := by
  have h2 : (2 : ℂ) • commOp (x₁ * y₁) (x₂ * y₂) =
      commOp (x₁ * y₁) (x₂ * y₂) + commOp (x₁ * y₁) (x₂ * y₂) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [h2]
  have hL : (x₁ * y₁) * (x₂ * y₂) = (x₁ * x₂) * (y₁ * y₂) := by
    calc (x₁ * y₁) * (x₂ * y₂) = x₁ * (y₁ * x₂) * y₂ := by noncomm_ring
      _ = x₁ * (x₂ * y₁) * y₂ := by rw [hy₁x₂]
      _ = (x₁ * x₂) * (y₁ * y₂) := by noncomm_ring
  have hR : (x₂ * y₂) * (x₁ * y₁) = (x₂ * x₁) * (y₂ * y₁) := by
    calc (x₂ * y₂) * (x₁ * y₁) = x₂ * (y₂ * x₁) * y₁ := by noncomm_ring
      _ = x₂ * (x₁ * y₂) * y₁ := by rw [← hx₁y₂]
      _ = (x₂ * x₁) * (y₂ * y₁) := by noncomm_ring
  dsimp [commOp]
  rw [hL, hR]
  noncomm_ring

private theorem two_smul_commOp_pair_x_y (sys : CentralSpinSystem L A) {j k : Fin L}
    (hjk : j ≠ k) :
    (2 : ℂ) • commOp (sys.S j .x * sys.S k .x) (sys.S j .y * sys.S k .y) =
      Complex.I • (sys.S j .z * anticommS sys k .x .y) +
        Complex.I • (anticommS sys j .x .y * sys.S k .z) := by
  rw [two_smul_commOp_tensor (mul_S_comm sys hjk .x .y) (mul_S_comm sys hjk.symm .x .y),
    commOp_S_x_y, commOp_S_x_y, smul_mul_assoc, mul_smul_comm, anticommS, anticommS]

private theorem two_smul_commOp_pair_y_z (sys : CentralSpinSystem L A) {j k : Fin L}
    (hjk : j ≠ k) :
    (2 : ℂ) • commOp (sys.S j .y * sys.S k .y) (sys.S j .z * sys.S k .z) =
      Complex.I • (sys.S j .x * anticommS sys k .y .z) +
        Complex.I • (anticommS sys j .y .z * sys.S k .x) := by
  rw [two_smul_commOp_tensor (mul_S_comm sys hjk .y .z) (mul_S_comm sys hjk.symm .y .z),
    commOp_S_y_z, commOp_S_y_z, smul_mul_assoc, mul_smul_comm, anticommS, anticommS]

private theorem two_smul_commOp_pair_z_x (sys : CentralSpinSystem L A) {j k : Fin L}
    (hjk : j ≠ k) :
    (2 : ℂ) • commOp (sys.S j .z * sys.S k .z) (sys.S j .x * sys.S k .x) =
      Complex.I • (sys.S j .y * anticommS sys k .x .z) +
        Complex.I • (anticommS sys j .x .z * sys.S k .y) := by
  rw [two_smul_commOp_tensor (mul_S_comm sys hjk .z .x) (mul_S_comm sys hjk.symm .z .x),
    commOp_S_z_x, commOp_S_z_x, smul_mul_assoc, mul_smul_comm, anticommS, anticommS,
    add_comm (sys.S k .z * sys.S k .x), add_comm (sys.S j .z * sys.S j .x)]

private theorem commOp_linear_gaudinPair (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) {j k : Fin L} (hjk : j ≠ k) :
    commOp (((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x +
        ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y) (gaudinPair sys p k j) +
      commOp (gaudinPair sys p j k) (((2 * p.γ / p.fPlus k : ℝ) : ℂ) • sys.S k .x +
        ((2 * p.«λ» / p.fMinus k : ℝ) : ℂ) • sys.S k .y) = 0 := by
  have hfpj := p.fPlus_ne_zero (hp := hp) j
  have hfmj := p.fMinus_ne_zero (hp := hp) j
  have hfpk := p.fPlus_ne_zero (hp := hp) k
  have hfmk := p.fMinus_ne_zero (hp := hp) k
  have hε := sub_ε_ne_zero hp hjk
  rw [gaudinPair_symm_right sys p hjk, gaudinPair]
  simp only [commOp_add_left, commOp_add_right, commOp_smul_smul,
    commOp_S_mul_S_right sys hjk, commOp_S_mul_S_left sys hjk, commOp_S_self,
    commOp_S_x_y, commOp_S_x_z, commOp_S_y_x, commOp_S_y_z, commOp_S_z_x, commOp_S_z_y,
    zero_mul, mul_zero, smul_zero, add_zero, zero_add,
    smul_mul_assoc, mul_smul_comm, neg_mul_A (A := A), mul_neg_A (A := A),
    mul_smul_I_eq_iSmul, mul_smul_neg_I_eq_iSmul]
  have h1 :
      iSmul (2 * p.γ / p.fPlus j * (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)))
          (sys.S j .z * sys.S k .y) =
        -iSmul (2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) * (2 * p.γ / p.fPlus k))
          (sys.S j .z * sys.S k .y) :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; ring) _
  have h2 :
      iSmul (-(2 * p.γ / p.fPlus j * (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k))))
          (sys.S j .y * sys.S k .z) =
        -iSmul (-(2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) * (2 * p.γ / p.fPlus k)))
          (sys.S j .y * sys.S k .z) :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; ring) _
  have h3 :
      iSmul (-(2 * p.«λ» / p.fMinus j * (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k))))
          (sys.S j .z * sys.S k .x) =
        -iSmul (-(2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) * (2 * p.«λ» / p.fMinus k)))
          (sys.S j .z * sys.S k .x) :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; ring) _
  have h4 :
      iSmul (2 * p.«λ» / p.fMinus j * (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k)))
          (sys.S j .x * sys.S k .z) =
        -iSmul (2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) * (2 * p.«λ» / p.fMinus k))
          (sys.S j .x * sys.S k .z) :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; ring) _
  rw [h1, h2, h3, h4]
  abel

private theorem commOp_linear3_two (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (Ux Uy Uz : A) :
    commOp (((2 * a₁ : ℝ) : ℂ) • Ux + ((2 * a₂ : ℝ) : ℂ) • Uy + ((2 * a₃ : ℝ) : ℂ) • Uz)
        (((b₁ : ℂ) • Ux + (b₂ : ℂ) • Uy) + (b₃ : ℂ) • Uz) =
      (((a₁ * b₂ - a₂ * b₁ : ℝ) : ℂ) • ((2 : ℂ) • commOp Ux Uy) +
        ((a₂ * b₃ - a₃ * b₂ : ℝ) : ℂ) • ((2 : ℂ) • commOp Uy Uz)) +
        ((a₃ * b₁ - a₁ * b₃ : ℝ) : ℂ) • ((2 : ℂ) • commOp Uz Ux) := by
  rw [commOp_three_sum_of_diag_zero _ _ _ _ _ _ _ _ _ _ _ _
    (commOp_self Ux) (commOp_self Uy) (commOp_self Uz)]
  rw [commOp_swap Uy Ux, commOp_swap Uz Uy, commOp_swap Ux Uz]
  have h1 :
      (((2 * a₁ * b₂ : ℝ) : ℂ) • commOp Ux Uy +
          ((2 * a₁ * b₃ : ℝ) : ℂ) • -commOp Uz Ux) +
        (((2 * a₂ * b₁ : ℝ) : ℂ) • -commOp Ux Uy +
          ((2 * a₂ * b₃ : ℝ) : ℂ) • commOp Uy Uz) +
        (((2 * a₃ * b₁ : ℝ) : ℂ) • commOp Uz Ux +
          ((2 * a₃ * b₂ : ℝ) : ℂ) • -commOp Uy Uz) =
      ((((2 * a₁ * b₂ : ℝ) : ℂ) - ((2 * a₂ * b₁ : ℝ) : ℂ)) • commOp Ux Uy +
        (((2 * a₂ * b₃ : ℝ) : ℂ) - ((2 * a₃ * b₂ : ℝ) : ℂ)) • commOp Uy Uz) +
        (((2 * a₃ * b₁ : ℝ) : ℂ) - ((2 * a₁ * b₃ : ℝ) : ℂ)) • commOp Uz Ux := by
    simp only [sub_smul, smul_neg]
    abel
  rw [h1]
  simp only [smul_smul]
  congr 1
  · congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  · congr 1; push_cast; ring

private theorem commOp_quadratic_gaudinPair (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) {j k : Fin L} (hjk : j ≠ k) :
    commOp (((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x) +
        ((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y)) (gaudinPair sys p k j) +
      commOp (gaudinPair sys p j k)
        (((p.fMinus k / p.fPlus k : ℝ) : ℂ) • (sys.S k .x * sys.S k .x) +
          ((p.fPlus k / p.fMinus k : ℝ) : ℂ) • (sys.S k .y * sys.S k .y)) +
      commOp (gaudinPair sys p j k) (gaudinPair sys p k j) = 0 := by
  have hfpj := p.fPlus_ne_zero (hp := hp) j
  have hfmj := p.fMinus_ne_zero (hp := hp) j
  have hfpk := p.fPlus_ne_zero (hp := hp) k
  have hfmk := p.fMinus_ne_zero (hp := hp) k
  have hε := sub_ε_ne_zero hp hjk
  have hfpj_sq := p.fPlus_sq (hp := hp) j
  have hfmj_sq := p.fMinus_sq (hp := hp) j
  have hfpk_sq := p.fPlus_sq (hp := hp) k
  have hfmk_sq := p.fMinus_sq (hp := hp) k
  have hpair :
      commOp (gaudinPair sys p j k) (gaudinPair sys p k j) =
        (((((p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) *
              (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) -
            ((p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) *
              (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) : ℝ) : ℂ) •
          (Complex.I • (sys.S j .z * anticommS sys k .x .y) +
            Complex.I • (anticommS sys j .x .y * sys.S k .z)) +
        ((((p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) *
              (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k)) -
            ((p.fPlus k * p.fMinus k) / (p.ε j - p.ε k)) *
              (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) : ℝ) : ℂ) •
          (Complex.I • (sys.S j .x * anticommS sys k .y .z) +
            Complex.I • (anticommS sys j .y .z * sys.S k .x))) +
        ((((p.fPlus k * p.fMinus k) / (p.ε j - p.ε k)) *
              (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) -
            ((p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) *
              (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k)) : ℝ) : ℂ) •
          (Complex.I • (sys.S j .y * anticommS sys k .x .z) +
            Complex.I • (anticommS sys j .x .z * sys.S k .y)) := by
    rw [gaudinPair_symm_right sys p hjk, gaudinPair]
    simp only [mul_div_assoc (2 : ℝ)]
    rw [commOp_linear3_two, two_smul_commOp_pair_x_y sys hjk,
      two_smul_commOp_pair_y_z sys hjk, two_smul_commOp_pair_z_x sys hjk]
  rw [hpair, gaudinPair_symm_right sys p hjk, gaudinPair]
  simp only [commOp_add_left, commOp_add_right, commOp_smul_smul,
    commOp_S_sq_mul_S_right sys hjk, commOp_S_mul_S_sq_left sys hjk,
    commOp_mul_left_zero (commOp_S_self sys j .x) (commOp_S_self sys j .x),
    commOp_mul_left_zero (commOp_S_self sys j .y) (commOp_S_self sys j .y),
    commOp_mul_right_zero (commOp_S_self sys k .x) (commOp_S_self sys k .x),
    commOp_mul_right_zero (commOp_S_self sys k .y) (commOp_S_self sys k .y),
    commOp_S_sq_x_y, commOp_S_sq_x_z, commOp_S_sq_y_x, commOp_S_sq_y_z,
    commOp_S_y_sq_x, commOp_S_z_sq_x, commOp_S_x_sq_y, commOp_S_z_sq_y,
    zero_mul, mul_zero, smul_zero, add_zero, zero_add,
    smul_add, smul_mul_assoc, mul_smul_comm, neg_mul_A (A := A), mul_neg_A (A := A),
    mul_smul_I_eq_iSmul, mul_smul_neg_I_eq_iSmul, smul_I_eq_iSmul]
  set E₁ := anticommS sys j .x .z * sys.S k .y
  set E₂ := anticommS sys j .x .y * sys.S k .z
  set E₃ := anticommS sys j .y .z * sys.S k .x
  set E₄ := sys.S j .y * anticommS sys k .x .z
  set E₅ := sys.S j .x * anticommS sys k .y .z
  set E₆ := sys.S j .z * anticommS sys k .x .y
  have hE₁ :
      iSmul (p.fMinus j / p.fPlus j * (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k))) E₁ =
        -iSmul (p.fPlus k * p.fMinus k / (p.ε j - p.ε k) *
            (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) -
          p.fPlus j * p.fMinus k / (p.ε j - p.ε k) *
            (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k))) E₁ :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; rw [hfpj_sq, hfpk_sq]; ring) E₁
  have hE₂ :
      iSmul (-(p.fMinus j / p.fPlus j * (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k)))) E₂ =
        -(iSmul (p.fPlus j / p.fMinus j * (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k))) E₂ +
          iSmul (p.fPlus j * p.fMinus k / (p.ε j - p.ε k) *
              (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) -
            p.fMinus j * p.fPlus k / (p.ε j - p.ε k) *
              (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k))) E₂) :=
    iSmul_eq_neg_add_of_add_eq_zero
      (by field_simp; rw [hfpj_sq, hfmj_sq, hfpk_sq, hfmk_sq]; ring) E₂
  have hE₃ :
      iSmul (-(p.fPlus j / p.fMinus j * (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)))) E₃ =
        -iSmul (p.fMinus j * p.fPlus k / (p.ε j - p.ε k) *
            (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k)) -
          p.fPlus k * p.fMinus k / (p.ε j - p.ε k) *
            (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k))) E₃ :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; rw [hfmj_sq, hfmk_sq]; ring) E₃
  have hE₄ :
      iSmul (-(2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) * (p.fMinus k / p.fPlus k))) E₄ =
        -iSmul (p.fPlus k * p.fMinus k / (p.ε j - p.ε k) *
            (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k)) -
          p.fPlus j * p.fMinus k / (p.ε j - p.ε k) *
            (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k))) E₄ :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; rw [hfpj_sq, hfpk_sq]; ring) E₄
  have hE₅ :
      iSmul (2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) * (p.fPlus k / p.fMinus k)) E₅ =
        -iSmul (p.fMinus j * p.fPlus k / (p.ε j - p.ε k) *
            (-2 * (p.fPlus j * p.fMinus j) / (p.ε j - p.ε k)) -
          p.fPlus k * p.fMinus k / (p.ε j - p.ε k) *
            (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k))) E₅ :=
    iSmul_eq_neg_of_add_eq_zero (by field_simp; rw [hfmj_sq, hfmk_sq]; ring) E₅
  have hE₆ :
      iSmul (2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) * (p.fMinus k / p.fPlus k)) E₆ =
        -(iSmul (-(2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) * (p.fPlus k / p.fMinus k))) E₆ +
          iSmul (p.fPlus j * p.fMinus k / (p.ε j - p.ε k) *
              (-2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k)) -
            p.fMinus j * p.fPlus k / (p.ε j - p.ε k) *
              (-2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k))) E₆) :=
    iSmul_eq_neg_add_of_add_eq_zero
      (by field_simp; rw [hfpj_sq, hfmj_sq, hfpk_sq, hfmk_sq]; ring) E₆
  rw [hE₁, hE₂, hE₃, hE₄, hE₅, hE₆]
  abel

private theorem commOp_two_site_zero (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) {j k : Fin L} (hjk : j ≠ k) :
    commOp (gaudinSingle0 sys p j) (gaudinPair sys p k j) +
      commOp (gaudinPair sys p j k) (gaudinSingle0 sys p k) +
      commOp (gaudinPair sys p j k) (gaudinPair sys p k j) = 0 := by
  have hlin := commOp_linear_gaudinPair sys p hp hjk
  have hquad := commOp_quadratic_gaudinPair sys p hp hjk
  have hsplit_j :
      gaudinSingle0 sys p j =
        (((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x +
          ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y) +
        (((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x) +
          ((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y)) := by
    dsimp [gaudinSingle0]; abel
  have hsplit_k :
      gaudinSingle0 sys p k =
        (((2 * p.γ / p.fPlus k : ℝ) : ℂ) • sys.S k .x +
          ((2 * p.«λ» / p.fMinus k : ℝ) : ℂ) • sys.S k .y) +
        (((p.fMinus k / p.fPlus k : ℝ) : ℂ) • (sys.S k .x * sys.S k .x) +
          ((p.fPlus k / p.fMinus k : ℝ) : ℂ) • (sys.S k .y * sys.S k .y)) := by
    dsimp [gaudinSingle0]; abel
  rw [hsplit_j, hsplit_k, commOp_add_left, commOp_add_right]
  calc _ = (commOp (((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x +
              ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y) (gaudinPair sys p k j) +
            commOp (gaudinPair sys p j k) (((2 * p.γ / p.fPlus k : ℝ) : ℂ) • sys.S k .x +
              ((2 * p.«λ» / p.fMinus k : ℝ) : ℂ) • sys.S k .y)) +
          (commOp (((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x) +
              ((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y))
              (gaudinPair sys p k j) +
            commOp (gaudinPair sys p j k)
              (((p.fMinus k / p.fPlus k : ℝ) : ℂ) • (sys.S k .x * sys.S k .x) +
                ((p.fPlus k / p.fMinus k : ℝ) : ℂ) • (sys.S k .y * sys.S k .y)) +
            commOp (gaudinPair sys p j k) (gaudinPair sys p k j)) := by abel
    _ = 0 := by rw [hlin, hquad, add_zero]

/-! ## Section 3.7: Three-Site Commutator Cancellation -/

private theorem commOp_three_site_j (sys : CentralSpinSystem L A) {j k l : Fin L}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (a b : SpinAxis) :
    commOp (sys.S j a * sys.S l a) (sys.S k b * sys.S j b) =
      commOp (sys.S j a) (sys.S j b) * sys.S k b * sys.S l a := by
  have h1 : sys.S l a * sys.S k b = sys.S k b * sys.S l a := mul_S_comm sys hkl.symm a b
  have h2 : sys.S k b * sys.S j b = sys.S j b * sys.S k b := mul_S_comm sys hjk.symm b b
  have h3 : sys.S l a * sys.S j b = sys.S j b * sys.S l a := mul_S_comm sys hjl.symm a b
  dsimp [commOp]
  calc (sys.S j a * sys.S l a) * (sys.S k b * sys.S j b) -
        (sys.S k b * sys.S j b) * (sys.S j a * sys.S l a)
      = sys.S j a * (sys.S l a * sys.S j b) * sys.S k b -
          sys.S j b * (sys.S k b * sys.S j a) * sys.S l a := by
        rw [h2]; noncomm_ring
    _ = sys.S j a * sys.S j b * (sys.S l a * sys.S k b) -
          sys.S j b * (sys.S k b * sys.S j a) * sys.S l a := by
        rw [h3]; noncomm_ring
    _ = (sys.S j a * sys.S j b - sys.S j b * sys.S j a) * sys.S k b * sys.S l a := by
        rw [h1, mul_S_comm sys hjk.symm b a]; noncomm_ring

private theorem commOp_three_site_k (sys : CentralSpinSystem L A) {j k l : Fin L}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (c a : SpinAxis) :
    commOp (sys.S j c * sys.S k c) (sys.S k a * sys.S l a) =
      sys.S j c * commOp (sys.S k c) (sys.S k a) * sys.S l a := by
  have h1 : sys.S k a * sys.S j c = sys.S j c * sys.S k a := mul_S_comm sys hjk.symm a c
  have h2 : sys.S l a * sys.S j c = sys.S j c * sys.S l a := mul_S_comm sys hjl.symm a c
  have h3 : sys.S l a * sys.S k c = sys.S k c * sys.S l a := mul_S_comm sys hkl.symm a c
  dsimp [commOp]
  calc (sys.S j c * sys.S k c) * (sys.S k a * sys.S l a) -
        (sys.S k a * sys.S l a) * (sys.S j c * sys.S k c)
      = sys.S j c * sys.S k c * sys.S k a * sys.S l a -
          sys.S k a * (sys.S l a * sys.S j c) * sys.S k c := by noncomm_ring
    _ = sys.S j c * sys.S k c * sys.S k a * sys.S l a -
          (sys.S k a * sys.S j c) * (sys.S l a * sys.S k c) := by
        rw [h2]; noncomm_ring
    _ = sys.S j c * (sys.S k c * sys.S k a - sys.S k a * sys.S k c) * sys.S l a := by
        rw [h1, h3]; noncomm_ring

private theorem commOp_three_site_l (sys : CentralSpinSystem L A) {j k l : Fin L}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (c b : SpinAxis) :
    commOp (sys.S j c * sys.S l c) (sys.S k b * sys.S l b) =
      sys.S j c * sys.S k b * commOp (sys.S l c) (sys.S l b) := by
  have h1 : sys.S l c * sys.S k b = sys.S k b * sys.S l c := mul_S_comm sys hkl.symm c b
  have h2 : sys.S k b * sys.S j c = sys.S j c * sys.S k b := mul_S_comm sys hjk.symm b c
  have h3 : sys.S l b * sys.S j c = sys.S j c * sys.S l b := mul_S_comm sys hjl.symm b c
  dsimp [commOp]
  calc (sys.S j c * sys.S l c) * (sys.S k b * sys.S l b) -
        (sys.S k b * sys.S l b) * (sys.S j c * sys.S l c)
      = sys.S j c * (sys.S l c * sys.S k b) * sys.S l b -
          sys.S k b * (sys.S l b * sys.S j c) * sys.S l c := by noncomm_ring
    _ = sys.S j c * sys.S k b * sys.S l c * sys.S l b -
          (sys.S k b * sys.S j c) * sys.S l b * sys.S l c := by
        rw [h1, h3]; noncomm_ring
    _ = sys.S j c * sys.S k b * (sys.S l c * sys.S l b - sys.S l b * sys.S l c) := by
        rw [h2]; noncomm_ring

private theorem commOp_three_site_zero (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) {j k l : Fin L}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    commOp (gaudinPair sys p j l) (gaudinPair sys p k j) +
      commOp (gaudinPair sys p j k) (gaudinPair sys p k l) +
      commOp (gaudinPair sys p j l) (gaudinPair sys p k l) = 0 := by
  have hε_jk := sub_ε_ne_zero hp hjk
  have hε_kj := sub_ε_ne_zero hp hjk.symm
  have hε_jl := sub_ε_ne_zero hp hjl
  have hε_kl := sub_ε_ne_zero hp hkl
  have hfpj_sq := p.fPlus_sq (hp := hp) j
  have hfmj_sq := p.fMinus_sq (hp := hp) j
  have hfpk_sq := p.fPlus_sq (hp := hp) k
  have hfmk_sq := p.fMinus_sq (hp := hp) k
  have hfpl_sq := p.fPlus_sq (hp := hp) l
  have hfml_sq := p.fMinus_sq (hp := hp) l
  have hj1 : commOp (sys.S j .x * sys.S l .x) (sys.S k .x * sys.S j .x) = 0 := by
    rw [commOp_three_site_j sys hjk hjl hkl, commOp_S_self, zero_mul, zero_mul]
  have hj2 : commOp (sys.S j .y * sys.S l .y) (sys.S k .y * sys.S j .y) = 0 := by
    rw [commOp_three_site_j sys hjk hjl hkl, commOp_S_self, zero_mul, zero_mul]
  have hj3 : commOp (sys.S j .z * sys.S l .z) (sys.S k .z * sys.S j .z) = 0 := by
    rw [commOp_three_site_j sys hjk hjl hkl, commOp_S_self, zero_mul, zero_mul]
  have hk1 : commOp (sys.S j .x * sys.S k .x) (sys.S k .x * sys.S l .x) = 0 := by
    rw [commOp_three_site_k sys hjk hjl hkl, commOp_S_self, mul_zero, zero_mul]
  have hk2 : commOp (sys.S j .y * sys.S k .y) (sys.S k .y * sys.S l .y) = 0 := by
    rw [commOp_three_site_k sys hjk hjl hkl, commOp_S_self, mul_zero, zero_mul]
  have hk3 : commOp (sys.S j .z * sys.S k .z) (sys.S k .z * sys.S l .z) = 0 := by
    rw [commOp_three_site_k sys hjk hjl hkl, commOp_S_self, mul_zero, zero_mul]
  have hl1 : commOp (sys.S j .x * sys.S l .x) (sys.S k .x * sys.S l .x) = 0 := by
    rw [commOp_three_site_l sys hjk hjl hkl, commOp_S_self, mul_zero]
  have hl2 : commOp (sys.S j .y * sys.S l .y) (sys.S k .y * sys.S l .y) = 0 := by
    rw [commOp_three_site_l sys hjk hjl hkl, commOp_S_self, mul_zero]
  have hl3 : commOp (sys.S j .z * sys.S l .z) (sys.S k .z * sys.S l .z) = 0 := by
    rw [commOp_three_site_l sys hjk hjl hkl, commOp_S_self, mul_zero]
  dsimp [gaudinPair]
  rw [commOp_three_sum_of_diag_zero _ _ _ _ _ _ _ _ _ _ _ _ hj1 hj2 hj3,
    commOp_three_sum_of_diag_zero _ _ _ _ _ _ _ _ _ _ _ _ hk1 hk2 hk3,
    commOp_three_sum_of_diag_zero _ _ _ _ _ _ _ _ _ _ _ _ hl1 hl2 hl3]
  simp only [commOp_three_site_j sys hjk hjl hkl, commOp_three_site_k sys hjk hjl hkl,
    commOp_three_site_l sys hjk hjl hkl,
    commOp_S_x_y, commOp_S_y_z, commOp_S_z_x, commOp_S_y_x, commOp_S_z_y, commOp_S_x_z,
    smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg,
    smul_I_eq_iSmul, smul_neg_I_eq_iSmul]
  set Tzyx := sys.S j .z * sys.S k .y * sys.S l .x
  set Tzxy := sys.S j .z * sys.S k .x * sys.S l .y
  set Txzy := sys.S j .x * sys.S k .z * sys.S l .y
  set Tyzx := sys.S j .y * sys.S k .z * sys.S l .x
  set Txyz := sys.S j .x * sys.S k .y * sys.S l .z
  set Tyxz := sys.S j .y * sys.S k .x * sys.S l .z
  have h1 :
      iSmul (2 * (p.fPlus j * p.fMinus l) / (p.ε j - p.ε l) *
          (2 * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j))) Tzyx =
        -(iSmul (2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) *
            (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l))) Tzyx +
          iSmul (-(2 * (p.fPlus l * p.fMinus l) / (p.ε j - p.ε l) *
            (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l)))) Tzyx) :=
    iSmul_eq_neg_add_of_add_eq_zero
      (by field_simp; rw [hfpj_sq, hfpk_sq, hfpl_sq]; ring) Tzyx
  have h2 :
      iSmul (-(2 * (p.fMinus j * p.fPlus l) / (p.ε j - p.ε l) *
          (2 * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j)))) Tzxy =
        -(iSmul (-(2 * (p.fPlus k * p.fMinus k) / (p.ε j - p.ε k) *
            (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l)))) Tzxy +
          iSmul (2 * (p.fPlus l * p.fMinus l) / (p.ε j - p.ε l) *
            (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l))) Tzxy) :=
    iSmul_eq_neg_add_of_add_eq_zero
      (by field_simp; rw [hfmj_sq, hfmk_sq, hfml_sq]; ring) Tzxy
  have h3 :
      iSmul (2 * (p.fMinus j * p.fPlus l) / (p.ε j - p.ε l) *
          (2 * (p.fPlus j * p.fMinus j) / (p.ε k - p.ε j))) Txzy =
        -(iSmul (2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) *
            (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l))) Txzy +
          iSmul (-(2 * (p.fPlus j * p.fMinus l) / (p.ε j - p.ε l) *
            (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l)))) Txzy) :=
    iSmul_eq_neg_add_of_add_eq_zero
      (by field_simp; rw [hfmj_sq, hfmk_sq, hfml_sq]; ring) Txzy
  have h4 :
      iSmul (-(2 * (p.fPlus j * p.fMinus l) / (p.ε j - p.ε l) *
          (2 * (p.fPlus j * p.fMinus j) / (p.ε k - p.ε j)))) Tyzx =
        -(iSmul (-(2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) *
            (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l)))) Tyzx +
          iSmul (2 * (p.fMinus j * p.fPlus l) / (p.ε j - p.ε l) *
            (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l))) Tyzx) :=
    iSmul_eq_neg_add_of_add_eq_zero
      (by field_simp; rw [hfpj_sq, hfpk_sq, hfpl_sq]; ring) Tyzx
  have h5 :
      iSmul (-(2 * (p.fPlus l * p.fMinus l) / (p.ε j - p.ε l) *
          (2 * (p.fMinus k * p.fPlus j) / (p.ε k - p.ε j)))) Txyz =
        -(iSmul (-(2 * (p.fPlus j * p.fMinus k) / (p.ε j - p.ε k) *
            (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l)))) Txyz +
          iSmul (2 * (p.fPlus j * p.fMinus l) / (p.ε j - p.ε l) *
            (2 * (p.fMinus k * p.fPlus l) / (p.ε k - p.ε l))) Txyz) :=
    iSmul_eq_neg_add_of_add_eq_zero (by field_simp; ring) Txyz
  have h6 :
      iSmul (2 * (p.fPlus l * p.fMinus l) / (p.ε j - p.ε l) *
          (2 * (p.fPlus k * p.fMinus j) / (p.ε k - p.ε j))) Tyxz =
        -(iSmul (2 * (p.fMinus j * p.fPlus k) / (p.ε j - p.ε k) *
            (2 * (p.fPlus l * p.fMinus l) / (p.ε k - p.ε l))) Tyxz +
          iSmul (-(2 * (p.fMinus j * p.fPlus l) / (p.ε j - p.ε l) *
            (2 * (p.fPlus k * p.fMinus l) / (p.ε k - p.ε l)))) Tyxz) :=
    iSmul_eq_neg_add_of_add_eq_zero (by field_simp; ring) Tyxz
  rw [h1, h2, h3, h4, h5, h6]
  abel

/-! ## Section 3.8: Mutual Commutativity of $Q_j^\pm$ (Eq. (5), line 172) -/

omit [Algebra ℂ A] in
private theorem sum_erase_split {j k : Fin L} (hjk : j ≠ k) (f : Fin L → A) :
    ∑ m ∈ univ.erase j, f m = f k + ∑ l ∈ (univ.erase j).erase k, f l :=
  (add_sum_erase (univ.erase j) f (mem_erase.mpr ⟨hjk.symm, mem_univ k⟩)).symm

private theorem erase_erase_comm (j k : Fin L) :
    (univ.erase k).erase j = (univ.erase j).erase k := by
  ext l
  simp only [mem_erase, mem_univ, and_true]
  exact and_comm

private theorem commOp_S_z_gaudinBathCore_cancel (sys : CentralSpinSystem L A)
    (p : ModelParams L) {j k : Fin L} (hjk : j ≠ k) :
    commOp (sys.S j .z) (gaudinBathCore sys p k) +
      commOp (gaudinBathCore sys p j) (sys.S k .z) = 0 := by
  rw [gaudinBathCore_eq_single_add_pair_sub sys p j,
    gaudinBathCore_eq_single_add_pair_sub sys p k]
  simp only [commOp_sub_right, commOp_sub_left, commOp_smul_right, commOp_smul_left,
    commOp_one_right, commOp_one_left, smul_zero, sub_zero,
    commOp_add_right, commOp_add_left,
    commOp_S_gaudinSingle0_ne sys p hjk .z, commOp_gaudinSingle0_S_ne sys p hjk .z,
    zero_add,
    sum_erase_split hjk, sum_erase_split (Ne.symm hjk), erase_erase_comm j k,
    commOp_sum_right, commOp_sum_left]
  have hsum1 :
      ∑ l ∈ (univ.erase j).erase k, commOp (sys.S j .z) (gaudinPair sys p k l) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    have hjl : j ≠ l := (ne_of_mem_erase (mem_of_mem_erase hl)).symm
    exact commOp_S_gaudinPair_disjoint sys p hjk hjl .z
  have hsum2 :
      ∑ l ∈ (univ.erase j).erase k, commOp (gaudinPair sys p j l) (sys.S k .z) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    have hlk : l ≠ k := ne_of_mem_erase hl
    exact commOp_gaudinPair_S_disjoint sys p hjk hlk .z
  rw [hsum1, hsum2, add_zero, add_zero]
  exact commOp_S_z_gaudinPair_cancel sys p hjk

/-- The bath parts `gaudinBathCore sys p j` and `gaudinBathCore sys p k` commute for all
$j, k \in \{1, \dots, L\}$ (Section 3). -/
theorem comm_gaudinBathCore (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j k : Fin L) :
    gaudinBathCore sys p j * gaudinBathCore sys p k =
      gaudinBathCore sys p k * gaudinBathCore sys p j := by
  rw [← commOp_eq_zero_iff]
  by_cases hjk : j = k
  · subst hjk; exact commOp_self _
  rw [gaudinBathCore_eq_single_add_pair_sub sys p j,
    gaudinBathCore_eq_single_add_pair_sub sys p k]
  simp only [commOp_sub_left, commOp_sub_right,
    commOp_smul_left, commOp_smul_right, commOp_one_left, commOp_one_right,
    smul_zero, sub_zero,
    sum_erase_split hjk, sum_erase_split (Ne.symm hjk), erase_erase_comm j k]
  set U := (univ.erase j).erase k
  have h_s_U :
      commOp (gaudinSingle0 sys p j) (∑ l ∈ U, gaudinPair sys p k l) = 0 := by
    rw [commOp_sum_right]
    refine sum_eq_zero fun l hl => ?_
    have hjl : j ≠ l := (ne_of_mem_erase (mem_of_mem_erase hl)).symm
    exact commOp_gaudinSingle0_gaudinPair_disjoint sys p hjk hjl
  have h_U_s :
      commOp (∑ l ∈ U, gaudinPair sys p j l) (gaudinSingle0 sys p k) = 0 := by
    rw [commOp_sum_left]
    refine sum_eq_zero fun l hl => ?_
    have hlk : l ≠ k := ne_of_mem_erase hl
    exact commOp_gaudinPair_gaudinSingle0_disjoint sys p hjk hlk
  have h_U_U :
      commOp (∑ l₁ ∈ U, gaudinPair sys p j l₁) (∑ l₂ ∈ U, gaudinPair sys p k l₂) =
        ∑ l ∈ U, commOp (gaudinPair sys p j l) (gaudinPair sys p k l) := by
    rw [commOp_sum_left]
    refine sum_congr rfl fun l₁ hl₁ => ?_
    rw [commOp_sum_right, sum_eq_single l₁]
    · intro l₂ hl₂ hne
      have hjl₂ : j ≠ l₂ := (ne_of_mem_erase (mem_of_mem_erase hl₂)).symm
      have hl₁k : l₁ ≠ k := ne_of_mem_erase hl₁
      exact commOp_gaudinPair_disjoint sys p hjk hjl₂ hl₁k hne.symm
    · intro hnot; exact (hnot hl₁).elim
  have h_three :
      (∑ l ∈ U, commOp (gaudinPair sys p j l) (gaudinPair sys p k j)) +
        (∑ l ∈ U, commOp (gaudinPair sys p j k) (gaudinPair sys p k l)) +
        (∑ l ∈ U, commOp (gaudinPair sys p j l) (gaudinPair sys p k l)) = 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun l hl => ?_
    have hkl : k ≠ l := (ne_of_mem_erase hl).symm
    have hjl : j ≠ l := (ne_of_mem_erase (mem_of_mem_erase hl)).symm
    exact commOp_three_site_zero sys p hp hjk hjl hkl
  simp only [commOp_add_left, commOp_add_right, commOp_gaudinSingle0_ne sys p hjk,
    h_s_U, h_U_s, h_U_U, zero_add, add_zero]
  rw [commOp_sum_left, commOp_sum_right]
  have h_two := commOp_two_site_zero sys p hp hjk
  calc _ = (commOp (gaudinSingle0 sys p j) (gaudinPair sys p k j) +
              commOp (gaudinPair sys p j k) (gaudinSingle0 sys p k) +
              commOp (gaudinPair sys p j k) (gaudinPair sys p k j)) +
            ((∑ l ∈ U, commOp (gaudinPair sys p j l) (gaudinPair sys p k j)) +
              (∑ l ∈ U, commOp (gaudinPair sys p j k) (gaudinPair sys p k l)) +
              (∑ l ∈ U, commOp (gaudinPair sys p j l) (gaudinPair sys p k l))) := by abel
    _ = 0 := by rw [h_two, h_three, add_zero]

/-- Mutual commutativity of the generalized Gaudin operators $Q_j^+$ (Section 3, Eq. (5) and
line 172):
$$[Q_j^+, Q_k^+] = 0 \quad \text{for all } j, k \in \{1, \dots, L\}.$$ -/
theorem comm_gaudinPlus (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j k : Fin L) :
    gaudinPlus sys p j * gaudinPlus sys p k =
      gaudinPlus sys p k * gaudinPlus sys p j := by
  rw [← commOp_eq_zero_iff]
  by_cases hjk : j = k
  · subst hjk; exact commOp_self _
  rw [gaudinPlus_def, gaudinPlus_def, commOp_add_left, commOp_add_right, commOp_add_right,
    commOp_S_ne sys hjk .z .z, zero_add,
    (commOp_eq_zero_iff _ _).mpr (comm_gaudinBathCore sys p hp j k), add_zero]
  exact commOp_S_z_gaudinBathCore_cancel sys p hjk

/-- Mutual commutativity of the generalized Gaudin operators $Q_j^-$ (Section 3, Eq. (5) and
line 172):
$$[Q_j^-, Q_k^-] = 0 \quad \text{for all } j, k \in \{1, \dots, L\}.$$ -/
theorem comm_gaudinMinus (sys : CentralSpinSystem L A)
    (p : ModelParams L) (hp : p.WellFormed) (j k : Fin L) :
    gaudinMinus sys p j * gaudinMinus sys p k =
      gaudinMinus sys p k * gaudinMinus sys p j := by
  rw [← commOp_eq_zero_iff]
  by_cases hjk : j = k
  · subst hjk; exact commOp_self _
  rw [gaudinMinus_def, gaudinMinus_def, commOp_add_left, commOp_add_right, commOp_add_right,
    commOp_neg_left, commOp_neg_right, commOp_neg_left, commOp_neg_right, neg_neg,
    commOp_S_ne sys hjk .z .z, zero_add,
    (commOp_eq_zero_iff _ _).mpr (comm_gaudinBathCore sys p hp j k), add_zero,
    ← neg_add, commOp_S_z_gaudinBathCore_cancel sys p hjk, neg_zero]

end Papers.arxiv_2303_17837
