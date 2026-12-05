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

/-!
# Central Spin-$1/2$ Algebra, Unitary Sign Symmetries, and $\pm E$ Spectrum Pairing

This module formalizes the central spin-$1/2$ operator algebra and the unitary coupling-sign
symmetries of the $XY$ central spin Hamiltonian from Section 2 (and the Section 4 $\pm E$ spectrum
pairing deduction) of W. J. P. van Tonder and J. Links, *"Supersymmetry and integrability for a
class of $XY$ central spin models"*, `arXiv:2303.17837v1`:

1. **Central spin-$1/2$ product and ladder operator identities**: pairwise products
   $S_0^\alpha S_0^\beta = \frac{i}{2}\varepsilon^{\alpha\beta\gamma} S_0^\gamma$, nilpotency
   $(S_0^\pm)^2 = 0$, chirality $S_0^z S_0^\pm = \pm \frac{1}{2} S_0^\pm = -S_0^\pm S_0^z$, and
   projection relations $S_0^\mp S_0^\pm = \frac{1}{2}I \mp S_0^z$.
2. **Unitary coupling-sign symmetries and $\pm E$ spectrum pairing**: conjugation by the central
   spin reflections $U_\alpha = 2 S_0^\alpha$ negates the corresponding coupling parameters in
   $H$ and pairs every energy eigenvalue $E$ of $H(B^x, B^y, B^z, X, Y)$ with $-E$ of
   $H(B^x, B^y, -B^z, X, Y)$ sharing $\mu^2 = (B^z / 2)^2$.
-/

public section

namespace Papers.arxiv_2303_17837

open Complex BigOperators Finset

variable {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-! ## Section 2.1: Central Spin-$1/2$ Product and Ladder Identities -/

private lemma eq_half_smul_of_sub_of_add_eq_zero {x y z : A}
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

/-- Central spin-$1/2$ product $S_0^x S_0^y = \frac{i}{2} S_0^z$. -/
theorem S0_x_mul_y (sys : CentralSpinSystem L A) :
    sys.S0 .x * sys.S0 .y = ((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S0 .z) := by
  apply eq_half_smul_of_sub_of_add_eq_zero
  · have h := sys.comm_S0 .x .y
    rw [sum_spinAxis] at h
    simpa using h
  · exact sys.S0_anticomm (by decide)

/-- Central spin-$1/2$ product $S_0^y S_0^x = -\frac{i}{2} S_0^z$. -/
theorem S0_y_mul_x (sys : CentralSpinSystem L A) :
    sys.S0 .y * sys.S0 .x = -(((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S0 .z)) := by
  rw [eq_neg_of_add_eq_zero_right (sys.S0_anticomm (by decide : SpinAxis.x ≠ .y)), S0_x_mul_y]

/-- Central spin-$1/2$ product $S_0^y S_0^z = \frac{i}{2} S_0^x$. -/
theorem S0_y_mul_z (sys : CentralSpinSystem L A) :
    sys.S0 .y * sys.S0 .z = ((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S0 .x) := by
  apply eq_half_smul_of_sub_of_add_eq_zero
  · have h := sys.comm_S0 .y .z
    rw [sum_spinAxis] at h
    simpa using h
  · exact sys.S0_anticomm (by decide)

/-- Central spin-$1/2$ product $S_0^z S_0^y = -\frac{i}{2} S_0^x$. -/
theorem S0_z_mul_y (sys : CentralSpinSystem L A) :
    sys.S0 .z * sys.S0 .y = -(((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S0 .x)) := by
  rw [eq_neg_of_add_eq_zero_right (sys.S0_anticomm (by decide : SpinAxis.y ≠ .z)), S0_y_mul_z]

/-- Central spin-$1/2$ product $S_0^z S_0^x = \frac{i}{2} S_0^y$. -/
theorem S0_z_mul_x (sys : CentralSpinSystem L A) :
    sys.S0 .z * sys.S0 .x = ((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S0 .y) := by
  apply eq_half_smul_of_sub_of_add_eq_zero
  · have h := sys.comm_S0 .z .x
    rw [sum_spinAxis] at h
    simpa using h
  · exact sys.S0_anticomm (by decide)

/-- Central spin-$1/2$ product $S_0^x S_0^z = -\frac{i}{2} S_0^y$. -/
theorem S0_x_mul_z (sys : CentralSpinSystem L A) :
    sys.S0 .x * sys.S0 .z = -(((1 / 2 : ℝ) : ℂ) • (Complex.I • sys.S0 .y)) := by
  rw [eq_neg_of_add_eq_zero_right (sys.S0_anticomm (by decide : SpinAxis.z ≠ .x)), S0_z_mul_x]

/-- Nilpotency of the central spin raising operator: $(S_0^+)^2 = 0$. -/
@[simp]
theorem centralPlus_mul_self (sys : CentralSpinSystem L A) :
    centralPlus sys * centralPlus sys = 0 := by
  have hanti : sys.S0 .x * sys.S0 .y + sys.S0 .y * sys.S0 .x = 0 :=
    sys.S0_anticomm (by decide)
  calc centralPlus sys * centralPlus sys
      = sys.S0 .x * sys.S0 .x +
          Complex.I • (sys.S0 .x * sys.S0 .y + sys.S0 .y * sys.S0 .x) +
          (Complex.I * Complex.I) • (sys.S0 .y * sys.S0 .y) := by
        rw [centralPlus_def]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
        abel
    _ = 0 := by
        rw [hanti, smul_zero, add_zero, sys.S0_sq .x, sys.S0_sq .y, Complex.I_mul_I,
          neg_one_smul, add_neg_cancel]

/-- Nilpotency of the central spin lowering operator: $(S_0^-)^2 = 0$. -/
@[simp]
theorem centralMinus_mul_self (sys : CentralSpinSystem L A) :
    centralMinus sys * centralMinus sys = 0 := by
  have hanti : sys.S0 .x * sys.S0 .y + sys.S0 .y * sys.S0 .x = 0 :=
    sys.S0_anticomm (by decide)
  calc centralMinus sys * centralMinus sys
      = sys.S0 .x * sys.S0 .x -
          Complex.I • (sys.S0 .x * sys.S0 .y + sys.S0 .y * sys.S0 .x) +
          (Complex.I * Complex.I) • (sys.S0 .y * sys.S0 .y) := by
        rw [centralMinus_def]
        simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
        abel
    _ = 0 := by
        rw [hanti, smul_zero, sub_zero, sys.S0_sq .x, sys.S0_sq .y, Complex.I_mul_I,
          neg_one_smul, add_neg_cancel]

/-- Left action of $S_0^z$ on $S_0^+$: $S_0^z S_0^+ = \frac{1}{2} S_0^+$. -/
theorem S0_z_mul_centralPlus (sys : CentralSpinSystem L A) :
    sys.S0 .z * centralPlus sys = ((1 / 2 : ℝ) : ℂ) • centralPlus sys := by
  rw [centralPlus_def, mul_add, mul_smul_comm, S0_z_mul_x, S0_z_mul_y, smul_neg,
    smul_comm Complex.I ((1 / 2 : ℝ) : ℂ), smul_smul Complex.I Complex.I, Complex.I_mul_I,
    neg_one_smul, smul_neg, neg_neg, smul_add, add_comm]

/-- Right action of $S_0^z$ on $S_0^+$: $S_0^+ S_0^z = -\frac{1}{2} S_0^+$. -/
theorem centralPlus_mul_S0_z (sys : CentralSpinSystem L A) :
    centralPlus sys * sys.S0 .z = -(((1 / 2 : ℝ) : ℂ) • centralPlus sys) := by
  rw [centralPlus_def, add_mul, smul_mul_assoc, S0_x_mul_z, S0_y_mul_z,
    smul_comm Complex.I ((1 / 2 : ℝ) : ℂ), smul_smul Complex.I Complex.I, Complex.I_mul_I,
    neg_one_smul, smul_neg, smul_add]
  abel

/-- Left action of $S_0^z$ on $S_0^-$: $S_0^z S_0^- = -\frac{1}{2} S_0^-$. -/
theorem S0_z_mul_centralMinus (sys : CentralSpinSystem L A) :
    sys.S0 .z * centralMinus sys = -(((1 / 2 : ℝ) : ℂ) • centralMinus sys) := by
  rw [centralMinus_def, mul_sub, mul_smul_comm, S0_z_mul_x, S0_z_mul_y, smul_neg,
    smul_comm Complex.I ((1 / 2 : ℝ) : ℂ), smul_smul Complex.I Complex.I, Complex.I_mul_I,
    neg_one_smul, smul_neg, neg_neg, smul_sub]
  abel

/-- Right action of $S_0^z$ on $S_0^-$: $S_0^- S_0^z = \frac{1}{2} S_0^-$. -/
theorem centralMinus_mul_S0_z (sys : CentralSpinSystem L A) :
    centralMinus sys * sys.S0 .z = ((1 / 2 : ℝ) : ℂ) • centralMinus sys := by
  rw [centralMinus_def, sub_mul, smul_mul_assoc, S0_x_mul_z, S0_y_mul_z,
    smul_comm Complex.I ((1 / 2 : ℝ) : ℂ), smul_smul Complex.I Complex.I, Complex.I_mul_I,
    neg_one_smul, smul_neg, smul_sub]
  abel

/-- Anticommutation of $S_0^z$ with $S_0^+$: $S_0^z S_0^+ = -S_0^+ S_0^z$. -/
theorem S0_z_mul_centralPlus_eq_neg (sys : CentralSpinSystem L A) :
    sys.S0 .z * centralPlus sys = -(centralPlus sys * sys.S0 .z) := by
  rw [S0_z_mul_centralPlus, centralPlus_mul_S0_z, neg_neg]

/-- Anticommutation of $S_0^z$ with $S_0^-$: $S_0^z S_0^- = -S_0^- S_0^z$. -/
theorem S0_z_mul_centralMinus_eq_neg (sys : CentralSpinSystem L A) :
    sys.S0 .z * centralMinus sys = -(centralMinus sys * sys.S0 .z) := by
  rw [S0_z_mul_centralMinus, centralMinus_mul_S0_z]

/-- Product $S_0^- S_0^+ = \frac{1}{2}I - S_0^z$. -/
theorem centralMinus_mul_centralPlus (sys : CentralSpinSystem L A) :
    centralMinus sys * centralPlus sys = ((1 / 2 : ℝ) : ℂ) • (1 : A) - sys.S0 .z := by
  have hcomm := sys.comm_S0 .x .y
  rw [sum_spinAxis] at hcomm
  simp only [leviCivita_self_outer, leviCivita_self_right, leviCivita_x_y_z,
    Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul] at hcomm
  calc centralMinus sys * centralPlus sys
      = (sys.S0 .x * sys.S0 .x - (Complex.I * Complex.I) • (sys.S0 .y * sys.S0 .y)) +
          Complex.I • (sys.S0 .x * sys.S0 .y - sys.S0 .y * sys.S0 .x) := by
        rw [centralMinus_def, centralPlus_def]
        simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
        abel
    _ = ((1 / 2 : ℝ) : ℂ) • (1 : A) - sys.S0 .z := by
        rw [hcomm, sys.S0_sq .x, sys.S0_sq .y, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
          ← add_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        push_cast
        norm_num
        abel

/-- Product $S_0^+ S_0^- = \frac{1}{2}I + S_0^z$. -/
theorem centralPlus_mul_centralMinus (sys : CentralSpinSystem L A) :
    centralPlus sys * centralMinus sys = ((1 / 2 : ℝ) : ℂ) • (1 : A) + sys.S0 .z := by
  have hcomm := sys.comm_S0 .x .y
  rw [sum_spinAxis] at hcomm
  simp only [leviCivita_self_outer, leviCivita_self_right, leviCivita_x_y_z,
    Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul] at hcomm
  calc centralPlus sys * centralMinus sys
      = (sys.S0 .x * sys.S0 .x - (Complex.I * Complex.I) • (sys.S0 .y * sys.S0 .y)) -
          Complex.I • (sys.S0 .x * sys.S0 .y - sys.S0 .y * sys.S0 .x) := by
        rw [centralPlus_def, centralMinus_def]
        simp only [add_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul]
        abel
    _ = ((1 / 2 : ℝ) : ℂ) • (1 : A) + sys.S0 .z := by
        rw [hcomm, sys.S0_sq .x, sys.S0_sq .y, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
          ← add_smul, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
        push_cast
        norm_num

/-- Anticommutator $\{S_0^-, S_0^+\} = I$. -/
theorem centralMinus_mul_centralPlus_add (sys : CentralSpinSystem L A) :
    centralMinus sys * centralPlus sys + centralPlus sys * centralMinus sys = 1 := by
  rw [centralMinus_mul_centralPlus, centralPlus_mul_centralMinus]
  calc (((1 / 2 : ℝ) : ℂ) • (1 : A) - sys.S0 .z) + (((1 / 2 : ℝ) : ℂ) • (1 : A) + sys.S0 .z)
      = (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • (1 : A) := by rw [add_smul]; abel
    _ = 1 := by push_cast; norm_num

/-- Commutator $[S_0^+, S_0^-] = 2 S_0^z$. -/
theorem centralPlus_mul_centralMinus_sub (sys : CentralSpinSystem L A) :
    centralPlus sys * centralMinus sys - centralMinus sys * centralPlus sys =
      (2 : ℂ) • sys.S0 .z := by
  rw [centralPlus_mul_centralMinus, centralMinus_mul_centralPlus]
  calc (((1 / 2 : ℝ) : ℂ) • (1 : A) + sys.S0 .z) - (((1 / 2 : ℝ) : ℂ) • (1 : A) - sys.S0 .z)
      = ((1 : ℂ) + (1 : ℂ)) • sys.S0 .z := by rw [add_smul, one_smul]; abel
    _ = (2 : ℂ) • sys.S0 .z := by norm_num

/-! ## Section 2.2: Unitary Coupling-Sign Symmetries and $\pm E$ Spectrum Pairing -/

/-- The central spin reflection operator $U_\alpha = 2 S_0^\alpha$ satisfying $U_\alpha^2 = I$. -/
def centralReflection (sys : CentralSpinSystem L A) (a : SpinAxis) : A :=
  (2 : ℂ) • sys.S0 a

theorem centralReflection_def (sys : CentralSpinSystem L A) (a : SpinAxis) :
    centralReflection sys a = (2 : ℂ) • sys.S0 a := by rfl

/-- Each central spin reflection $U_\alpha = 2 S_0^\alpha$ is an involution: $U_\alpha^2 = I$. -/
@[simp]
theorem centralReflection_mul_self (sys : CentralSpinSystem L A) (a : SpinAxis) :
    centralReflection sys a * centralReflection sys a = 1 := by
  rw [centralReflection_def, smul_mul_smul_comm, sys.S0_sq a, smul_smul]
  push_cast
  norm_num

/-- The central spin operator $S_0^\alpha$ commutes with every bath spin operator $S_j^\beta$. -/
theorem S0_mul_S (sys : CentralSpinSystem L A) (a b : SpinAxis) (j : Fin L) :
    sys.S0 a * sys.S j b = sys.S j b * sys.S0 a :=
  sub_eq_zero.mp (sys.comm_S0_S a b j)

private lemma centralReflection_conj_S0_same (sys : CentralSpinSystem L A) (a : SpinAxis) :
    centralReflection sys a * sys.S0 a * centralReflection sys a = sys.S0 a := by
  have hcomm : centralReflection sys a * sys.S0 a = sys.S0 a * centralReflection sys a := by
    rw [centralReflection_def, smul_mul_assoc, mul_smul_comm]
  rw [hcomm, mul_assoc, centralReflection_mul_self, mul_one]

private lemma centralReflection_conj_S0_ne (sys : CentralSpinSystem L A) {a b : SpinAxis}
    (hab : a ≠ b) :
    centralReflection sys a * sys.S0 b * centralReflection sys a = -sys.S0 b := by
  have hanti : sys.S0 a * sys.S0 b = -(sys.S0 b * sys.S0 a) :=
    eq_neg_of_add_eq_zero_left (sys.S0_anticomm hab)
  have hU : centralReflection sys a * sys.S0 b = -(sys.S0 b * centralReflection sys a) := by
    rw [centralReflection_def, smul_mul_assoc, hanti, mul_smul_comm, smul_neg]
  calc centralReflection sys a * sys.S0 b * centralReflection sys a
      = -(sys.S0 b * (centralReflection sys a * centralReflection sys a)) := by
        rw [hU, neg_mul, mul_assoc]
    _ = -sys.S0 b := by rw [centralReflection_mul_self, mul_one]

private lemma centralReflection_mul_S (sys : CentralSpinSystem L A)
    (a b : SpinAxis) (j : Fin L) :
    centralReflection sys a * sys.S j b = sys.S j b * centralReflection sys a := by
  rw [centralReflection_def, smul_mul_assoc, S0_mul_S, mul_smul_comm]

private lemma centralReflection_conj_S0_mul_S (sys : CentralSpinSystem L A)
    (a b : SpinAxis) (j : Fin L) :
    centralReflection sys a * (sys.S0 b * sys.S j b) * centralReflection sys a =
      (centralReflection sys a * sys.S0 b * centralReflection sys a) * sys.S j b := by
  calc centralReflection sys a * (sys.S0 b * sys.S j b) * centralReflection sys a
      = (centralReflection sys a * sys.S0 b) * (sys.S j b * centralReflection sys a) := by
        simp only [mul_assoc]
    _ = (centralReflection sys a * sys.S0 b) * (centralReflection sys a * sys.S j b) := by
        rw [centralReflection_mul_S]
    _ = (centralReflection sys a * sys.S0 b * centralReflection sys a) * sys.S j b := by
        simp only [mul_assoc]

/-- Conjugating $H$ by $U_z = 2 S_0^z$ negates the transverse couplings $B^x, B^y, X_j, Y_j$ while
preserving $B^z$ (Section 2, line 114; Section 4, line 309). -/
theorem centralReflection_z_conj_hamiltonian
    (sys : CentralSpinSystem L A) (c : CouplingParams L) :
    centralReflection sys .z * hamiltonian sys c * centralReflection sys .z =
      hamiltonian sys ⟨-c.Bx, -c.By, c.Bz, fun j => -c.X j, fun j => -c.Y j⟩ := by
  have hx := centralReflection_conj_S0_ne sys (by decide : SpinAxis.z ≠ .x)
  have hy := centralReflection_conj_S0_ne sys (by decide : SpinAxis.z ≠ .y)
  have hz := centralReflection_conj_S0_same sys .z
  rw [hamiltonian_def, hamiltonian_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    centralReflection_conj_S0_mul_S, hx, hy, hz]
  push_cast
  simp [neg_mul, neg_smul, smul_neg]

/-- Reversing the transverse couplings $(B^x, B^y, X_j, Y_j)$ while keeping $B^z$ fixed equals
$-H(B^x, B^y, -B^z, X, Y)$. -/
theorem hamiltonian_neg_transverse_eq_neg (sys : CentralSpinSystem L A) (c : CouplingParams L) :
    hamiltonian sys ⟨-c.Bx, -c.By, c.Bz, fun j => -c.X j, fun j => -c.Y j⟩ =
      -hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩ := by
  rw [hamiltonian_def, hamiltonian_def]
  push_cast
  simp only [neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-- Conjugating $H(B^x, B^y, B^z, X, Y)$ by $U_z = 2 S_0^z$ yields $-H(B^x, B^y, -B^z, X, Y)$
(Section 4, line 309). -/
theorem centralReflection_z_conj_hamiltonian_eq_neg
    (sys : CentralSpinSystem L A) (c : CouplingParams L) :
    centralReflection sys .z * hamiltonian sys c * centralReflection sys .z =
      -hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩ := by
  rw [centralReflection_z_conj_hamiltonian, hamiltonian_neg_transverse_eq_neg]

/-- Conjugating $H$ by $U_x = 2 S_0^x$ negates $B^y, B^z, Y_j$ while preserving $B^x, X_j$. -/
theorem centralReflection_x_conj_hamiltonian
    (sys : CentralSpinSystem L A) (c : CouplingParams L) :
    centralReflection sys .x * hamiltonian sys c * centralReflection sys .x =
      hamiltonian sys ⟨c.Bx, -c.By, -c.Bz, c.X, fun j => -c.Y j⟩ := by
  have hx := centralReflection_conj_S0_same sys .x
  have hy := centralReflection_conj_S0_ne sys (by decide : SpinAxis.x ≠ .y)
  have hz := centralReflection_conj_S0_ne sys (by decide : SpinAxis.x ≠ .z)
  rw [hamiltonian_def, hamiltonian_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    centralReflection_conj_S0_mul_S, hx, hy, hz]
  push_cast
  simp [neg_mul, neg_smul, smul_neg]

/-- Conjugating $H$ by $U_y = 2 S_0^y$ negates $B^x, B^z, X_j$ while preserving $B^y, Y_j$. -/
theorem centralReflection_y_conj_hamiltonian
    (sys : CentralSpinSystem L A) (c : CouplingParams L) :
    centralReflection sys .y * hamiltonian sys c * centralReflection sys .y =
      hamiltonian sys ⟨-c.Bx, c.By, -c.Bz, fun j => -c.X j, c.Y⟩ := by
  have hx := centralReflection_conj_S0_ne sys (by decide : SpinAxis.y ≠ .x)
  have hy := centralReflection_conj_S0_same sys .y
  have hz := centralReflection_conj_S0_ne sys (by decide : SpinAxis.y ≠ .z)
  rw [hamiltonian_def, hamiltonian_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    centralReflection_conj_S0_mul_S, hx, hy, hz]
  push_cast
  simp [neg_mul, neg_smul, smul_neg]

theorem smul_comm_of_tower {V : Type*} [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] (a : A) (z : ℂ) (v : V) :
    a • (z • v) = z • (a • v) := by
  calc a • (z • v) = a • ((z • (1 : A)) • v) := by rw [smul_assoc, one_smul]
    _ = (a * (z • (1 : A))) • v := (mul_smul a (z • (1 : A)) v).symm
    _ = (z • a) • v := by rw [mul_smul_comm, mul_one]
    _ = z • (a • v) := smul_assoc z a v

/-- **Central-reflection $\pm E$ pairing theorem** (Section 2, line 114; Section 4, line 309):
if $\psi \in V$ is an eigenstate of $H(B^x, B^y, B^z, X, Y)$ with eigenvalue $E$, then
$U_z \psi = 2 S_0^z \psi$ is an eigenstate of $H(B^x, B^y, -B^z, X, Y)$ with eigenvalue $-E$,
both Hamiltonians share the same squared parameter $\mu^2 = (\pm B^z / 2)^2$, and $U_z \psi \ne 0$
whenever $\psi \ne 0$ (see `qubit_spectrum_pairing_neg_eigenvalue` in `QubitModel.lean` for
same-Hamiltonian $E \leftrightarrow -E$ pairing via the anti-linear PT involution $\Theta$). -/
theorem spectrum_pairing_neg_eigenvalue {V : Type*} [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] (sys : CentralSpinSystem L A) (c : CouplingParams L)
    (ψ : V) (E : ℂ) (hψ : hamiltonian sys c • ψ = E • ψ) :
    hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩ • (centralReflection sys .z • ψ) =
      (-E) • (centralReflection sys .z • ψ) ∧
      (-c.Bz / 2) ^ 2 = (c.Bz / 2) ^ 2 ∧
      (ψ ≠ 0 → centralReflection sys .z • ψ ≠ 0) := by
  refine ⟨?_, by ring, ?_⟩
  · have hconj : hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩ * centralReflection sys .z =
        -(centralReflection sys .z * hamiltonian sys c) := by
      calc hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩ * centralReflection sys .z
          = -((-hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩) * centralReflection sys .z) := by
            rw [neg_mul, neg_neg]
        _ = -(centralReflection sys .z * hamiltonian sys c *
              (centralReflection sys .z * centralReflection sys .z)) := by
            rw [← centralReflection_z_conj_hamiltonian_eq_neg, mul_assoc]
        _ = -(centralReflection sys .z * hamiltonian sys c) := by
            rw [centralReflection_mul_self, mul_one]
    calc hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩ • (centralReflection sys .z • ψ)
        = (hamiltonian sys ⟨c.Bx, c.By, -c.Bz, c.X, c.Y⟩ * centralReflection sys .z) • ψ :=
          (mul_smul _ _ _).symm
      _ = -(centralReflection sys .z • (hamiltonian sys c • ψ)) := by
          rw [hconj, neg_smul, mul_smul]
      _ = (-E) • (centralReflection sys .z • ψ) := by
          rw [hψ, smul_comm_of_tower, neg_smul]
  · intro hne hz
    apply hne
    calc ψ = (1 : A) • ψ := (one_smul A ψ).symm
      _ = (centralReflection sys .z * centralReflection sys .z) • ψ := by
          rw [centralReflection_mul_self]
      _ = centralReflection sys .z • (centralReflection sys .z • ψ) := mul_smul _ _ _
      _ = 0 := by rw [hz, smul_zero]

end Papers.arxiv_2303_17837
