module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Approximate Quantum Compiling for Quantum Simulation: A Tensor Network
   based approach", arXiv:2301.08609, https://arxiv.org/abs/2301.08609, DOI:
   https://doi.org/10.1145/3731251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08609.Defs
public import Papers.arxiv_2301_08609.Trotter

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact matrix exponentials and 3-CNOT two-site XYZ synthesis (Fig. 3, App. A)

This module proves the exact closed-form matrix exponentials for involutions, Pauli rotations
`R_x`, `R_y`, `R_z`, and the two-site XYZ evolution `exp(i (α S^x⊗S^x + β S^y⊗S^y + Δ S^z⊗S^z))`,
and establishes the exact 3-CNOT-block synthesis identity of Fig. 3 (`main.tex:120`) and
Appendix A (`main.tex:283`) of Robertson, Akhriev, Vala, and Zhuk (`arXiv:2301.08609`).

## Main results

* **Exact matrix exponentials of involutions & Pauli rotations**: `exp_smul_involution`,
  `exp_i_smul_involution`, `rotXMatrix_eq_exp`, `rotYMatrix_eq_exp`, `rotZMatrix_eq_exp`,
  `siteOp_exp`, `place_rotZGate_eq_siteOp`, `fieldHalfUnitary_eq_place_rotZ`, `rotZGate_mul`,
  and `exp_localTwoSiteTerm_apply`.
* **Exact 3-CNOT two-site XYZ synthesis (Fig. 3 `main.tex:120`, App. A `main.tex:283`)**:
  `fig3_three_cnot_local_identity` and `fig3_three_cnot_placed_identity` prove that three CNOT
  blocks `CU_{1→0}(φ, -π/2, θ, 0)`, `CU_{0→1}(0, 0, 0, λ)`, `CU_{1→0}(0, γ₁, π/2 + γ₀, 0)` with
  `θ = π/2 - Δ/2`, `φ = α/2 - π/2`, `λ = π/2 - β/2` realize
  `exp(-i π / 4) (R_z(γ₀) ⊗ R_z(γ₁)) exp(i (α S^x⊗S^x + β S^y⊗S^y + Δ S^z⊗S^z))`.
-/

public section

namespace Papers.arxiv_2301_08609

open Matrix Finset Cslib.Quantum NormedSpace

/-! ### Exact matrix exponentials for involutions, Pauli rotations, and two-site XYZ gates -/

private theorem involution_pow_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Epos Eneg : Matrix ι ι ℂ} (hsum : Epos + Eneg = 1)
    (hEp : Epos * P = Epos) (hEn : Eneg * P = -Eneg) (z : ℂ) (n : ℕ) :
    (z • P) ^ n = z ^ n • Epos + (-z) ^ n • Eneg := by
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
    calc (z • P) ^ (n + 1)
        = (z ^ n • Epos + (-z) ^ n • Eneg) * (z • P) := by rw [pow_succ, ih]
      _ = z • (z ^ n • (Epos * P)) + z • ((-z) ^ n • (Eneg * P)) := by
          rw [add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
      _ = z ^ (n + 1) • Epos + (-z) ^ (n + 1) • Eneg := by
          rw [hEp, hEn, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul, pow_succ, pow_succ]
          congr 1
          · congr 1; ring
          · congr 1; ring

private theorem involution_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = 1) (z : ℂ) (n : ℕ) :
    (z • P) ^ n =
      z ^ n • (((2 : ℂ)⁻¹) • (1 + P)) + (-z) ^ n • (((2 : ℂ)⁻¹) • (1 - P)) := by
  refine involution_pow_aux ?_ ?_ ?_ z n
  · rw [← smul_add]
    have h2 : (1 + P) + (1 - P) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp; ring
    rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  · rw [smul_mul_assoc, add_mul, one_mul, hP, add_comm]
  · rw [smul_mul_assoc, sub_mul, one_mul, hP, ← smul_neg, neg_sub]

private theorem matrix_exp_hasSum_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • A ^ n) := by
    let C : ℝ := 1 + ∑ r : ι, ∑ c : ι, ‖A r c‖
    have hC : 0 ≤ C := by positivity
    have hpow_le : ∀ n : ℕ, ∀ r c : ι, ‖(A ^ n) r c‖ ≤ C ^ n := by
      intro n
      induction n with
      | zero =>
        intro r c; rw [pow_zero, pow_zero, Matrix.one_apply]; split_ifs <;> simp
      | succ n ih =>
        intro r c
        rw [pow_succ, pow_succ, Matrix.mul_apply]
        calc
          ‖∑ k : ι, (A ^ n) r k * A k c‖ ≤ ∑ k : ι, ‖(A ^ n) r k * A k c‖ := norm_sum_le _ _
          _ ≤ ∑ k : ι, C ^ n * ‖A k c‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (ih r k) (norm_nonneg _)
          _ = C ^ n * ∑ k : ι, ‖A k c‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ C ^ n * C := by
              gcongr
              have hle : ∑ k : ι, ‖A k c‖ ≤ ∑ r' : ι, ∑ c' : ι, ‖A r' c'‖ :=
                Finset.sum_le_sum fun k _ =>
                  Finset.single_le_sum (fun c' _ => norm_nonneg (A k c')) (Finset.mem_univ c)
              linarith
    have hentry : ∀ i j : ι, Summable (fun n : ℕ => (((n.factorial : ℚ)⁻¹) • A ^ n) i j) := by
      intro i j
      refine Summable.of_norm_bounded (g := fun n : ℕ => C ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial C) fun n => ?_
      change ‖((n.factorial : ℚ)⁻¹ • (A ^ n) i j : ℂ)‖ ≤ C ^ n / (n.factorial : ℝ)
      rw [Rat.smul_def, norm_mul, Complex.norm_ratCast, abs_of_nonneg (by positivity),
        div_eq_inv_mul]
      push_cast
      exact mul_le_mul_of_nonneg_left (hpow_le n i j) (by positivity)
    exact Pi.summable.mpr fun i => Pi.summable.mpr fun j => hentry i j
  rw [NormedSpace.exp_eq_tsum_rat]
  exact hsum.hasSum

/-- Spectral projection formula for the matrix exponential of any involution `P` (`P * P = 1`):
`exp(z • P) = exp(z) • ((1 + P)/2) + exp(-z) • ((1 - P)/2)`. -/
theorem exp_smul_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = 1) (z : ℂ) :
    NormedSpace.exp (z • P) =
      Complex.exp z • (((2 : ℂ)⁻¹) • (1 + P)) +
        Complex.exp (-z) • (((2 : ℂ)⁻¹) • (1 - P)) := by
  set Epos : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • (1 + P)
  set Eneg : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • (1 - P)
  have hcz : ∀ w : ℂ, HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • w ^ n) (Complex.exp w) := by
    intro w
    have hs : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • w ^ n) (NormedSpace.exp w) := by
      have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) w
      have heq : (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • w ^ n) =
          fun n : ℕ => ((n.factorial : ℂ)⁻¹) • w ^ n := by
        funext n
        rw [Rat.smul_def, smul_eq_mul]
        push_cast
        rfl
      rw [heq]
      exact h1
    rwa [← Complex.exp_eq_exp_ℂ] at hs
  have h1 : HasSum (fun n : ℕ => (((n.factorial : ℚ)⁻¹) • z ^ n) • Epos)
      (Complex.exp z • Epos) :=
    (hcz z).smul_const Epos
  have h2 : HasSum (fun n : ℕ => (((n.factorial : ℚ)⁻¹) • (-z) ^ n) • Eneg)
      (Complex.exp (-z) • Eneg) :=
    (hcz (-z)).smul_const Eneg
  have h12 := h1.add h2
  have hterm : (fun n : ℕ => (((n.factorial : ℚ)⁻¹) • z ^ n) • Epos +
      (((n.factorial : ℚ)⁻¹) • (-z) ^ n) • Eneg) =
      fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (z • P) ^ n := by
    funext n
    rw [involution_pow hP z n, smul_add, smul_assoc, smul_assoc]
  rw [hterm] at h12
  exact (matrix_exp_hasSum_rat (z • P)).unique h12

/-- Euler formula for any matrix involution `P` (`P * P = 1`):
`exp(i θ • P) = cos(θ) • 1 + (i sin(θ)) • P`. -/
theorem exp_i_smul_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) =
      (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • P := by
  rw [exp_smul_involution hP (Complex.I * (θ : ℂ))]
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp_pos, hexp_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem pauliX_mul_self_mat : pauliX * pauliX = (1 : Matrix Bool Bool ℂ) := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliX_apply]

private theorem pauliY_mul_self_mat : pauliY * pauliY = (1 : Matrix Bool Bool ℂ) := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

private theorem pauliZ_mul_self_mat : pauliZ * pauliZ = (1 : Matrix Bool Bool ℂ) := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliZ_apply]

/-- `R_x(θ) = exp(-i θ S^x)`. -/
theorem rotXMatrix_eq_exp (θ : ℝ) :
    rotXMatrix θ = NormedSpace.exp (-(Complex.I * (θ : ℂ)) • spinX) := by
  have harg : -(Complex.I * (θ : ℂ)) • spinX =
      (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) • pauliX := by
    rw [spinX_eq, smul_smul]; congr 1; push_cast; ring
  rw [harg, exp_i_smul_involution pauliX_mul_self_mat (-(θ / 2)), Real.cos_neg, Real.sin_neg]
  ext b c
  cases b <;> cases c <;>
    simp [rotXMatrix_apply, pauliX_apply, Matrix.add_apply, Matrix.smul_apply]

/-- `R_y(θ) = exp(-i θ S^y)`. -/
theorem rotYMatrix_eq_exp (θ : ℝ) :
    rotYMatrix θ = NormedSpace.exp (-(Complex.I * (θ : ℂ)) • spinY) := by
  have harg : -(Complex.I * (θ : ℂ)) • spinY =
      (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) • pauliY := by
    rw [spinY_eq, smul_smul]; congr 1; push_cast; ring
  rw [harg, exp_i_smul_involution pauliY_mul_self_mat (-(θ / 2)), Real.cos_neg, Real.sin_neg]
  ext b c
  cases b <;> cases c <;>
    simp [rotYMatrix_apply, pauliY_apply, Matrix.add_apply, Matrix.smul_apply]
  · linear_combination -(Complex.sin ((θ : ℂ) / 2)) * Complex.I_sq
  · linear_combination (Complex.sin ((θ : ℂ) / 2)) * Complex.I_sq

/-- `R_z(θ) = exp(-i θ S^z)`. -/
theorem rotZMatrix_eq_exp (θ : ℝ) :
    rotZMatrix θ = NormedSpace.exp (-(Complex.I * (θ : ℂ)) • spinZ) := by
  have harg : -(Complex.I * (θ : ℂ)) • spinZ =
      (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZ := by
    rw [spinZ_eq, smul_smul]; congr 1; push_cast; ring
  rw [harg, exp_smul_involution pauliZ_mul_self_mat (-Complex.I * ((θ / 2 : ℝ) : ℂ))]
  ext b c
  cases b <;> cases c <;>
    simp [rotZMatrix_apply, pauliZ_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply] <;> ring

/-- Single-site lifting `siteOp L j` commutes with the matrix exponential. -/
theorem siteOp_exp (L : ℕ) (j : Fin L) (M : Matrix Bool Bool ℂ) :
    siteOp L j (NormedSpace.exp M) = NormedSpace.exp (siteOp L j M) := by
  have hcont : Continuous (siteOp L j) := by
    refine continuous_pi fun y => continuous_pi fun x => ?_
    change Continuous fun A : Matrix Bool Bool ℂ => siteOp L j A y x
    simp only [siteOp_apply]
    split_ifs
    · exact (continuous_apply (x j)).comp (continuous_apply (y j))
    · exact continuous_const
  let f : Matrix Bool Bool ℂ →+* Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
    { toFun := siteOp L j
      map_one' := siteOp_one L j
      map_mul' := fun A B => (siteOp_mul L j A B).symm
      map_zero' := by ext y x; simp [siteOp_apply]
      map_add' := by
        intro A B; ext y x; simp only [siteOp_apply, Matrix.add_apply]; split_ifs <;> simp }
  have h1 : HasSum (fun n : ℕ => f (((n.factorial : ℚ)⁻¹) • M ^ n))
      (f (NormedSpace.exp M)) :=
    (matrix_exp_hasSum_rat M).map f.toAddMonoidHom hcont
  have h2 : (fun n : ℕ => f (((n.factorial : ℚ)⁻¹) • M ^ n)) =
      fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (f M) ^ n := by
    funext n
    rw [map_rat_smul f, map_pow]
  rw [h2] at h1
  exact h1.tsum_eq.symm.trans (by rw [NormedSpace.exp_eq_tsum_rat]; rfl)

/-- Single-site placement of `rotZGate θ` equals `siteOp L j (rotZMatrix θ)`. -/
theorem place_rotZGate_eq_siteOp (L : ℕ) (j : Fin L) (θ : ℝ) :
    (place (singleWire j) (rotZGate θ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      siteOp L j (rotZMatrix θ) := by
  ext y x
  rw [place_apply, siteOp_apply]
  have hiff : (∀ k, (¬∃ i : Fin 1, singleWire j i = k) → y k = x k) ↔
      (∀ k, k ≠ j → y k = x k) := by
    constructor
    · intro h k hkj; exact h k fun ⟨i, hi⟩ => hkj (by simpa [singleWire_apply] using hi.symm)
    · intro h k hk; exact h k fun heq => hk ⟨0, by simpa [singleWire_apply] using heq.symm⟩
  by_cases hc : ∀ k, k ≠ j → y k = x k
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, rotZGate_apply]
    simp [Function.comp_apply, singleWire_apply]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-- `fieldHalfUnitary p j dt` equals the single-qubit Z-rotation `R_z(h_j dt / 2)` on site `j`. -/
theorem fieldHalfUnitary_eq_place_rotZ {L : ℕ} (p : XYZParams L) (j : Fin L) (dt : ℝ) :
    fieldHalfUnitary p j dt =
      (place (singleWire j) (rotZGate (p.field j * (dt / 2))) :
        Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [place_rotZGate_eq_siteOp, rotZMatrix_eq_exp, siteOp_exp, fieldHalfUnitary_eq]
  congr 1
  ext y x
  simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast; ring
  · ring

/-- Additivity of `rotZMatrix`: `R_z(α) R_z(β) = R_z(α + β)`. -/
theorem rotZMatrix_mul (α β : ℝ) : rotZMatrix α * rotZMatrix β = rotZMatrix (α + β) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, rotZMatrix_apply, ← Complex.exp_add] <;>
    congr 1 <;> ring

private theorem gate1_mul_apply (U V : Gate 1) (A B : Matrix Bool Bool ℂ)
    (hU : ∀ y x : Fin 1 → Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = A (y 0) (x 0))
    (hV : ∀ y x : Fin 1 → Bool,
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = B (y 0) (x 0))
    (y x : Fin 1 → Bool) :
    ((U * V : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = (A * B) (y 0) (x 0) := by
  change ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  exact Fintype.sum_equiv e
    (fun z => (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y z *
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z x)
    (fun b => A (y 0) b * B b (x 0))
    (fun z => by rw [hU, hV]; rfl)

/-- Additivity of `rotZGate`: `R_z(α) R_z(β) = R_z(α + β)`. -/
theorem rotZGate_mul (α β : ℝ) : rotZGate α * rotZGate β = rotZGate (α + β) := by
  apply Subtype.ext
  ext y x
  rw [gate1_mul_apply _ _ _ _ (rotZGate_apply α) (rotZGate_apply β), rotZMatrix_mul,
    rotZGate_apply]

/-- `R_x(0) = 1`. -/
theorem rotXGate_zero : rotXGate 0 = 1 := by
  apply Subtype.ext; ext y x
  rw [rotXGate_apply, rotXMatrix_apply]
  simp only [Submonoid.coe_one, Matrix.one_apply]
  have heq : (y 0 = x 0) ↔ (y = x) := by
    constructor
    · intro h; funext k; fin_cases k; exact h
    · intro h; exact congr_fun h 0
  by_cases h : y = x
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]; simp
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]; simp

/-- `R_y(0) = 1`. -/
theorem rotYGate_zero : rotYGate 0 = 1 := by
  apply Subtype.ext; ext y x
  rw [rotYGate_apply, rotYMatrix_apply]
  simp only [Submonoid.coe_one, Matrix.one_apply]
  have heq : (y 0 = x 0) ↔ (y = x) := by
    constructor
    · intro h; funext k; fin_cases k; exact h
    · intro h; exact congr_fun h 0
  by_cases h : y = x
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]; simp
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]; simp

/-- `R_z(0) = 1`. -/
theorem rotZGate_zero : rotZGate 0 = 1 := by
  apply Subtype.ext; ext y x
  rw [rotZGate_apply, rotZMatrix_apply]
  simp only [Submonoid.coe_one, Matrix.one_apply]
  have heq : (y 0 = x 0) ↔ (y = x) := by
    constructor
    · intro h; funext k; fin_cases k; exact h
    · intro h; exact congr_fun h 0
  by_cases h : y = x
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]; cases y 0 <;> simp
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]

/-- `eulerSingleQubit 0 0 0 = 1`. -/
theorem eulerSingleQubit_zero : eulerSingleQubit 0 0 0 = 1 := by
  rw [eulerSingleQubit_eq, rotZGate_zero, rotYGate_zero, one_mul, one_mul]

/-- Closed-form entry formula for the two-qubit XYZ evolution
`exp(i (α S^x⊗S^x + β S^y⊗S^y + Δ S^z⊗S^z))` (used in Fig. 3, `main.tex:120`). -/
theorem exp_localTwoSiteTerm_apply (α β Δ : ℝ) (y x : Fin 2 → Bool) :
    NormedSpace.exp (Complex.I • localTwoSiteTerm α β Δ) y x =
      if y 0 = y 1 then
        if y = x then
          Complex.exp (Complex.I * ((Δ / 4 : ℝ) : ℂ)) * (Real.cos ((α - β) / 4) : ℂ)
        else if y 0 = !x 0 ∧ y 1 = !x 1 then
          Complex.I * Complex.exp (Complex.I * ((Δ / 4 : ℝ) : ℂ)) *
            (Real.sin ((α - β) / 4) : ℂ)
        else 0
      else
        if y = x then
          Complex.exp (-Complex.I * ((Δ / 4 : ℝ) : ℂ)) * (Real.cos ((α + β) / 4) : ℂ)
        else if y 0 = !x 0 ∧ y 1 = !x 1 then
          Complex.I * Complex.exp (-Complex.I * ((Δ / 4 : ℝ) : ℂ)) *
            (Real.sin ((α + β) / 4) : ℂ)
        else 0 := by
  let XX : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := siteOp 2 0 pauliX * siteOp 2 1 pauliX
  let YY : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := siteOp 2 0 pauliY * siteOp 2 1 pauliY
  let ZZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := siteOp 2 0 pauliZ * siteOp 2 1 pauliZ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hXX_sq : XX * XX = 1 := by
    calc XX * XX = siteOp 2 0 pauliX * (siteOp 2 1 pauliX * siteOp 2 0 pauliX) *
          siteOp 2 1 pauliX := by simp only [XX, Matrix.mul_assoc]
      _ = siteOp 2 0 pauliX * (siteOp 2 0 pauliX * siteOp 2 1 pauliX) * siteOp 2 1 pauliX := by
          rw [(siteOp_commute_of_ne 2 h01.symm pauliX pauliX).eq]
      _ = (siteOp 2 0 pauliX * siteOp 2 0 pauliX) * (siteOp 2 1 pauliX * siteOp 2 1 pauliX) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [siteOp_mul, siteOp_mul, pauliX_mul_self_mat, siteOp_one, siteOp_one, one_mul]
  have hYY_sq : YY * YY = 1 := by
    calc YY * YY = siteOp 2 0 pauliY * (siteOp 2 1 pauliY * siteOp 2 0 pauliY) *
          siteOp 2 1 pauliY := by simp only [YY, Matrix.mul_assoc]
      _ = siteOp 2 0 pauliY * (siteOp 2 0 pauliY * siteOp 2 1 pauliY) * siteOp 2 1 pauliY := by
          rw [(siteOp_commute_of_ne 2 h01.symm pauliY pauliY).eq]
      _ = (siteOp 2 0 pauliY * siteOp 2 0 pauliY) * (siteOp 2 1 pauliY * siteOp 2 1 pauliY) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [siteOp_mul, siteOp_mul, pauliY_mul_self_mat, siteOp_one, siteOp_one, one_mul]
  have hZZ_sq : ZZ * ZZ = 1 := by
    calc ZZ * ZZ = siteOp 2 0 pauliZ * (siteOp 2 1 pauliZ * siteOp 2 0 pauliZ) *
          siteOp 2 1 pauliZ := by simp only [ZZ, Matrix.mul_assoc]
      _ = siteOp 2 0 pauliZ * (siteOp 2 0 pauliZ * siteOp 2 1 pauliZ) * siteOp 2 1 pauliZ := by
          rw [(siteOp_commute_of_ne 2 h01.symm pauliZ pauliZ).eq]
      _ = (siteOp 2 0 pauliZ * siteOp 2 0 pauliZ) * (siteOp 2 1 pauliZ * siteOp 2 1 pauliZ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [siteOp_mul, siteOp_mul, pauliZ_mul_self_mat, siteOp_one, siteOp_one, one_mul]
  have hneg_site : ∀ (i : Fin 2) (M : Matrix Bool Bool ℂ), siteOp 2 i (-M) = -siteOp 2 i M := by
    intro i M; ext u v; simp only [siteOp_apply, Matrix.neg_apply]; split_ifs <;> simp
  have hXY_comm : Commute XX YY := by
    rw [Commute, SemiconjBy]
    have hxy : pauliX * pauliY = -(pauliY * pauliX) := by
      ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliX_apply, pauliY_apply]
    calc XX * YY = (siteOp 2 0 (pauliX * pauliY)) * (siteOp 2 1 (pauliX * pauliY)) := by
          rw [← siteOp_mul, ← siteOp_mul]
          simp only [XX, YY, Matrix.mul_assoc]
          congr 1; rw [← Matrix.mul_assoc (siteOp 2 1 pauliX),
            (siteOp_commute_of_ne 2 h01.symm pauliX pauliY).eq, Matrix.mul_assoc]
      _ = (siteOp 2 0 (-(pauliY * pauliX))) * (siteOp 2 1 (-(pauliY * pauliX))) := by rw [hxy]
      _ = (siteOp 2 0 (pauliY * pauliX)) * (siteOp 2 1 (pauliY * pauliX)) := by
          rw [hneg_site, hneg_site, neg_mul_neg]
      _ = YY * XX := by
          rw [← siteOp_mul, ← siteOp_mul]
          simp only [XX, YY, Matrix.mul_assoc]
          congr 1; rw [← Matrix.mul_assoc (siteOp 2 1 pauliY),
            (siteOp_commute_of_ne 2 h01.symm pauliY pauliX).eq, Matrix.mul_assoc]
  have hXZ_comm : Commute XX ZZ := by
    rw [Commute, SemiconjBy]
    have hxz : pauliX * pauliZ = -(pauliZ * pauliX) := by
      ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply]
    calc XX * ZZ = (siteOp 2 0 (pauliX * pauliZ)) * (siteOp 2 1 (pauliX * pauliZ)) := by
          rw [← siteOp_mul, ← siteOp_mul]
          simp only [XX, ZZ, Matrix.mul_assoc]
          congr 1; rw [← Matrix.mul_assoc (siteOp 2 1 pauliX),
            (siteOp_commute_of_ne 2 h01.symm pauliX pauliZ).eq, Matrix.mul_assoc]
      _ = (siteOp 2 0 (-(pauliZ * pauliX))) * (siteOp 2 1 (-(pauliZ * pauliX))) := by rw [hxz]
      _ = (siteOp 2 0 (pauliZ * pauliX)) * (siteOp 2 1 (pauliZ * pauliX)) := by
          rw [hneg_site, hneg_site, neg_mul_neg]
      _ = ZZ * XX := by
          rw [← siteOp_mul, ← siteOp_mul]
          simp only [XX, ZZ, Matrix.mul_assoc]
          congr 1; rw [← Matrix.mul_assoc (siteOp 2 1 pauliZ),
            (siteOp_commute_of_ne 2 h01.symm pauliZ pauliX).eq, Matrix.mul_assoc]
  have hYZ_comm : Commute YY ZZ := by
    rw [Commute, SemiconjBy]
    have hyz : pauliY * pauliZ = -(pauliZ * pauliY) := by
      ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply, pauliZ_apply]
    calc YY * ZZ = (siteOp 2 0 (pauliY * pauliZ)) * (siteOp 2 1 (pauliY * pauliZ)) := by
          rw [← siteOp_mul, ← siteOp_mul]
          simp only [YY, ZZ, Matrix.mul_assoc]
          congr 1; rw [← Matrix.mul_assoc (siteOp 2 1 pauliY),
            (siteOp_commute_of_ne 2 h01.symm pauliY pauliZ).eq, Matrix.mul_assoc]
      _ = (siteOp 2 0 (-(pauliZ * pauliY))) * (siteOp 2 1 (-(pauliZ * pauliY))) := by rw [hyz]
      _ = (siteOp 2 0 (pauliZ * pauliY)) * (siteOp 2 1 (pauliZ * pauliY)) := by
          rw [hneg_site, hneg_site, neg_mul_neg]
      _ = ZZ * YY := by
          rw [← siteOp_mul, ← siteOp_mul]
          simp only [YY, ZZ, Matrix.mul_assoc]
          congr 1; rw [← Matrix.mul_assoc (siteOp 2 1 pauliZ),
            (siteOp_commute_of_ne 2 h01.symm pauliZ pauliY).eq, Matrix.mul_assoc]
  have hsite_smul : ∀ (i : Fin 2) (c : ℂ) (M : Matrix Bool Bool ℂ),
      siteOp 2 i (c • M) = c • siteOp 2 i M := by
    intro i c M; ext u v; simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hloc : Complex.I • localTwoSiteTerm α β Δ =
      (Complex.I * ((α / 4 : ℝ) : ℂ)) • XX + (Complex.I * ((β / 4 : ℝ) : ℂ)) • YY +
        (Complex.I * ((Δ / 4 : ℝ) : ℂ)) • ZZ := by
    rw [localTwoSiteTerm_eq, spinX_eq, spinY_eq, spinZ_eq]
    simp only [hsite_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    congr 1
    · congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hsplit : NormedSpace.exp (Complex.I • localTwoSiteTerm α β Δ) =
      NormedSpace.exp ((Complex.I * ((α / 4 : ℝ) : ℂ)) • XX) *
        NormedSpace.exp ((Complex.I * ((β / 4 : ℝ) : ℂ)) • YY) *
        NormedSpace.exp ((Complex.I * ((Δ / 4 : ℝ) : ℂ)) • ZZ) := by
    rw [hloc]
    have hc1 : Commute ((Complex.I * ((α / 4 : ℝ) : ℂ)) • XX +
        (Complex.I * ((β / 4 : ℝ) : ℂ)) • YY) ((Complex.I * ((Δ / 4 : ℝ) : ℂ)) • ZZ) :=
      Commute.add_left ((hXZ_comm.smul_left _).smul_right _) ((hYZ_comm.smul_left _).smul_right _)
    rw [Matrix.exp_add_of_commute _ _ hc1,
      Matrix.exp_add_of_commute _ _ ((hXY_comm.smul_left _).smul_right _)]
  rw [hsplit, exp_i_smul_involution hXX_sq (α / 4), exp_i_smul_involution hYY_sq (β / 4),
    exp_i_smul_involution hZZ_sq (Δ / 4)]
  have hXX_app : ∀ u v : Fin 2 → Bool,
      XX u v = if u 0 = !v 0 ∧ u 1 = !v 1 then 1 else 0 := by
    intro u v
    change (siteOp 2 0 pauliX * siteOp 2 1 pauliX) u v = _
    rw [siteOp_mul_siteOp_of_ne 2 h01]
    have hvac : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → u k = v k := fun k h0 h1 => by
      fin_cases k <;> contradiction
    rw [ite_eq_left hvac, pauliX_apply, pauliX_apply]
    cases u 0 <;> cases v 0 <;> cases u 1 <;> cases v 1 <;> simp
  have hYY_app : ∀ u v : Fin 2 → Bool,
      YY u v = if u 0 = !v 0 ∧ u 1 = !v 1 then (if u 0 = u 1 then -1 else 1) else 0 := by
    intro u v
    change (siteOp 2 0 pauliY * siteOp 2 1 pauliY) u v = _
    rw [siteOp_mul_siteOp_of_ne 2 h01]
    have hvac : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → u k = v k := fun k h0 h1 => by
      fin_cases k <;> contradiction
    rw [ite_eq_left hvac, pauliY_apply, pauliY_apply]
    cases u 0 <;> cases v 0 <;> cases u 1 <;> cases v 1 <;>
      simp [Complex.I_mul_I]
  have hZZ_app : ∀ u v : Fin 2 → Bool,
      ZZ u v = if u = v then (if u 0 = u 1 then 1 else -1) else 0 := by
    intro u v
    change (siteOp 2 0 pauliZ * siteOp 2 1 pauliZ) u v = _
    rw [siteOp_mul_siteOp_of_ne 2 h01]
    have hvac : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → u k = v k := fun k h0 h1 => by
      fin_cases k <;> contradiction
    rw [ite_eq_left hvac, pauliZ_apply, pauliZ_apply]
    have heq : (u = v) ↔ (u 0 = v 0 ∧ u 1 = v 1) := by
      rw [funext_iff, Fin.forall_fin_two]
    rw [ite_congr (propext heq) (fun _ => rfl) (fun _ => rfl)]
    cases u 0 <;> cases v 0 <;> cases u 1 <;> cases v 1 <;> simp
  have hexp_p : Complex.exp (Complex.I * ((Δ / 4 : ℝ) : ℂ)) =
      (Real.cos (Δ / 4) : ℂ) + Complex.I * (Real.sin (Δ / 4) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_m : Complex.exp (-Complex.I * ((Δ / 4 : ℝ) : ℂ)) =
      (Real.cos (Δ / 4) : ℂ) - Complex.I * (Real.sin (Δ / 4) : ℂ) := by
    have : -Complex.I * ((Δ / 4 : ℝ) : ℂ) = ((-(Δ / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcos_sub : (Real.cos ((α - β) / 4) : ℂ) =
      (Real.cos (α / 4) : ℂ) * (Real.cos (β / 4) : ℂ) +
        (Real.sin (α / 4) : ℂ) * (Real.sin (β / 4) : ℂ) := by
    have : (α - β) / 4 = α / 4 - β / 4 := by ring
    rw [this, Real.cos_sub]; push_cast; rfl
  have hsin_sub : (Real.sin ((α - β) / 4) : ℂ) =
      (Real.sin (α / 4) : ℂ) * (Real.cos (β / 4) : ℂ) -
        (Real.cos (α / 4) : ℂ) * (Real.sin (β / 4) : ℂ) := by
    have : (α - β) / 4 = α / 4 - β / 4 := by ring
    rw [this, Real.sin_sub]; push_cast; rfl
  have hcos_add : (Real.cos ((α + β) / 4) : ℂ) =
      (Real.cos (α / 4) : ℂ) * (Real.cos (β / 4) : ℂ) -
        (Real.sin (α / 4) : ℂ) * (Real.sin (β / 4) : ℂ) := by
    have : (α + β) / 4 = α / 4 + β / 4 := by ring
    rw [this, Real.cos_add]; push_cast; rfl
  have hsin_add : (Real.sin ((α + β) / 4) : ℂ) =
      (Real.sin (α / 4) : ℂ) * (Real.cos (β / 4) : ℂ) +
        (Real.cos (α / 4) : ℂ) * (Real.sin (β / 4) : ℂ) := by
    have : (α + β) / 4 = α / 4 + β / 4 := by ring
    rw [this, Real.sin_add]; push_cast; rfl
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hsum4 : ∀ f : (Fin 2 → Bool) → ℂ,
      ∑ z : Fin 2 → Bool, f z =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun z => (z 0, z 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun z => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [← Fintype.sum_equiv e.symm _ f (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
    ring
  have hne0 : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by decide
  have hne1 : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by decide
  have hne2 : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hne3 : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by decide
  have hne4 : (![false, true] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hne5 : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hy : y = ![y 0, y 1] := by funext k; fin_cases k <;> rfl
  have hx : x = ![x 0, x 1] := by funext k; fin_cases k <;> rfl
  rw [hy, hx]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
    simp only [Matrix.mul_apply, hsum4, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      hXX_app, hYY_app, hZZ_app, smul_eq_mul, hexp_p, hexp_m, hcos_sub, hsin_sub,
      hcos_add, hsin_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.not_false, Bool.not_true, and_true, and_false,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      hne0, hne1, hne2, hne3, hne4, hne5, hne0.symm, hne1.symm, hne2.symm,
      hne3.symm, hne4.symm, hne5.symm,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg]
  all_goals
    first
    | ring1
    | (ring_nf; simp only [Complex.I_sq, hI3]; ring1)

/-! ### Exact 3-CNOT synthesis of two-site XYZ unitaries with absorbed Z-fields (Fig. 3, App. A) -/

private theorem placedCnotBlock_local01_apply (t0 t1 t2 t3 : ℝ) (y x : Fin 2 → Bool) :
    ((placedCnotBlock (0 : Fin 2) 1 (by decide) ![t0, t1, t2, t3]).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (rotYMatrix t0 * rotZMatrix t1) (y 0) (x 0) *
        (rotZMatrix t2 * rotYMatrix t3) (y 1) (x 1 ^^ x 0) := by
  rw [placedCnotBlock_eq]
  change (place (pairWires (0 : Fin 2) 1 (by decide))
    (cnotBlockGate t0 t1 t2 t3) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x = _
  rw [place_apply]
  have hvac : ∀ j : Fin 2, (¬∃ i : Fin 2, pairWires (0 : Fin 2) 1 (by decide) i = j) →
      y j = x j := fun j hj => by
    fin_cases j
    · exact absurd ⟨0, pairWires_zero _ _ _⟩ hj
    · exact absurd ⟨1, pairWires_one _ _ _⟩ hj
  rw [ite_eq_left hvac]
  have hyc : y ∘ pairWires (0 : Fin 2) 1 (by decide) = y := by
    funext k; fin_cases k
    · exact congr_arg y (pairWires_zero _ _ _)
    · exact congr_arg y (pairWires_one _ _ _)
  have hxc : x ∘ pairWires (0 : Fin 2) 1 (by decide) = x := by
    funext k; fin_cases k
    · exact congr_arg x (pairWires_zero _ _ _)
    · exact congr_arg x (pairWires_one _ _ _)
  rw [hyc, hxc, cnotBlockGate_eq]
  change ((tensorGate1 (rotYGate t0 * rotZGate t1) (rotZGate t2 * rotYGate t3) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x = _
  rw [Matrix.mul_apply]
  let z0 : Fin 2 → Bool := Function.update x 1 (x 1 ^^ x 0)
  rw [Finset.sum_eq_single z0]
  · rw [Gate.cnot_apply, ite_eq_left rfl, mul_one, tensorGate1_apply,
      gate1_mul_apply _ _ _ _ (rotYGate_apply t0) (rotZGate_apply t1),
      gate1_mul_apply _ _ _ _ (rotZGate_apply t2) (rotYGate_apply t3)]
    simp [z0]
  · intro z _ hz
    rw [Gate.cnot_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ z0) h

private theorem placedCnotBlock_local10_apply (t0 t1 t2 t3 : ℝ) (y x : Fin 2 → Bool) :
    ((placedCnotBlock (1 : Fin 2) 0 (by decide) ![t0, t1, t2, t3]).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (rotZMatrix t2 * rotYMatrix t3) (y 0) (x 0 ^^ x 1) *
        (rotYMatrix t0 * rotZMatrix t1) (y 1) (x 1) := by
  rw [placedCnotBlock_eq]
  change (place (pairWires (1 : Fin 2) 0 (by decide))
    (cnotBlockGate t0 t1 t2 t3) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x = _
  rw [place_apply]
  have hvac : ∀ j : Fin 2, (¬∃ i : Fin 2, pairWires (1 : Fin 2) 0 (by decide) i = j) →
      y j = x j := fun j hj => by
    fin_cases j
    · exact absurd ⟨1, pairWires_one _ _ _⟩ hj
    · exact absurd ⟨0, pairWires_zero _ _ _⟩ hj
  rw [ite_eq_left hvac, cnotBlockGate_eq]
  change ((tensorGate1 (rotYGate t0 * rotZGate t1) (rotZGate t2 * rotYGate t3) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))
      (y ∘ pairWires 1 0 _) (x ∘ pairWires 1 0 _) = _
  rw [Matrix.mul_apply]
  let x' : Fin 2 → Bool := x ∘ pairWires (1 : Fin 2) 0 (by decide)
  let z0 : Fin 2 → Bool := Function.update x' 1 (x' 1 ^^ x' 0)
  rw [Finset.sum_eq_single z0]
  · rw [Gate.cnot_apply, ite_eq_left rfl, mul_one, tensorGate1_apply,
      gate1_mul_apply _ _ _ _ (rotYGate_apply t0) (rotZGate_apply t1),
      gate1_mul_apply _ _ _ _ (rotZGate_apply t2) (rotYGate_apply t3), mul_comm]
    simp [z0, x', Function.comp_apply]
  · intro z _ hz
    rw [Gate.cnot_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ z0) h

/-- **Exact 3-CNOT synthesis of a two-site XYZ unitary with absorbed Z-rotations**
(Fig. 3 `main.tex:120`, Fig. 8 `main.tex:173`, App. A `main.tex:283`):
with `θ = π/2 - Δ/2`, `φ = α/2 - π/2`, `λ = π/2 - β/2`, three CNOT blocks
`CU_{1→0}(φ, -π/2, θ, 0)`, `CU_{0→1}(0, 0, 0, λ)`, `CU_{1→0}(0, γ₁, π/2 + γ₀, 0)` exactly realize
`exp(-i π / 4) (R_z(γ₀) ⊗ R_z(γ₁)) exp(i (α S^x⊗S^x + β S^y⊗S^y + Δ S^z⊗S^z))`. -/
theorem fig3_three_cnot_local_identity (α β Δ γ₀ γ₁ : ℝ) :
    let θ := Real.pi / 2 - Δ / 2
    let φ := α / 2 - Real.pi / 2
    let lam := Real.pi / 2 - β / 2
    let b1 : PlacedGate 2 := placedCnotBlock (1 : Fin 2) 0 (by decide) ![φ, -(Real.pi / 2), θ, 0]
    let b2 : PlacedGate 2 := placedCnotBlock (0 : Fin 2) 1 (by decide) ![0, 0, 0, lam]
    let b3 : PlacedGate 2 := placedCnotBlock (1 : Fin 2) 0 (by decide) ![0, γ₁, Real.pi / 2 + γ₀, 0]
    (Circuit.matrix [b1, b2, b3] : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
        ((tensorGate1 (rotZGate γ₀) (rotZGate γ₁) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
          NormedSpace.exp (Complex.I • localTwoSiteTerm α β Δ)) := by
  intro θ φ lam b1 b2 b3
  have hrotY0 : rotYMatrix 0 = 1 := by
    ext b c; cases b <;> cases c <;> simp [rotYMatrix_apply]
  have hrotZ0 : rotZMatrix 0 = 1 := by
    ext b c; cases b <;> cases c <;> simp [rotZMatrix_apply]
  have hb3_app : ∀ y x : Fin 2 → Bool,
      (b3.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y 0 = (x 0 ^^ x 1) ∧ y 1 = x 1 then
          rotZMatrix γ₀ (y 0) (y 0) * rotZMatrix (Real.pi / 2) (y 0) (y 0) *
            rotZMatrix γ₁ (y 1) (y 1)
        else 0 := by
    intro y x
    rw [placedCnotBlock_local10_apply, hrotY0, mul_one, one_mul,
      show Real.pi / 2 + γ₀ = γ₀ + Real.pi / 2 by ring, ← rotZMatrix_mul]
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
      simp [rotZMatrix_apply]
  have hb2_app : ∀ y x : Fin 2 → Bool,
      (b2.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y 0 = x 0 then rotYMatrix lam (y 1) (x 1 ^^ x 0) else 0 := by
    intro y x
    rw [placedCnotBlock_local01_apply, hrotY0, hrotZ0, mul_one, one_mul]
    cases y 0 <;> cases x 0 <;> simp
  have hb1_app : ∀ y x : Fin 2 → Bool,
      (b1.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y 0 = (x 0 ^^ x 1) then
          rotZMatrix θ (y 0) (y 0) * rotYMatrix φ (y 1) (x 1) *
            rotZMatrix (-(Real.pi / 2)) (x 1) (x 1)
        else 0 := by
    intro y x
    rw [placedCnotBlock_local10_apply, hrotY0, mul_one, Matrix.mul_apply, Fintype.sum_bool]
    cases y 0 <;> cases x 0 <;> cases x 1 <;>
      simp [rotZMatrix_apply] <;> ring
  have hsum4 : ∀ f : (Fin 2 → Bool) → ℂ,
      ∑ z : Fin 2 → Bool, f z =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun z => (z 0, z 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun z => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [← Fintype.sum_equiv e.symm _ f (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
    ring
  set ep : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  have hep2 : ep ^ 2 = Complex.I := by
    rw [sq, ← Complex.exp_add]
    have : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  have hep3 : ep ^ 3 = Complex.I * ep := by rw [pow_succ, hep2, mul_comm]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hem : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = -Complex.I * ep := by
    have hmul : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * ep = 1 := by
      simp only [ep, ← Complex.exp_add]; simp
    calc Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
        = Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * (ep * (-Complex.I * ep)) := by
          have : ep * (-Complex.I * ep) = 1 := by
            calc ep * (-Complex.I * ep) = -Complex.I * ep ^ 2 := by ring
              _ = -Complex.I * Complex.I := by rw [hep2]
              _ = 1 := by simp [Complex.I_mul_I]
          rw [this, mul_one]
      _ = (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * ep) * (-Complex.I * ep) := by ring
      _ = -Complex.I * ep := by rw [hmul, one_mul]
  have hneg_pi4_p : Complex.exp (Complex.I * ((-(Real.pi / 2) / 2 : ℝ) : ℂ)) = -Complex.I * ep := by
    have : Complex.I * ((-(Real.pi / 2) / 2 : ℝ) : ℂ) = -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, hem]
  have hneg_pi4_m : Complex.exp (-Complex.I * ((-(Real.pi / 2) / 2 : ℝ) : ℂ)) = ep := by
    have : -Complex.I * ((-(Real.pi / 2) / 2 : ℝ) : ℂ) = Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
  have hpos_pi4_p : Complex.exp (Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) = ep := by
    have : Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) = Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
  have hpos_pi4_m : Complex.exp (-Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) = -Complex.I * ep := by
    have : -Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) = -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, hem]
  have hθp : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      ep * Complex.exp (-Complex.I * ((Δ / 4 : ℝ) : ℂ)) := by
    simp only [ep, ← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
  have hθm : Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (-Complex.I * ep) * Complex.exp (Complex.I * ((Δ / 4 : ℝ) : ℂ)) := by
    rw [← hem, ← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
  have hcos_sub : (Real.cos ((α - β) / 4) : ℂ) =
      (Real.cos (φ / 2) : ℂ) * (Real.cos (lam / 2) : ℂ) -
        (Real.sin (φ / 2) : ℂ) * (Real.sin (lam / 2) : ℂ) := by
    have h := Real.cos_add (φ / 2) (lam / 2)
    have harg : φ / 2 + lam / 2 = (α - β) / 4 := by simp only [φ, lam]; ring
    rw [harg] at h
    exact_mod_cast h
  have hsin_sub : (Real.sin ((α - β) / 4) : ℂ) =
      (Real.sin (φ / 2) : ℂ) * (Real.cos (lam / 2) : ℂ) +
        (Real.cos (φ / 2) : ℂ) * (Real.sin (lam / 2) : ℂ) := by
    have h := Real.sin_add (φ / 2) (lam / 2)
    have harg : φ / 2 + lam / 2 = (α - β) / 4 := by simp only [φ, lam]; ring
    rw [harg] at h
    exact_mod_cast h
  have hsin_add : (Real.sin ((α + β) / 4) : ℂ) =
      (Real.cos (φ / 2) : ℂ) * (Real.cos (lam / 2) : ℂ) +
        (Real.sin (φ / 2) : ℂ) * (Real.sin (lam / 2) : ℂ) := by
    have h := Real.cos_sub (φ / 2) (lam / 2)
    have harg : φ / 2 - lam / 2 = (α + β) / 4 - Real.pi / 2 := by simp only [φ, lam]; ring
    rw [harg, Real.cos_sub_pi_div_two] at h
    exact_mod_cast h
  have hcos_add : (Real.cos ((α + β) / 4) : ℂ) =
      (Real.cos (φ / 2) : ℂ) * (Real.sin (lam / 2) : ℂ) -
        (Real.sin (φ / 2) : ℂ) * (Real.cos (lam / 2) : ℂ) := by
    have h := Real.sin_sub (φ / 2) (lam / 2)
    have harg : φ / 2 - lam / 2 = (α + β) / 4 - Real.pi / 2 := by simp only [φ, lam]; ring
    rw [harg, Real.sin_sub_pi_div_two] at h
    have h' : Real.cos ((α + β) / 4) =
        Real.cos (φ / 2) * Real.sin (lam / 2) - Real.sin (φ / 2) * Real.cos (lam / 2) := by
      linarith
    exact_mod_cast h'
  have hten : ∀ y z : Fin 2 → Bool,
      (tensorGate1 (rotZGate γ₀) (rotZGate γ₁) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y z =
        if y = z then rotZMatrix γ₀ (y 0) (y 0) * rotZMatrix γ₁ (y 1) (y 1) else 0 := by
    intro y z
    rw [tensorGate1_apply, rotZGate_apply, rotZGate_apply]
    have heq : (y = z) ↔ (y 0 = z 0 ∧ y 1 = z 1) := by rw [funext_iff, Fin.forall_fin_two]
    rw [ite_congr (propext heq) (fun _ => rfl) (fun _ => rfl)]
    cases y 0 <;> cases z 0 <;> cases y 1 <;> cases z 1 <;> simp [rotZMatrix_apply]
  ext y x
  have hmat : (Circuit.matrix [b1, b2, b3] : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (b3.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
        ((b2.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
          (b1.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) := by
    simp [Circuit.matrix_cons, Circuit.matrix_nil, Matrix.mul_assoc]
  rw [hmat, Matrix.smul_apply, smul_eq_mul]
  have hrhs_mul : ((tensorGate1 (rotZGate γ₀) (rotZGate γ₁) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      NormedSpace.exp (Complex.I • localTwoSiteTerm α β Δ)) y x =
      rotZMatrix γ₀ (y 0) (y 0) * rotZMatrix γ₁ (y 1) (y 1) *
        NormedSpace.exp (Complex.I • localTwoSiteTerm α β Δ) y x := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [hten, ite_eq_left rfl]
    · intro z _ hz; rw [hten, ite_eq_right hz.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [hrhs_mul]
  have hne0 : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by decide
  have hne1 : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by decide
  have hne2 : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hne3 : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by decide
  have hne4 : (![false, true] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hne5 : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hy : y = ![y 0, y 1] := by funext k; fin_cases k <;> rfl
  have hx : x = ![x 0, x 1] := by funext k; fin_cases k <;> rfl
  rw [hy, hx]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
    simp only [Matrix.mul_apply, hsum4, hb3_app, hb2_app, hb1_app, exp_localTwoSiteTerm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      and_true, and_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      hne0, hne1, hne2, hne3, hne4, hne5, hne0.symm, hne1.symm, hne2.symm,
      hne3.symm, hne4.symm, hne5.symm,
      mul_zero, zero_mul, add_zero, zero_add, rotYMatrix_apply, rotZMatrix_apply,
      hem, hneg_pi4_p, hneg_pi4_m, hpos_pi4_p, hpos_pi4_m, hθp, hθm,
      hcos_sub, hsin_sub, hcos_add, hsin_add]
  all_goals
    first
    | (ring_nf; simp only [hep3, Complex.I_sq, hI3]; ring1)
    | (ring_nf; simp only [hep3, Complex.I_sq, hI3]; ring_nf; simp only [Complex.I_sq]; ring1)

private theorem twoSiteOp_place_pairWires {n : ℕ} (w : Fin 2 ↪ Fin n)
    (a b : Fin 2) (hab : a ≠ b) (U : Gate 2) :
    twoSiteOp w (place (pairWires a b hab) U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (place (pairWires (w a) (w b) (fun h => hab (w.injective h))) U :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [twoSiteOp_apply, place_apply, place_apply]
  have hvac2 : ∀ j : Fin 2, (¬∃ i : Fin 2, pairWires a b hab i = j) →
      (y ∘ w) j = (x ∘ w) j := by
    intro j hj
    exfalso
    fin_cases a <;> fin_cases b <;> fin_cases j <;>
      first
      | exact hab rfl
      | exact hj ⟨0, pairWires_zero _ _ _⟩
      | exact hj ⟨1, pairWires_one _ _ _⟩
  rw [ite_eq_left hvac2]
  have hiff : (∀ j, (¬∃ k : Fin 2, w k = j) → y j = x j) ↔
      (∀ j, (¬∃ k : Fin 2, pairWires (w a) (w b) (fun h => hab (w.injective h)) k = j) →
        y j = x j) := by
    constructor
    · intro h j hj
      refine h j ?_
      rintro ⟨k, rfl⟩
      fin_cases a <;> fin_cases b <;> fin_cases k <;>
        first
        | exact hab rfl
        | exact hj ⟨0, pairWires_zero _ _ _⟩
        | exact hj ⟨1, pairWires_one _ _ _⟩
    · intro h j hj
      refine h j ?_
      rintro ⟨k, rfl⟩
      fin_cases k
      · exact hj ⟨a, (pairWires_zero _ _ _).symm⟩
      · exact hj ⟨b, (pairWires_one _ _ _).symm⟩
  have hcomp : (y ∘ w) ∘ pairWires a b hab =
      y ∘ pairWires (w a) (w b) (fun h => hab (w.injective h)) := by
    funext k; fin_cases k
    · simp [Function.comp_apply, pairWires_zero]
    · simp [Function.comp_apply, pairWires_one]
  have hcomp' : (x ∘ w) ∘ pairWires a b hab =
      x ∘ pairWires (w a) (w b) (fun h => hab (w.injective h)) := by
    funext k; fin_cases k
    · simp [Function.comp_apply, pairWires_zero]
    · simp [Function.comp_apply, pairWires_one]
  by_cases hc : ∀ j, (¬∃ k : Fin 2, w k = j) → y j = x j
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), hcomp, hcomp']
  · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

private theorem twoSiteOp_placedCnotBlock {n : ℕ} (w : Fin 2 ↪ Fin n)
    (a b : Fin 2) (hab : a ≠ b) (t : Fin 4 → ℝ) :
    twoSiteOp w ((placedCnotBlock a b hab t).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      ((placedCnotBlock (w a) (w b) (fun h => hab (w.injective h)) t).matrix :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [placedCnotBlock_eq, placedCnotBlock_eq]
  exact twoSiteOp_place_pairWires w a b hab (cnotBlockGate (t 0) (t 1) (t 2) (t 3))

/-- Placed `L`-qubit version of `fig3_three_cnot_local_identity` on adjacent sites `(i, i + 1)`:
the 3-CNOT triplet `cnotTripletSpecs i hi` with Fig. 3 angles implements
`exp(-i π / 4) · R_z(γ₀)_i · R_z(γ₁)_{i+1} · U_{i, i+1}(s)`. -/
theorem fig3_three_cnot_placed_identity {L : ℕ} (p : XYZParams L) (i : Fin (L - 1))
    (hi1 : i.1 + 1 < L) (s γ₀ γ₁ : ℝ) :
    let q0 : Fin L := ⟨i.1, Nat.lt_of_succ_lt hi1⟩
    let q1 : Fin L := ⟨i.1 + 1, hi1⟩
    have h01 : q0 ≠ q1 := by simp [q0, q1, Fin.ext_iff]
    let θ := Real.pi / 2 - (s * p.delta i) / 2
    let φ := (s * p.alpha i) / 2 - Real.pi / 2
    let lam := Real.pi / 2 - (s * p.beta i) / 2
    let b1 : PlacedGate L := placedCnotBlock q1 q0 h01.symm ![φ, -(Real.pi / 2), θ, 0]
    let b2 : PlacedGate L := placedCnotBlock q0 q1 h01 ![0, 0, 0, lam]
    let b3 : PlacedGate L := placedCnotBlock q1 q0 h01.symm ![0, γ₁, Real.pi / 2 + γ₀, 0]
    (Circuit.matrix [b1, b2, b3] : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
        ((place (singleWire q0) (rotZGate γ₀) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
          (place (singleWire q1) (rotZGate γ₁) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
          twoSiteUnitary p i s) := by
  intro q0 q1 h01 θ φ lam b1 b2 b3
  let w : Fin 2 ↪ Fin L := adjacentWires i.1 hi1
  have hw0 : w 0 = q0 := adjacentWires_zero i.1 hi1
  have hw1 : w 1 = q1 := adjacentWires_one i.1 hi1
  have hloc := fig3_three_cnot_local_identity (s * p.alpha i) (s * p.beta i) (s * p.delta i) γ₀ γ₁
  have hlift := congr_arg (twoSiteOp w) hloc
  have hlhs : twoSiteOp w (Circuit.matrix
      [placedCnotBlock (1 : Fin 2) 0 (by decide) ![φ, -(Real.pi / 2), θ, 0],
       placedCnotBlock (0 : Fin 2) 1 (by decide) ![0, 0, 0, lam],
       placedCnotBlock (1 : Fin 2) 0 (by decide) ![0, γ₁, Real.pi / 2 + γ₀, 0]] :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (Circuit.matrix [b1, b2, b3] : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul,
      ← twoSiteOp_mul]
    rw [twoSiteOp_placedCnotBlock w 1 0 (by decide),
      twoSiteOp_placedCnotBlock w 0 1 (by decide),
      twoSiteOp_placedCnotBlock w 1 0 (by decide)]
    simp only [b1, b2, b3, hw0, hw1]
  have hten : twoSiteOp w
      (tensorGate1 (rotZGate γ₀) (rotZGate γ₁) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (place (singleWire q0) (rotZGate γ₀) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (place (singleWire q1) (rotZGate γ₁) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
    rw [place_rotZGate_eq_siteOp, place_rotZGate_eq_siteOp, ← hw0, ← hw1,
      siteOp_mul_siteOp_eq_twoSiteOp]
    congr 1
    ext u v
    rw [tensorGate1_apply, rotZGate_apply, rotZGate_apply,
      siteOp_mul_siteOp_of_ne 2 (by decide : (0 : Fin 2) ≠ 1)]
    have hvac : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → u k = v k := fun k h0 h1 => by
      fin_cases k <;> contradiction
    rw [ite_eq_left hvac]
  have hexp : twoSiteOp w
      (NormedSpace.exp
        (Complex.I • localTwoSiteTerm (s * p.alpha i) (s * p.beta i) (s * p.delta i))) =
      twoSiteUnitary p i s := by
    rw [twoSiteOp_exp, twoSiteUnitary_eq, twoSiteTerm_eq_twoSiteOp p i hi1, ← twoSiteOp_smul]
    congr 2
    rw [localTwoSiteTerm_eq, localTwoSiteTerm_eq]
    simp only [smul_add, smul_smul]
    congr 1
    · congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hlhs, twoSiteOp_smul, ← twoSiteOp_mul, hten, hexp] at hlift
  exact hlift

end Papers.arxiv_2301_08609
