module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Gates and Decompositions for SP+CSP State Preparation

This module defines the elementary and composite quantum gates used in Section 2.1 (Table 1 and
Figs. 2--5) and Appendix C of Gui et al. (`arXiv:2303.02131`), built directly on
`Cslib.Quantum.Gate` and `Cslib.Quantum.Circuit`, and proves their exact unitary decompositions
into the `{U(2), CNOT}` and `{H, S, T, CNOT}` gate sets.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Matrix Real
open scoped Finset

/-! ### Elementary 1-qubit gates (Table 1) -/

/-- Helper equivalence `(Fin 1 → Bool) ≃ Bool`. -/
private def fin1BoolEquiv : (Fin 1 → Bool) ≃ Bool where
  toFun x := x 0
  invFun b _ := b
  left_inv x := by funext i; rw [Fin.eq_zero i]
  right_inv _ := rfl

/-- Helper equivalence `(Fin 2 → Bool) ≃ Bool × Bool`. -/
private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Helper equivalence `(Fin 3 → Bool) ≃ Bool × Bool × Bool`. -/
private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

/-- Single-qubit phase gate `S = diag(1, i)` (Table 1). -/
noncomputable def gateS : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [fin1BoolEquiv]⟩

@[simp]
theorem gateS_apply (y x : Fin 1 → Bool) :
    (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  unfold gateS; rfl

/-- Single-qubit `Y`-rotation gate `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
(Table 1). -/
noncomputable def gateRy (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => (-Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [fin1BoolEquiv, Equiv.coe_fn_symm_mk, Complex.star_def, map_neg,
        Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · linear_combination hcs
    · push_cast; ring
    · push_cast; ring
    · linear_combination hcs⟩

@[simp]
theorem gateRy_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRy θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => (-Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by
  unfold gateRy; rfl

/-- Single-qubit `Z`-rotation gate `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def gateRz (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
        else Complex.exp (-Complex.I * (θ / 2 : ℝ))
      else 0, by
    have hmul :
        Complex.exp (Complex.I * ((θ : ℂ) / 2)) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ : ℂ) / 2))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * ((θ : ℂ) / 2) +
          (starRingEnd ℂ) (Complex.I * ((θ : ℂ) / 2)) = 0 := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [h0, Complex.exp_zero]
    have hmul' :
        Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) *
          (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : -(Complex.I * ((θ : ℂ) / 2)) +
          (starRingEnd ℂ) (-(Complex.I * ((θ : ℂ) / 2))) = 0 := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [fin1BoolEquiv, hmul, hmul']⟩

@[simp]
theorem gateRz_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
        else Complex.exp (-Complex.I * (θ / 2 : ℝ))
      else 0 := by
  unfold gateRz; rfl

/-- Single-qubit global phase gate `e^{iφ} I`. -/
noncomputable def gateGlobalPhase (φ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x => if y 0 = x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 0, by
    have hmul : Complex.exp (Complex.I * (φ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
        simp [Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [fin1BoolEquiv, hmul]⟩

@[simp]
theorem gateGlobalPhase_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (gateGlobalPhase φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 0 := by
  unfold gateGlobalPhase; rfl

/-- Complex single-qubit state-preparation gate mapping `|0⟩ ↦ e^{iφ₀}cos(θ/2)|0⟩ +
e^{iφ₁}sin(θ/2)|1⟩` (Appendix C). -/
noncomputable def gateComplexRot (θ φ₀ φ₁ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      match y 0, x 0 with
      | false, false => Complex.exp (Complex.I * (φ₀ : ℂ)) * (Real.cos (θ / 2) : ℂ)
      | false, true => -Complex.exp (Complex.I * (φ₀ : ℂ)) * (Real.sin (θ / 2) : ℂ)
      | true, false => Complex.exp (Complex.I * (φ₁ : ℂ)) * (Real.sin (θ / 2) : ℂ)
      | true, true => Complex.exp (Complex.I * (φ₁ : ℂ)) * (Real.cos (θ / 2) : ℂ), by
    have hexp (r : ℝ) : Complex.exp (Complex.I * (r : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (r : ℂ) + (starRingEnd ℂ) (Complex.I * (r : ℂ)) = 0 := by
        simp [Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [fin1BoolEquiv, Equiv.coe_fn_symm_mk, Complex.star_def,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, map_mul, map_neg, Complex.conj_ofReal]
    · have h1 := hexp φ₀
      calc _ = (Complex.exp (Complex.I * (φ₀ : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * (φ₀ : ℂ)))) *
            ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) := by ring
        _ = 1 := by rw [h1, hcs, mul_one]
    · ring
    · ring
    · have h1 := hexp φ₁
      calc _ = (Complex.exp (Complex.I * (φ₁ : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * (φ₁ : ℂ)))) *
            ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) := by ring
        _ = 1 := by rw [h1, hcs, mul_one]⟩

/-- Two-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩` (Fig. 2). -/
@[expose] noncomputable def gateSwap : Gate 2 :=
  Gate.ofInvolutive (fun x i => if i = 0 then x 1 else x 0) fun x => by
    funext i; fin_cases i <;> rfl

/-- Three-qubit Fredkin (CSWAP) gate `|c, a, b⟩ ↦ |c, if c then b else a, if c then a else b⟩`
(Fig. 4). -/
@[expose] noncomputable def gateFredkin : Gate 3 :=
  Gate.ofInvolutive
    (fun x i =>
      if x 0 then
        match i with | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 2 | ⟨2, _⟩ => x 1
      else x i)
    fun x => by
      funext i
      by_cases h : x 0 = true
      · fin_cases i <;> simp [h]
      · simp [h]

/-- Two-qubit controlled-`R_y(θ)` gate (Fig. 5 top). -/
@[expose] noncomputable def gateCRy (θ : ℝ) : Gate 2 :=
  Gate.controlled (gateRy θ)

/-- Three-qubit doubly-controlled-`V` gate `CC-V` on `(c₀, c₁, t)`. -/
noncomputable def gateCC (V : Gate 1) : Gate 3 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 ∧ y 1 = x 1 then
        if x 0 && x 1 then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 2) (fun _ => x 2)
        else if y 2 = x 2 then 1 else 0
      else 0, by
    let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
    have hV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hunit (a c : Bool) :
        vMat (fun _ => a) (fun _ => true) * star (vMat (fun _ => c) (fun _ => true)) +
          vMat (fun _ => a) (fun _ => false) * star (vMat (fun _ => c) (fun _ => false)) =
          if a = c then 1 else 0 := by
      have h1 := congrFun (congrFun hV (fun _ => a)) (fun _ => c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have heq1 : ((fun _ : Fin 1 => a) = fun _ => c) ↔ a = c :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool] at h1
      exact h1.trans (if_congr heq1 rfl rfl)
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hsum : (∑ z : Fin 3 → Bool,
        (if y 0 = z 0 ∧ y 1 = z 1 then
          if z 0 && z 1 then vMat (fun _ => y 2) (fun _ => z 2)
          else if y 2 = z 2 then 1 else 0
        else 0) *
        star (if x 0 = z 0 ∧ x 1 = z 1 then
          if z 0 && z 1 then vMat (fun _ => x 2) (fun _ => z 2)
          else if x 2 = z 2 then 1 else 0
        else 0)) =
        ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
          (if y 0 = b₀ ∧ y 1 = b₁ then
            if b₀ && b₁ then vMat (fun _ => y 2) (fun _ => b₂)
            else if y 2 = b₂ then 1 else 0
          else 0) *
          star (if x 0 = b₀ ∧ x 1 = b₁ then
            if b₀ && b₁ then vMat (fun _ => x 2) (fun _ => b₂)
            else if x 2 = b₂ then 1 else 0
          else 0) := by
      rw [← Fintype.sum_equiv fin3BoolEquiv.symm _ _ (fun _ => rfl)]
      simp only [Fintype.sum_prod_type, fin3BoolEquiv]
      rfl
    rw [hsum]
    have hyx : (y = x) ↔ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
    rw [if_congr hyx rfl rfl]
    simp only [Fintype.sum_bool]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_self, Bool.and_false,
        Bool.false_and, true_and, false_and, and_true, and_false, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add, star_zero]
    · cases y 2 <;> cases x 2 <;> simp
    · cases y 2 <;> cases x 2 <;> simp
    · cases y 2 <;> cases x 2 <;> simp
    · exact hunit (y 2) (x 2)⟩

@[simp]
theorem gateCC_apply (V : Gate 1) (y x : Fin 3 → Bool) :
    (gateCC V : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = x 1 then
        if x 0 && x 1 then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 2) (fun _ => x 2)
        else if y 2 = x 2 then 1 else 0
      else 0 := by
  unfold gateCC; rfl

/-- Three-qubit doubly-controlled `R_y(θ)` gate `CCR_y(θ)` (Fig. 5 bottom). -/
@[expose] noncomputable def gateCCRy (θ : ℝ) : Gate 3 :=
  gateCC (gateRy θ)

theorem gateCCRy_eq (θ : ℝ) : gateCCRy θ = gateCC (gateRy θ) := rfl

/-! ### Gate Sets (Section 2.1) -/

/-- The continuous universal gate set `{U(2), CNOT}`: all single-qubit unitaries and `CNOT`. -/
@[expose] def gateSetU2CNOT : Set (Σ k, Gate k) :=
  {g | g.1 = 1 ∨ g = ⟨2, Gate.cnot⟩}

theorem mem_gateSetU2CNOT_iff (g : Σ k, Gate k) :
    g ∈ gateSetU2CNOT ↔ g.1 = 1 ∨ g = ⟨2, Gate.cnot⟩ := Iff.rfl

theorem mem_gateSetU2CNOT_single (U : Gate 1) : (⟨1, U⟩ : Σ k, Gate k) ∈ gateSetU2CNOT :=
  Or.inl rfl

theorem cnot_mem_gateSetU2CNOT : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ gateSetU2CNOT :=
  Or.inr rfl

/-- The discrete fault-tolerant gate set `{H, S, T, CNOT}`. -/
@[expose] noncomputable def gateSetHSTCNOT : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, gateS⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩}

theorem mem_gateSetHSTCNOT_iff (g : Σ k, Gate k) :
    g ∈ gateSetHSTCNOT ↔
      g = ⟨1, Gate.hadamard⟩ ∨ g = ⟨1, gateS⟩ ∨ g = ⟨1, Gate.phaseT⟩ ∨ g = ⟨2, Gate.cnot⟩ :=
  Iff.rfl

theorem hadamard_mem_gateSetHSTCNOT : (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ∈ gateSetHSTCNOT :=
  Or.inl rfl

theorem gateS_mem_gateSetHSTCNOT : (⟨1, gateS⟩ : Σ k, Gate k) ∈ gateSetHSTCNOT :=
  Or.inr (Or.inl rfl)

theorem phaseT_mem_gateSetHSTCNOT : (⟨1, Gate.phaseT⟩ : Σ k, Gate k) ∈ gateSetHSTCNOT :=
  Or.inr (Or.inr (Or.inl rfl))

theorem cnot_mem_gateSetHSTCNOT : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ gateSetHSTCNOT :=
  Or.inr (Or.inr (Or.inr rfl))

/-- Every `{H, S, T, CNOT}` gate belongs to `{U(2), CNOT}`. -/
theorem gateSetHSTCNOT_subset_U2CNOT : gateSetHSTCNOT ⊆ gateSetU2CNOT := by
  intro g hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [gateSetU2CNOT]

/-! ### Helper wire embeddings for small arities -/

/-- Wire embedding `Fin 1 ↪ Fin n` selecting qubit `a`. -/
@[expose] def wire1 {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

/-- Wire embedding `Fin 2 ↪ Fin n` selecting distinct qubits `a, b`. -/
@[expose] def wire2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Wire embedding `Fin 3 ↪ Fin n` selecting pairwise distinct qubits `a, b, c`. -/
@[expose] def wire3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire1_apply {n : ℕ} (a : Fin n) (i : Fin 1) : wire1 a i = a := rfl
@[simp] theorem wire2_apply_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 0 = a := rfl
@[simp] theorem wire2_apply_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 1 = b := rfl
@[simp] theorem wire3_apply_zero {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : wire3 a b c hab hac hbc 0 = a := rfl
@[simp] theorem wire3_apply_one {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : wire3 a b c hab hac hbc 1 = b := rfl
@[simp] theorem wire3_apply_two {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : wire3 a b c hab hac hbc 2 = c := rfl

/-- Place a 1-qubit gate on qubit `a`. -/
@[expose] def place1 {n : ℕ} (U : Gate 1) (a : Fin n) : PlacedGate n :=
  ⟨1, U, wire1 a⟩

theorem place1_arity {n : ℕ} (U : Gate 1) (a : Fin n) : (place1 U a).arity = 1 := rfl
theorem place1_gate {n : ℕ} (U : Gate 1) (a : Fin n) : (place1 U a).gate = U := rfl
theorem place1_wires {n : ℕ} (U : Gate 1) (a : Fin n) : (place1 U a).wires = wire1 a := rfl
theorem place1_sigma {n : ℕ} (U : Gate 1) (a : Fin n) :
    (⟨(place1 U a).arity, (place1 U a).gate⟩ : Σ k, Gate k) = ⟨1, U⟩ := rfl
theorem place1_matrix {n : ℕ} (U : Gate 1) (a : Fin n) :
    (place1 U a).matrix = place (wire1 a) U := rfl
theorem place1_eq {n : ℕ} (U : Gate 1) (a : Fin n) :
    place1 U a = ⟨1, U, wire1 a⟩ := rfl

/-- Place a 2-qubit gate on distinct qubits `a, b`. -/
@[expose] def place2 {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) : PlacedGate n :=
  ⟨2, U, wire2 a b hab⟩

theorem place2_arity {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (place2 U a b hab).arity = 2 := rfl
theorem place2_gate {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (place2 U a b hab).gate = U := rfl
theorem place2_wires {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (place2 U a b hab).wires = wire2 a b hab := rfl
theorem place2_sigma {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (⟨(place2 U a b hab).arity, (place2 U a b hab).gate⟩ : Σ k, Gate k) = ⟨2, U⟩ := rfl
theorem place2_matrix {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (place2 U a b hab).matrix = place (wire2 a b hab) U := rfl
theorem place2_eq {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    place2 U a b hab = ⟨2, U, wire2 a b hab⟩ := rfl

/-- Place a 3-qubit gate on pairwise distinct qubits `a, b, c`. -/
@[expose] def place3 {n : ℕ} (U : Gate 3) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : PlacedGate n :=
  ⟨3, U, wire3 a b c hab hac hbc⟩

theorem place3_matrix {n : ℕ} (U : Gate 3) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (place3 U a b c hab hac hbc).matrix = place (wire3 a b c hab hac hbc) U := rfl
theorem place3_eq {n : ℕ} (U : Gate 3) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : place3 U a b c hab hac hbc = ⟨3, U, wire3 a b c hab hac hbc⟩ := rfl

/-! ### Exact Gate Identities (Table 1 caption & Figs. 2--5) -/

/-- `R_y(θ) * R_y(φ) = R_y(θ + φ)`. -/
theorem gateRy_mul (θ φ : ℝ) : gateRy θ * gateRy φ = gateRy (θ + φ) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  have hhalf : (θ + φ) / 2 = θ / 2 + φ / 2 := by ring
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [gateRy_apply, hy, hx, fin1BoolEquiv, Equiv.coe_fn_symm_mk,
      hhalf, Real.cos_add, Real.sin_add] <;>
    (push_cast; ring)

/-- `R_y(0) = I`. -/
theorem gateRy_zero : gateRy 0 = 1 := by
  apply Subtype.ext
  ext y x
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  simp only [Submonoid.coe_one, Matrix.one_apply, if_congr heq rfl rfl]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [gateRy_apply, hy, hx]

/-- `R_y(-θ)` is the inverse (adjoint) of `R_y(θ)`. -/
theorem gateRy_neg_mul (θ : ℝ) : gateRy (-θ) * gateRy θ = 1 := by
  rw [gateRy_mul, neg_add_cancel, gateRy_zero]

/-- `X * R_y(θ) * X = R_y(-θ)`. -/
theorem not_mul_gateRy_mul_not (θ : ℝ) : Gate.not * gateRy θ * Gate.not = gateRy (-θ) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  have hnot (a b : Fin 1 → Bool) :
      (Gate.not : Matrix _ _ ℂ) a b = if a 0 = !b 0 then 1 else 0 := by
    change ((Gate.ofPerm _ : Gate 1) : Matrix _ _ ℂ) a b = _
    rw [Gate.ofPerm_apply]
    refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩ rfl rfl
    rw [Fin.eq_zero i]; exact h
  simp only [hnot]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  simp only [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool,
    fin1BoolEquiv, Equiv.coe_fn_symm_mk]
  have hneg : -θ / 2 = -(θ / 2) := by ring
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [gateRy_apply, hy, hx, hneg, Real.cos_neg, Real.sin_neg]

/-- Table 1 caption: `S = T^2`. -/
theorem gateS_eq_phaseT_sq : gateS = Gate.phaseT * Gate.phaseT := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  have hexp : Complex.exp (Complex.I * (π / 4)) * Complex.exp (Complex.I * (π / 4)) =
      Complex.I := by
    rw [← Complex.exp_add]
    have h : Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) =
        ((π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_mul_I]
    simp
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [gateS_apply, Gate.phaseT_apply, fin1BoolEquiv, hy, hx, hexp]

/-- `S^2 = Z`. -/
theorem gateS_sq_eq_pauliZ : gateS * gateS = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [gateS_apply, Gate.pauliZ_apply, fin1BoolEquiv, hy, hx]

/-- `S^4 = I`. -/
theorem gateS_pow_four : gateS * gateS * gateS * gateS = 1 := by
  apply Subtype.ext
  ext y x
  have h1 : (gateS * gateS : Gate 1) = Gate.pauliZ := gateS_sq_eq_pauliZ
  have h2 : gateS * gateS * gateS * gateS = (gateS * gateS) * (gateS * gateS) := by
    simp [mul_assoc]
  rw [h2, h1]
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  rw [if_congr heq rfl rfl]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Gate.pauliZ_apply, fin1BoolEquiv, hy, hx]

/-- `T† = S * S * S * T`, so `T†` is realizable over `{H, S, T, CNOT}` in 4 gates. -/
noncomputable def gateTdag : Gate 1 :=
  gateS * gateS * gateS * Gate.phaseT

theorem gateTdag_mul_phaseT : gateTdag * Gate.phaseT = 1 := by
  rw [gateTdag, mul_assoc, mul_assoc, mul_assoc, ← gateS_eq_phaseT_sq, ← mul_assoc, ← mul_assoc]
  exact gateS_pow_four

theorem phaseT_mul_gateTdag : Gate.phaseT * gateTdag = 1 := by
  have hcomm : Gate.phaseT * gateS = gateS * Gate.phaseT := by
    rw [gateS_eq_phaseT_sq, mul_assoc]
  calc Gate.phaseT * (gateS * gateS * gateS * Gate.phaseT)
      = gateS * gateS * gateS * (Gate.phaseT * Gate.phaseT) := by
        simp only [mul_assoc]
        rw [← mul_assoc Gate.phaseT gateS, hcomm, mul_assoc,
            ← mul_assoc Gate.phaseT gateS, hcomm, mul_assoc,
            ← mul_assoc Gate.phaseT gateS, hcomm, mul_assoc]
    _ = gateS * gateS * gateS * gateS := by rw [← gateS_eq_phaseT_sq]
    _ = 1 := gateS_pow_four

@[simp]
theorem gateTdag_apply (y x : Fin 1 → Bool) :
    (gateTdag : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (-Complex.I * (π / 4)) else 1) else 0 := by
  have hTdag_mat : (gateTdag : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      ((gateS * gateS * gateS : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    unfold gateTdag; rfl
  rw [hTdag_mat, Matrix.mul_apply]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  have hS3 : ((gateS * gateS * gateS : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [← gateS_sq_eq_pauliZ]; rfl
  rw [hS3]
  have hZS (a b : Fin 1 → Bool) :
      ((Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) a b =
        if a 0 = b 0 then (if b 0 then -Complex.I else 1) else 0 := by
    rw [Matrix.mul_apply, ← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl),
      Fintype.sum_bool]
    cases ha : a 0 <;> cases hb : b 0 <;>
      simp [Gate.pauliZ_apply, gateS_apply, fin1BoolEquiv, ha, hb]
  have hexp : -Complex.I * Complex.exp (Complex.I * ((π : ℂ) / 4)) =
      Complex.exp (-Complex.I * ((π : ℂ) / 4)) := by
    have hmi : (-Complex.I : ℂ) = Complex.exp (-Complex.I * ((π : ℂ) / 2)) := by
      have h := Complex.exp_mul_I (-((π / 2 : ℝ) : ℂ))
      rw [Complex.cos_neg, Complex.sin_neg] at h
      have harg : -((π / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((π : ℂ) / 2) := by
        push_cast; ring
      rw [harg] at h
      rw [h]
      simp
    calc (-Complex.I : ℂ) * Complex.exp (Complex.I * ((π : ℂ) / 4))
        = Complex.exp (-Complex.I * ((π : ℂ) / 2)) * Complex.exp (Complex.I * ((π : ℂ) / 4)) :=
            congrArg (· * _) hmi
      _ = Complex.exp (-Complex.I * ((π : ℂ) / 2) + Complex.I * ((π : ℂ) / 4)) := by
            rw [← Complex.exp_add]
      _ = Complex.exp (-Complex.I * ((π : ℂ) / 4)) := by congr 1; ring
  simp only [hZS]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [Gate.phaseT_apply, fin1BoolEquiv, hx, hexp]

/-- Table 1 caption: `X = H S^2 H`. -/
theorem gateX_eq_H_S_sq_H :
    Gate.not = Gate.hadamard * gateS * gateS * Gate.hadamard := by
  have h1 : Gate.hadamard * gateS * gateS * Gate.hadamard =
      Gate.hadamard * Gate.pauliZ * Gate.hadamard := by
    rw [mul_assoc Gate.hadamard gateS gateS, gateS_sq_eq_pauliZ]
  rw [h1]
  apply Subtype.ext
  ext y x
  have hnot : (Gate.not : Matrix _ _ ℂ) y x = if y 0 = !x 0 then 1 else 0 := by
    change ((Gate.ofPerm _ : Gate 1) : Matrix _ _ ℂ) y x = _
    rw [Gate.ofPerm_apply]
    refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩ rfl rfl
    rw [Fin.eq_zero i]; exact h
  rw [hnot]
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  simp only [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool,
    fin1BoolEquiv, Equiv.coe_fn_symm_mk]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    have hr : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Complex.ofReal_pow, hr]; norm_num
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [Gate.hadamard_apply, Gate.pauliZ_apply, hy, hx, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.and_false, Bool.and_true]
  · ring
  · linear_combination -2 * h2
  · linear_combination -2 * h2
  · ring

/-- Exact circuit for `X` over `{H, S, T, CNOT}` (4 gates: `H, S, S, H`). -/
@[expose] noncomputable def circuitX {n : ℕ} (a : Fin n) : Circuit n :=
  [place1 Gate.hadamard a, place1 gateS a, place1 gateS a, place1 Gate.hadamard a]

theorem circuitX_eq {n : ℕ} (a : Fin n) :
    circuitX a = [place1 Gate.hadamard a, place1 gateS a, place1 gateS a, place1 Gate.hadamard a] :=
  rfl

theorem circuitX_length {n : ℕ} (a : Fin n) : (circuitX a).length = 4 := rfl

theorem circuitX_isOver_HSTCNOT {n : ℕ} (a : Fin n) :
    Circuit.IsOver gateSetHSTCNOT (circuitX a) := by
  intro g hg
  simp only [circuitX, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [place1, gateSetHSTCNOT]

theorem circuitX_matrix {n : ℕ} (a : Fin n) :
    Circuit.matrix (circuitX a) = (place1 Gate.not a).matrix := by
  simp only [circuitX, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
    place1, ← map_mul, gateX_eq_H_S_sq_H]
  rfl

/-- Exact circuit for `T†` over `{H, S, T, CNOT}` (4 gates: `T, S, S, S`). -/
@[expose] noncomputable def circuitTdag {n : ℕ} (a : Fin n) : Circuit n :=
  [place1 Gate.phaseT a, place1 gateS a, place1 gateS a, place1 gateS a]

theorem circuitTdag_eq {n : ℕ} (a : Fin n) :
    circuitTdag a = [place1 Gate.phaseT a, place1 gateS a, place1 gateS a, place1 gateS a] := rfl

theorem circuitTdag_length {n : ℕ} (a : Fin n) : (circuitTdag a).length = 4 := rfl

theorem circuitTdag_isOver_HSTCNOT {n : ℕ} (a : Fin n) :
    Circuit.IsOver gateSetHSTCNOT (circuitTdag a) := by
  intro g hg
  simp only [circuitTdag, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [place1, gateSetHSTCNOT]

theorem circuitTdag_matrix {n : ℕ} (a : Fin n) :
    Circuit.matrix (circuitTdag a) = (place1 gateTdag a).matrix := by
  simp only [circuitTdag, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
    place1, ← map_mul, gateTdag]
  rfl

/-- `X * T * X * T = e^{iπ/4} I` (exact global phase `ω` in `{H, S, T}`). -/
theorem not_phaseT_not_phaseT_eq_globalPhase :
    Gate.not * Gate.phaseT * Gate.not * Gate.phaseT = gateGlobalPhase (π / 4) := by
  apply Subtype.ext
  ext y x
  have hnot (a b : Fin 1 → Bool) :
      (Gate.not : Matrix _ _ ℂ) a b = if a 0 = !b 0 then 1 else 0 := by
    change ((Gate.ofPerm _ : Gate 1) : Matrix _ _ ℂ) a b = _
    rw [Gate.ofPerm_apply]
    refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩ rfl rfl
    rw [Fin.eq_zero i]; exact h
  simp only [Submonoid.coe_mul, Matrix.mul_apply, hnot, Gate.phaseT_apply, gateGlobalPhase,
    Matrix.of_apply]
  rw [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool]
  simp only [← Fintype.sum_equiv fin1BoolEquiv.symm _ _ (fun _ => rfl), Fintype.sum_bool,
    fin1BoolEquiv, Equiv.coe_fn_symm_mk]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

/-! ### Fig. 2: SWAP Decomposition Using CNOT -/

/-- Fig. 2: `SWAP(a, b) = CNOT(a, b) · CNOT(b, a) · CNOT(a, b)`. -/
@[expose] noncomputable def circuitSwap {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Circuit n :=
  [place2 Gate.cnot a b hab, place2 Gate.cnot b a hab.symm, place2 Gate.cnot a b hab]

theorem circuitSwap_eq {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    circuitSwap a b hab =
      [place2 Gate.cnot a b hab, place2 Gate.cnot b a hab.symm, place2 Gate.cnot a b hab] := rfl

theorem circuitSwap_length {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (circuitSwap a b hab).length = 3 := rfl

theorem circuitSwap_isOver_HSTCNOT {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Circuit.IsOver gateSetHSTCNOT (circuitSwap a b hab) := by
  intro g hg
  simp only [circuitSwap, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [place2, gateSetHSTCNOT]

theorem circuitSwap_eval_ket {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    Circuit.eval (circuitSwap a b hab) (ket x) =
      (place2 gateSwap a b hab).eval (ket x) := by
  have hcnot (u v : Fin n) (huv : u ≠ v) (z : Fin n → Bool) :
      (place2 Gate.cnot u v huv).eval (ket z) = ket (Function.update z v (z v ^^ z u)) := by
    change (PlacedGate.mk 2 (Gate.ofPerm _) (wire2 u v huv)).eval (ket z) = _
    rw [PlacedGate.eval_ofPerm_ket]
    congr 1
    funext j
    by_cases hju : j = u
    · subst hju
      exact (splitEquiv_symm_apply_wire (wire2 j v huv) _ _ 0).trans
        (by rw [Function.update_of_ne huv]; rfl)
    · by_cases hjv : j = v
      · subst hjv
        exact (splitEquiv_symm_apply_wire (wire2 u j huv) _ _ 1).trans
          (by rw [Function.update_self]; rfl)
      · have hnot : ¬∃ i, wire2 u v huv i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hju hi.symm
          · exact hjv hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
          Function.update_of_ne hjv]
  have hswap (z : Fin n → Bool) :
      (place2 gateSwap a b hab).eval (ket z) =
        ket (Function.update (Function.update z a (z b)) b (z a)) := by
    change (PlacedGate.mk 2 (Gate.ofPerm _) (wire2 a b hab)).eval (ket z) = _
    rw [PlacedGate.eval_ofPerm_ket]
    congr 1
    funext j
    by_cases hja : j = a
    · subst hja
      exact (splitEquiv_symm_apply_wire (wire2 j b hab) _ _ 0).trans
        (by rw [Function.update_of_ne hab, Function.update_self]; rfl)
    · by_cases hjb : j = b
      · subst hjb
        exact (splitEquiv_symm_apply_wire (wire2 a j hab) _ _ 1).trans
          (by rw [Function.update_self]; rfl)
      · have hnot : ¬∃ i, wire2 a b hab i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hja hi.symm
          · exact hjb hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
          Function.update_of_ne hjb, Function.update_of_ne hja]
  simp only [circuitSwap, Circuit.eval_cons, Circuit.eval_nil, hcnot, hswap]
  congr 1
  funext j
  by_cases hja : j = a
  · subst hja
    simp only [Function.update_self, Function.update_of_ne hab]
    cases x j <;> cases x b <;> rfl
  · by_cases hjb : j = b
    · subst hjb
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hab),
        Function.update_of_ne hab]
      cases x a <;> cases x j <;> rfl
    · simp [Function.update_of_ne hja, Function.update_of_ne hjb]

/-- Helper: two circuits with identical action on every computational basis state have identical
unitary matrices. -/
theorem circuit_matrix_eq_of_eval_ket {n : ℕ} {C D : Circuit n}
    (h : ∀ x : Fin n → Bool, Circuit.eval C (ket x) = Circuit.eval D (ket x)) :
    Circuit.matrix C = Circuit.matrix D := by
  apply Subtype.ext
  ext y x
  have hx := congrArg (fun v : Qubits n => v.ofLp y) (h x)
  simpa [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct] using hx

theorem circuitSwap_matrix {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Circuit.matrix (circuitSwap a b hab) = (place2 gateSwap a b hab).matrix := by
  have h := circuit_matrix_eq_of_eval_ket (C := circuitSwap a b hab)
    (D := [place2 gateSwap a b hab]) fun x => by
    simpa [Circuit.eval_cons, Circuit.eval_nil] using circuitSwap_eval_ket a b hab x
  simpa [Circuit.matrix_cons, Circuit.matrix_nil] using h


end Papers.arxiv_2303_02131
