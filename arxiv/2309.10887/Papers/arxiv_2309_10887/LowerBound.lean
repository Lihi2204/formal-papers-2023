module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
public import Papers.arxiv_2309_10887.WeakPhaseOracle
public import Cslib.MachineLearning.PACLearning.VCDimension
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 & Theorem 1.2: Lower Bound on Quantum PAC Learning Complexity

This module proves the `Ω(d / √ε)` query lower bound for quantum PAC learning with a
state-preparation oracle `Q` and its inverse `Q†` from Section 6 and Theorem 1.2 of
*Provable Advantage in Quantum PAC Learning* (`arXiv:2309.10887`):

## Main definitions

* `Papers.arxiv_2309_10887.perturbedDeltaDist`: the perturbed delta-function distribution
  assigning mass `1 - 4ε` to a marked point `x₀ ∈ Z` and `4ε / d` uniformly on `Y = Z \ {x₀}`.
* `Papers.arxiv_2309_10887.ketPlus`: the single-qubit `|+⟩` state.
* `Papers.arxiv_2309_10887.pacOracleFromWeakPhase`: explicit 2-call unitary implementation of
  the PAC state-preparation oracle `Q_u` using one call to `c-O_u`, one call to `c-O_u†`, and
  two qubit ancillae (**Lemma 6.2**).

## Main results

* `Papers.arxiv_2309_10887.pacOracleFromWeakPhase_isStatePrepOracle`: **Lemma 6.2**
  (`lem:po_to_PACo`), proving exact state preparation for `perturbedDeltaDist`.
* `Papers.arxiv_2309_10887.quantum_pac_lower_bound_of_shattered`,
  `Papers.arxiv_2309_10887.quantum_pac_lower_bound`: **Theorem 6.3** and **Theorem 1.2**
  (`eqn:q_low_bound`), proving `T ≥ ((1 - 3 δ)² / (64 √ε)) * d` for any shattered set of size
  `d + 1` (and `T ≥ ((1 - 3 δ)² / (128 √ε)) * vcDim C` when `2 ≤ vcDim C`).
-/

public section

namespace Papers.arxiv_2309_10887

open scoped ENNReal
open Finset Cslib.Quantum Cslib.Probability.PMF Cslib.MachineLearning.PACLearning

/-! ### Perturbed delta distribution and Lemma 6.2 (`lem:po_to_PACo`) -/

section PerturbedDeltaAndLemma62

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Perturbed delta distribution `D` of Section 6: mass `1 - 4ε` on marked element `x₀ ∈ Z`,
uniform mass `4ε / d` on `Y = Z.erase x₀` (where `d = Y.card > 0`), and `0` outside `Z`. -/
noncomputable def perturbedDeltaDist (Z : Finset X) (x₀ : X) (_hx₀ : x₀ ∈ Z)
    (hd : 0 < (Z.erase x₀).card) {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) : PMF X :=
  PMF.ofFintype
    (fun x =>
      if x = x₀ then ENNReal.ofReal (1 - 4 * ε)
      else if x ∈ Z.erase x₀ then ENNReal.ofReal (4 * ε / ((Z.erase x₀).card : ℝ))
      else 0)
    (by
      have hdR : (0 : ℝ) < (Z.erase x₀).card := Nat.cast_pos.mpr hd
      rw [← add_sum_erase univ _ (mem_univ x₀)]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ univ.erase x₀,
          (if x = x₀ then ENNReal.ofReal (1 - 4 * ε)
           else if x ∈ Z.erase x₀ then ENNReal.ofReal (4 * ε / ((Z.erase x₀).card : ℝ))
           else 0) = ENNReal.ofReal (4 * ε) := by
        have hsub : Z.erase x₀ ⊆ univ.erase x₀ := fun x hx =>
          mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
        rw [← sum_subset hsub]
        · have hterm : ∀ x ∈ Z.erase x₀,
              (if x = x₀ then ENNReal.ofReal (1 - 4 * ε)
               else if x ∈ Z.erase x₀ then ENNReal.ofReal (4 * ε / ((Z.erase x₀).card : ℝ))
               else 0) = ENNReal.ofReal (4 * ε / ((Z.erase x₀).card : ℝ)) := by
            intro x hx
            have hne : x ≠ x₀ := (mem_erase.mp hx).1
            rw [ite_eq_right hne, ite_eq_left hx]
          rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            mul_div_cancel₀ _ hdR.ne']
        · intro x hx hnot
          have hne : x ≠ x₀ := (mem_erase.mp hx).1
          rw [ite_eq_right hne, ite_eq_right hnot]
      rw [hrest, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      norm_num)

theorem perturbedDeltaDist_x0 (Z : Finset X) (x₀ : X) (hx₀ : x₀ ∈ Z)
    (hd : 0 < (Z.erase x₀).card) {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) :
    perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4 x₀ = ENNReal.ofReal (1 - 4 * ε) := by
  simp [perturbedDeltaDist]

theorem perturbedDeltaDist_mem_erase (Z : Finset X) (x₀ : X) (hx₀ : x₀ ∈ Z)
    (hd : 0 < (Z.erase x₀).card) {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    {x : X} (hx : x ∈ Z.erase x₀) :
    perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4 x =
      ENNReal.ofReal (4 * ε / ((Z.erase x₀).card : ℝ)) := by
  have hne : x ≠ x₀ := (mem_erase.mp hx).1
  rw [perturbedDeltaDist, PMF.ofFintype_apply, ite_eq_right hne, ite_eq_left hx]

theorem perturbedDeltaDist_not_mem (Z : Finset X) (x₀ : X) (hx₀ : x₀ ∈ Z)
    (hd : 0 < (Z.erase x₀).card) {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    {x : X} (hx : x ∉ Z) :
    perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4 x = 0 := by
  have hne : x ≠ x₀ := fun h => hx (h ▸ hx₀)
  have hneY : x ∉ Z.erase x₀ := fun h => hx (mem_of_mem_erase h)
  rw [perturbedDeltaDist, PMF.ofFintype_apply, ite_eq_right hne, ite_eq_right hneY]

/-- Uniform superposition state `|unif_Y⟩ = (1 / √|Y|) ∑_{x ∈ Y} |x⟩` on `X`. -/
private noncomputable def unifSetState (Y : Finset X) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 fun x => if x ∈ Y then ((Real.sqrt (Y.card : ℝ))⁻¹ : ℂ) else 0

private theorem norm_unifSetState {Y : Finset X} (hY : 0 < Y.card) :
    ‖unifSetState Y‖ = 1 := by
  have hYpos : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY
  have hsq : ‖unifSetState Y‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    have hterm : ∀ x : X,
        ‖(unifSetState Y).ofLp x‖ ^ 2 = if x ∈ Y then ((Y.card : ℝ))⁻¹ else 0 := by
      intro x
      by_cases hx : x ∈ Y
      · simp [unifSetState, hx, Real.sq_sqrt hYpos.le]
      · simp [unifSetState, hx]
    simp_rw [hterm, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hYpos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Single-qubit `|+⟩ = (|false⟩ + |true⟩) / √2` state. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ => ((Real.sqrt 2)⁻¹ : ℂ)

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, one_pow]
    simp only [ketPlus, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Single-qubit Hadamard gate `H`. -/
private noncomputable def hadamardGate :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 fun b =>
        ((Real.sqrt 2)⁻¹ : ℂ) *
          (if b then v.ofLp false - v.ofLp true else v.ofLp false + v.ofLp true)
      invFun := fun v => WithLp.toLp 2 fun b =>
        ((Real.sqrt 2)⁻¹ : ℂ) *
          (if b then v.ofLp false - v.ofLp true else v.ofLp false + v.ofLp true)
      map_add' := fun u v => by
        ext b; cases b <;>
          (change ((Real.sqrt 2)⁻¹ : ℂ) * _ = ((Real.sqrt 2)⁻¹ : ℂ) * _ + ((Real.sqrt 2)⁻¹ : ℂ) * _;
           simp only [WithLp.ofLp_add, Pi.add_apply, Bool.false_eq_true, ↓reduceIte]; ring)
      map_smul' := fun c v => by
        ext b; cases b <;>
          (change ((Real.sqrt 2)⁻¹ : ℂ) * _ = c * (((Real.sqrt 2)⁻¹ : ℂ) * _);
           simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte];
           ring)
      left_inv := fun v => by
        have h2 := inv_sqrt_two_mul_self
        ext b; cases b <;>
          (change ((Real.sqrt 2)⁻¹ : ℂ) * _ = v.ofLp _;
           simp only [Bool.false_eq_true, ↓reduceIte];
           have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq]; exact h2
           ring_nf; rw [hsq]; ring)
      right_inv := fun v => by
        have h2 := inv_sqrt_two_mul_self
        ext b; cases b <;>
          (change ((Real.sqrt 2)⁻¹ : ℂ) * _ = v.ofLp _;
           simp only [Bool.false_eq_true, ↓reduceIte];
           have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq]; exact h2
           ring_nf; rw [hsq]; ring) }
  norm_map' := fun v => by
    have hsq : ‖WithLp.toLp 2 (fun b : Bool =>
        ((Real.sqrt 2)⁻¹ : ℂ) *
          (if b then v.ofLp false - v.ofLp true else v.ofLp false + v.ofLp true))‖ ^ 2 =
        ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hpar := parallelogram_law_with_norm (𝕜 := ℝ) (v.ofLp false) (v.ofLp true)
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem hadamardGate_apply (v : EuclideanSpace ℂ Bool) (b : Bool) :
    (hadamardGate v).ofLp b =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        (if b then v.ofLp false - v.ofLp true else v.ofLp false + v.ofLp true) := by
  rfl

/-- Single-qubit `S†` gate (`|false⟩ ↦ |false⟩`, `|true⟩ ↦ -i |true⟩`). -/
private noncomputable def sdgGate : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  diagUnitary (fun b => if b then -Complex.I else 1) (fun b => by cases b <;> simp)

/-- Oracle-independent symmetric phase gate `P_symm(η)` on `((X × Bool) × Bool)`:
multiplies `b₂ = false` by `exp(i η)` and `b₂ = true` by `exp(-i η)`. -/
private noncomputable def symmPhaseGate (η : ℝ) :
    EuclideanSpace ℂ ((X × Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Bool) :=
  diagUnitary
    (fun q => if q.2 then Complex.exp (-(η : ℂ) * Complex.I) else Complex.exp ((η : ℂ) * Complex.I))
    (fun q => by
      cases q.2
      · simp [Complex.norm_exp_ofReal_mul_I]
      · have := Complex.norm_exp_ofReal_mul_I (-η); simpa using this)

/-- Doubly-controlled weak phase-kickback inverse on `((X × Bool) × Bool)` (acting on
`x = eY j`, `b₁ = true`, `b₂ = false`). -/
private noncomputable def ccWeakPhaseInv {Y : Finset X} (eY : Fin Y.card ≃ {y : X // y ∈ Y})
    (η : ℝ) (u : Fin Y.card → Bool) :
    EuclideanSpace ℂ ((X × Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Bool) :=
  diagUnitary
    (fun q =>
      if hx : q.1.1 ∈ Y then
        if q.1.2 && !q.2 && u (eY.symm ⟨q.1.1, hx⟩) then
          Complex.exp (-(2 * (η : ℂ) * Complex.I))
        else 1
      else 1)
    (fun q => by
      have h2 : ‖Complex.exp (-(2 * (η : ℂ) * Complex.I))‖ = 1 := by
        have := Complex.norm_exp_ofReal_mul_I (-(2 * η))
        simpa [mul_assoc] using this
      split_ifs <;> simp [h2])

/-- Doubly-controlled weak phase-kickback gate on `((X × Bool) × Bool)` (acting on
`x = eY j`, `b₁ = true`, `b₂ = true`). -/
private noncomputable def ccWeakPhase {Y : Finset X} (eY : Fin Y.card ≃ {y : X // y ∈ Y})
    (η : ℝ) (u : Fin Y.card → Bool) :
    EuclideanSpace ℂ ((X × Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Bool) :=
  diagUnitary
    (fun q =>
      if hx : q.1.1 ∈ Y then
        if q.1.2 && q.2 && u (eY.symm ⟨q.1.1, hx⟩) then
          Complex.exp (2 * (η : ℂ) * Complex.I)
        else 1
      else 1)
    (fun q => by
      have h1 : ‖Complex.exp (2 * (η : ℂ) * Complex.I)‖ = 1 := by
        have := Complex.norm_exp_ofReal_mul_I (2 * η)
        simpa [mul_assoc] using this
      split_ifs <;> simp [h1])

/-- Post-processing unitary `U_post` of Lemma 6.2 (eqs. (636)–(652) of `arXiv:2309.10887`) on
`((X × Bool) × Bool)`. -/
private noncomputable def lemma62Post (Z : Finset X) (x₀ : X) (hd : 0 < (Z.erase x₀).card) :
    EuclideanSpace ℂ ((X × Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Bool) :=
  let U_Yto0 : EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X :=
    unitaryMapUnit (unifSetState (Z.erase x₀)) (ket x₀) (norm_unifSetState hd) (norm_ket x₀)
  let step12 := (liftRight (A := X × Bool) hadamardGate).trans (liftRight (A := X × Bool) sdgGate)
  let step3 := liftLeft (B := Bool) (liftRight (A := X) hadamardGate)
  let step4 : EuclideanSpace ℂ ((X × Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Bool) :=
    { toLinearEquiv :=
        { toFun := fun v => WithLp.toLp 2 fun ⟨⟨x, b₁⟩, b₂⟩ =>
            if b₂ then v.ofLp ((x, b₁), true)
            else (U_Yto0 (WithLp.toLp 2 fun x' => v.ofLp ((x', b₁), false))).ofLp x
          invFun := fun v => WithLp.toLp 2 fun ⟨⟨x, b₁⟩, b₂⟩ =>
            if b₂ then v.ofLp ((x, b₁), true)
            else (U_Yto0.symm (WithLp.toLp 2 fun x' => v.ofLp ((x', b₁), false))).ofLp x
          map_add' := fun v₁ v₂ => by
            ext ⟨⟨x, b₁⟩, b₂⟩
            cases b₂ with
            | true => rfl
            | false =>
                have hadd : (WithLp.toLp 2 fun x' => (v₁ + v₂).ofLp ((x', b₁), false)) =
                    (WithLp.toLp 2 fun x' => v₁.ofLp ((x', b₁), false)) +
                    (WithLp.toLp 2 fun x' => v₂.ofLp ((x', b₁), false)) := by ext x'; rfl
                change (U_Yto0 _).ofLp x = (U_Yto0 _).ofLp x + (U_Yto0 _).ofLp x
                rw [hadd, map_add]; rfl
          map_smul' := fun c v => by
            ext ⟨⟨x, b₁⟩, b₂⟩
            cases b₂ with
            | true => rfl
            | false =>
                have hsm : (WithLp.toLp 2 fun x' => (c • v).ofLp ((x', b₁), false)) =
                    c • (WithLp.toLp 2 fun x' => v.ofLp ((x', b₁), false)) := by ext x'; rfl
                change (U_Yto0 _).ofLp x = c * (U_Yto0 _).ofLp x
                rw [hsm, map_smul]; rfl
          left_inv := fun v => by
            ext ⟨⟨x, b₁⟩, b₂⟩
            cases b₂ with
            | true => rfl
            | false =>
                change (U_Yto0.symm (WithLp.toLp 2 fun x' =>
                  (U_Yto0 (WithLp.toLp 2 fun x'' => v.ofLp ((x'', b₁), false))).ofLp x')).ofLp x =
                  v.ofLp ((x, b₁), false)
                have heq : (WithLp.toLp 2 fun x' =>
                    (U_Yto0 (WithLp.toLp 2 fun x'' => v.ofLp ((x'', b₁), false))).ofLp x') =
                    U_Yto0 (WithLp.toLp 2 fun x'' => v.ofLp ((x'', b₁), false)) := by ext x'; rfl
                rw [heq, U_Yto0.symm_apply_apply]
          right_inv := fun v => by
            ext ⟨⟨x, b₁⟩, b₂⟩
            cases b₂ with
            | true => rfl
            | false =>
                change (U_Yto0 (WithLp.toLp 2 fun x' =>
                  (U_Yto0.symm (WithLp.toLp 2 fun x'' =>
                    v.ofLp ((x'', b₁), false))).ofLp x')).ofLp x =
                  v.ofLp ((x, b₁), false)
                have heq : (WithLp.toLp 2 fun x' =>
                    (U_Yto0.symm (WithLp.toLp 2 fun x'' => v.ofLp ((x'', b₁), false))).ofLp x') =
                    U_Yto0.symm (WithLp.toLp 2 fun x'' => v.ofLp ((x'', b₁), false)) := by
                  ext x'; rfl
                rw [heq, U_Yto0.apply_symm_apply] }
      norm_map' := fun v => by
        have hsq : ‖WithLp.toLp 2 (fun q : (X × Bool) × Bool =>
            if q.2 then v.ofLp ((q.1.1, q.1.2), true)
            else (U_Yto0 (WithLp.toLp 2 fun x' => v.ofLp ((x', q.1.2), false))).ofLp q.1.1)‖ ^ 2 =
            ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [sum_comm,
            sum_comm (f := fun p : X × Bool => fun b₂ : Bool => ‖v.ofLp (p, b₂)‖ ^ 2),
            Fintype.sum_bool, Fintype.sum_bool]
          congr 1
          simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type]
          rw [sum_comm, sum_comm (f := fun x : X => fun b₁ : Bool => ‖v.ofLp ((x, b₁), false)‖ ^ 2)]
          refine sum_congr rfl fun b₁ _ => ?_
          have hnm := congrArg (· ^ 2)
            (U_Yto0.norm_map (WithLp.toLp 2 fun x' => v.ofLp ((x', b₁), false)))
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnm
          exact hnm
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let step5 : EuclideanSpace ℂ ((X × Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Bool) :=
    permUnitaryLB
      { toFun := fun ⟨⟨x, b₁⟩, b₂⟩ => ((x, b₁), if x = x₀ then b₂ else !b₂)
        invFun := fun ⟨⟨x, b₁⟩, b₂⟩ => ((x, b₁), if x = x₀ then b₂ else !b₂)
        left_inv := fun ⟨⟨x, b₁⟩, b₂⟩ => by by_cases hx : x = x₀ <;> simp [hx]
        right_inv := fun ⟨⟨x, b₁⟩, b₂⟩ => by by_cases hx : x = x₀ <;> simp [hx] }
  let step6 := liftRight (A := X × Bool) hadamardGate
  step12.trans (step3.trans (step4.trans (step5.trans step6)))

/-- Core algebraic verification of Lemma 6.2 (eqs. (628)–(656)): applying `symmPhaseGate`,
`ccWeakPhaseInv`, `ccWeakPhase`, and `lemma62Post` to `|unif_Y⟩ ⊗ |+⟩ ⊗ |+⟩` produces
`|ψ_{D, c_u}⟩ ⊗ |+⟩` identically. -/
private theorem lemma62_core_action (Z : Finset X) (x₀ : X) (hx₀ : x₀ ∈ Z)
    (hd : 0 < (Z.erase x₀).card) (eY : Fin (Z.erase x₀).card ≃ {y : X // y ∈ Z.erase x₀})
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (u : Fin (Z.erase x₀).card → Bool) (c : X → Bool)
    (hc0 : c x₀ = false) (hcY : ∀ j : Fin (Z.erase x₀).card, c (eY j).1 = u j) :
    let η := Real.arcsin (2 * Real.sqrt ε)
    let start : EuclideanSpace ℂ ((X × Bool) × Bool) :=
      tensorState (tensorState (unifSetState (Z.erase x₀)) ketPlus) ketPlus
    lemma62Post Z x₀ hd (ccWeakPhase eY η u (ccWeakPhaseInv eY η u (symmPhaseGate η start))) =
      tensorState (quantumSample (perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4) c) ketPlus := by
  intro η start
  have hsqrt_le : 2 * Real.sqrt ε ≤ 1 := by
    have h1 : Real.sqrt ε ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  have hsin_η : Real.sin η = 2 * Real.sqrt ε :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) hsqrt_le
  have hcos_η : Real.cos η = Real.sqrt (1 - 4 * ε) := by
    rw [show η = Real.arcsin (2 * Real.sqrt ε) from rfl, Real.cos_arcsin, mul_pow,
      Real.sq_sqrt hε0]
    norm_num
  have hinv2 := inv_sqrt_two_mul_self
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq]; exact hinv2
  have hexp_plus : Complex.exp ((η : ℂ) * Complex.I) =
      (Real.cos η : ℂ) + (Real.sin η : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (η : ℂ)
  have hexp_minus : Complex.exp (-(η : ℂ) * Complex.I) =
      (Real.cos η : ℂ) - (Real.sin η : ℂ) * Complex.I := by
    have := Complex.exp_mul_I (-(η : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg, neg_mul, Complex.ofReal_cos,
      Complex.ofReal_sin] at this ⊢
    rw [this]; ring
  set ψ0 := ccWeakPhase eY η u (ccWeakPhaseInv eY η u (symmPhaseGate η start))
  have hphase_combine : ∀ (b₁ b₂ : Bool) (x : X) (hx : x ∈ Z.erase x₀),
      ψ0.ofLp ((x, b₁), b₂) =
        ((Real.sqrt ((Z.erase x₀).card : ℝ))⁻¹ : ℂ) * (2 : ℂ)⁻¹ *
          (if b₁ then
            if u (eY.symm ⟨x, hx⟩) then
              (if b₂ then Complex.exp ((η : ℂ) * Complex.I)
               else Complex.exp (-(η : ℂ) * Complex.I))
            else
              (if b₂ then Complex.exp (-(η : ℂ) * Complex.I)
               else Complex.exp ((η : ℂ) * Complex.I))
           else
            if b₂ then Complex.exp (-(η : ℂ) * Complex.I)
            else Complex.exp ((η : ℂ) * Complex.I)) := by
    intro b₁ b₂ x hx
    have hstart_val : start.ofLp ((x, b₁), b₂) =
        ((Real.sqrt ((Z.erase x₀).card : ℝ))⁻¹ : ℂ) * (2 : ℂ)⁻¹ := by
      simp only [start, tensorState_apply, unifSetState, ketPlus, hx, ↓reduceIte]
      rw [mul_assoc, hinv2]
    have hmul_pos : Complex.exp (2 * (η : ℂ) * Complex.I) * Complex.exp (-(η : ℂ) * Complex.I) =
        Complex.exp ((η : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
    have hmul_neg : Complex.exp (-(2 * (η : ℂ) * Complex.I)) * Complex.exp ((η : ℂ) * Complex.I) =
        Complex.exp (-(η : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
    dsimp only [ψ0]
    rw [ccWeakPhase, diagUnitary_apply, ccWeakPhaseInv, diagUnitary_apply,
      symmPhaseGate, diagUnitary_apply, hstart_val]
    simp only [dite_eq_left hx]
    cases b₁ <;> cases b₂ <;> cases hu : u (eY.symm ⟨x, hx⟩) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.and_false,
        Bool.and_true, ↓reduceIte, Bool.false_eq_true, one_mul]
    all_goals
      try rw [← mul_assoc _ _ (((Real.sqrt ((Z.erase x₀).card : ℝ))⁻¹ : ℂ) * (2 : ℂ)⁻¹)]
      try rw [hmul_pos]
      try rw [hmul_neg]
      ring
  have hψ0_out : ∀ (x : X) (b₁ b₂ : Bool), x ∉ Z.erase x₀ → ψ0.ofLp ((x, b₁), b₂) = 0 := by
    intro x b₁ b₂ hx
    dsimp only [ψ0]
    rw [ccWeakPhase, diagUnitary_apply, ccWeakPhaseInv, diagUnitary_apply,
      symmPhaseGate, diagUnitary_apply]
    have h0 : start.ofLp ((x, b₁), b₂) = 0 := by
      simp only [start, tensorState_apply, unifSetState, ite_eq_right hx, zero_mul]
    rw [h0, mul_zero, mul_zero, mul_zero]
  set ψ3 := (liftLeft (B := Bool) (liftRight (A := X) hadamardGate))
    ((liftRight (A := X × Bool) sdgGate) ((liftRight (A := X × Bool) hadamardGate) ψ0))
  have hψ3_apply : ∀ (x : X) (b₁ b₂ : Bool),
      ψ3.ofLp ((x, b₁), b₂) =
        if hx : x ∈ Z.erase x₀ then
          if b₂ then
            if b₁ = u (eY.symm ⟨x, hx⟩) then
              (Real.sin η : ℂ) * ((Real.sqrt ((Z.erase x₀).card : ℝ))⁻¹ : ℂ)
            else 0
          else
            if b₁ then 0 else (Real.cos η : ℂ) * ((Real.sqrt ((Z.erase x₀).card : ℝ))⁻¹ : ℂ)
        else 0 := by
    intro x b₁ b₂
    dsimp only [ψ3]
    rw [liftLeft_apply, liftRight_apply, hadamardGate_apply]
    have hinner_val : ∀ b₁' : Bool,
        ((liftRight (A := X × Bool) sdgGate)
          ((liftRight (A := X × Bool) hadamardGate) ψ0)).ofLp ((x, b₁'), b₂) =
        (if b₂ then -Complex.I else 1) *
          (((Real.sqrt 2)⁻¹ : ℂ) *
            (if b₂ then ψ0.ofLp ((x, b₁'), false) - ψ0.ofLp ((x, b₁'), true)
             else ψ0.ofLp ((x, b₁'), false) + ψ0.ofLp ((x, b₁'), true))) := by
      intro b₁'
      rw [liftRight_apply, sdgGate, diagUnitary_apply]
      congr 1
      change ((liftRight (A := X × Bool) hadamardGate) ψ0).ofLp ((x, b₁'), b₂) = _
      rw [liftRight_apply, hadamardGate_apply]
    change ((Real.sqrt 2)⁻¹ : ℂ) *
        (if b₁ then
          ((liftRight (A := X × Bool) sdgGate)
            ((liftRight (A := X × Bool) hadamardGate) ψ0)).ofLp ((x, false), b₂) -
          ((liftRight (A := X × Bool) sdgGate)
            ((liftRight (A := X × Bool) hadamardGate) ψ0)).ofLp ((x, true), b₂)
        else
          ((liftRight (A := X × Bool) sdgGate)
            ((liftRight (A := X × Bool) hadamardGate) ψ0)).ofLp ((x, false), b₂) +
          ((liftRight (A := X × Bool) sdgGate)
            ((liftRight (A := X × Bool) hadamardGate) ψ0)).ofLp ((x, true), b₂)) = _
    rw [hinner_val false, hinner_val true]
    by_cases hx : x ∈ Z.erase x₀
    · rw [dite_eq_left hx]
      have hff := hphase_combine false false x hx
      have hft := hphase_combine false true x hx
      have htf := hphase_combine true false x hx
      have htt := hphase_combine true true x hx
      simp only [Bool.false_eq_true, ↓reduceIte] at hff hft htf htt
      cases hu : u (eY.symm ⟨x, hx⟩) <;> cases b₁ <;> cases b₂ <;>
        simp only [hu, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, one_mul, hff, hft, htf,
          htt, hexp_plus, hexp_minus]
      all_goals
        ring_nf
        first | done | (simp only [Complex.I_sq, hsq2]; ring)
    · rw [dite_eq_right hx]
      cases b₁ <;> cases b₂ <;> simp [hψ0_out x _ _ hx]
  unfold lemma62Post
  simp only [LinearIsometryEquiv.trans_apply]
  set U_Yto0 := unitaryMapUnit (unifSetState (Z.erase x₀)) (ket x₀) (norm_unifSetState hd)
    (norm_ket x₀)
  have hstep4 : ∀ (x : X) (b₁ b₂ : Bool),
      (if b₂ then ψ3.ofLp ((x, b₁), true)
       else (U_Yto0 (WithLp.toLp 2 fun x' => ψ3.ofLp ((x', b₁), false))).ofLp x) =
      if b₂ then
        if hx : x ∈ Z.erase x₀ then
          if b₁ = u (eY.symm ⟨x, hx⟩) then
            (Real.sin η : ℂ) * ((Real.sqrt ((Z.erase x₀).card : ℝ))⁻¹ : ℂ)
          else 0
        else 0
      else
        if x = x₀ ∧ b₁ = false then (Real.cos η : ℂ) else 0 := by
    intro x b₁ b₂
    cases b₂ with
    | true => simp only [↓reduceIte, hψ3_apply]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases b₁ with
        | true =>
            have h0 : (WithLp.toLp 2 fun x' : X => ψ3.ofLp ((x', true), false)) = 0 := by
              ext x'; rw [hψ3_apply]; simp
            rw [h0, map_zero]; simp
        | false =>
            have hvec : (WithLp.toLp 2 fun x' : X => ψ3.ofLp ((x', false), false)) =
                (Real.cos η : ℂ) • unifSetState (Z.erase x₀) := by
              ext x'
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hψ3_apply, unifSetState,
                Bool.false_eq_true, ↓reduceIte]
              by_cases hx' : x' ∈ Z.erase x₀ <;> simp only [hx', ↓reduceIte, ↓reduceDIte, mul_zero]
            rw [hvec, map_smul, unitaryMapUnit_apply]
            change (Real.cos η : ℂ) * (ket x₀).ofLp x = _
            by_cases hxx0 : x = x₀ <;> simp [ket_apply, hxx0]
  ext ⟨⟨x, b₁⟩, b₂⟩
  rw [liftRight_apply, tensorState_apply]
  have hbeforeH : ∀ b₂' : Bool,
      ((permUnitaryLB
        { toFun := fun ⟨⟨x, b₁⟩, b₂⟩ => ((x, b₁), if x = x₀ then b₂ else !b₂)
          invFun := fun ⟨⟨x, b₁⟩, b₂⟩ => ((x, b₁), if x = x₀ then b₂ else !b₂)
          left_inv := fun ⟨⟨x, b₁⟩, b₂⟩ => by by_cases hx : x = x₀ <;> simp [hx]
          right_inv := fun ⟨⟨x, b₁⟩, b₂⟩ => by by_cases hx : x = x₀ <;> simp [hx] })
        (WithLp.toLp 2 fun q : (X × Bool) × Bool =>
          if q.2 then ψ3.ofLp ((q.1.1, q.1.2), true)
          else (U_Yto0 (WithLp.toLp 2 fun x' => ψ3.ofLp ((x', q.1.2), false))).ofLp q.1.1)).ofLp
        ((x, b₁), b₂') =
      if b₂' then 0
      else (quantumSample (perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4) c).ofLp (x, b₁) := by
    intro b₂'
    rw [permUnitaryLB_apply]
    dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk]
    rw [hstep4 x b₁ (if x = x₀ then b₂' else !b₂')]
    by_cases hxx0 : x = x₀
    · subst hxx0
      cases b₂'
      · simp only [↓reduceIte, Bool.false_eq_true, true_and, quantumSample_apply, hc0,
          perturbedDeltaDist_x0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - 4 * ε), hcos_η]
      · simp
    · by_cases hxY : x ∈ Z.erase x₀
      · have hcx : c x = u (eY.symm ⟨x, hxY⟩) := by
          have := hcY (eY.symm ⟨x, hxY⟩)
          simpa using this
        have hsqrt_div : Real.sqrt (4 * ε / ((Z.erase x₀).card : ℝ)) =
            Real.sin η * (Real.sqrt ((Z.erase x₀).card : ℝ))⁻¹ := by
          rw [hsin_η, Real.sqrt_div (by linarith), show (4 : ℝ) * ε = 2 ^ 2 * ε by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
        have hnn_div : 0 ≤ 4 * ε / ((Z.erase x₀).card : ℝ) :=
          div_nonneg (by linarith) (Nat.cast_nonneg _)
        cases b₂'
        · simp only [hxx0, ↓reduceIte, Bool.not_false, hxY, ↓reduceDIte, Bool.false_eq_true,
            quantumSample_apply, hcx, perturbedDeltaDist_mem_erase Z x₀ hx₀ hd hε0 hε4 hxY]
          rw [ENNReal.toReal_ofReal hnn_div, hsqrt_div, Complex.ofReal_mul, Complex.ofReal_inv]
        · simp [hxx0]
      · have hnotZ : x ∉ Z := fun hxZ => hxY (mem_erase.mpr ⟨hxx0, hxZ⟩)
        cases b₂'
        · simp [hxx0, hxY, quantumSample_apply,
            perturbedDeltaDist_not_mem Z x₀ hx₀ hd hε0 hε4 hnotZ]
        · simp [hxx0]
  have hslice : (WithLp.toLp 2 fun b₂' : Bool =>
      ((permUnitaryLB
        { toFun := fun ⟨⟨x, b₁⟩, b₂⟩ => ((x, b₁), if x = x₀ then b₂ else !b₂)
          invFun := fun ⟨⟨x, b₁⟩, b₂⟩ => ((x, b₁), if x = x₀ then b₂ else !b₂)
          left_inv := fun ⟨⟨x, b₁⟩, b₂⟩ => by by_cases hx : x = x₀ <;> simp [hx]
          right_inv := fun ⟨⟨x, b₁⟩, b₂⟩ => by by_cases hx : x = x₀ <;> simp [hx] })
        (WithLp.toLp 2 fun q : (X × Bool) × Bool =>
          if q.2 then ψ3.ofLp ((q.1.1, q.1.2), true)
          else (U_Yto0 (WithLp.toLp 2 fun x' => ψ3.ofLp ((x', q.1.2), false))).ofLp q.1.1)).ofLp
        ((x, b₁), b₂')) =
      WithLp.toLp 2 fun b₂' =>
        if b₂' then 0
        else (quantumSample (perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4) c).ofLp (x, b₁) := by
    ext b₂'; exact hbeforeH b₂'
  trans (hadamardGate (WithLp.toLp 2 fun b₂' =>
      if b₂' then 0
      else (quantumSample (perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4) c).ofLp (x, b₁))).ofLp b₂
  · exact congrArg (fun v => (hadamardGate v).ofLp b₂) hslice
  · rw [hadamardGate_apply]
    cases b₂ <;> simp [ketPlus, mul_comm]

/-- **Lemma 6.2** (`lem:po_to_PACo`): explicit implementation of the PAC state-preparation oracle
`Q_u` on `(X × Bool) × Anc` for any finite ancilla register `Anc` with at least two basis states
(`eA : Bool ↪ Anc`), using one call to `c-O_u` and one call to `c-O_u†`. -/
noncomputable def pacOracleFromWeakPhase {Anc : Type*} [Fintype Anc]
    (eA : Bool ↪ Anc)
    (Z : Finset X) (x₀ : X) (hd : 0 < (Z.erase x₀).card)
    (eY : Fin (Z.erase x₀).card ≃ {y : X // y ∈ Z.erase x₀})
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (anc0 : EuclideanSpace ℂ Anc) (hanc : ‖anc0‖ = 1)
    (η : ℝ) (u : Fin (Z.erase x₀).card → Bool) :
    EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc) :=
  let embA : (X × Bool) × Bool ↪ (X × Bool) × Anc :=
    ⟨fun q => (q.1, eA q.2), fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (eA.injective h.2)⟩
  let start : EuclideanSpace ℂ ((X × Bool) × Bool) :=
    tensorState (tensorState (unifSetState (Z.erase x₀)) ketPlus) ketPlus
  have hstart : ‖start‖ = 1 := by
    simp [start, norm_tensorState, norm_unifSetState hd, norm_ketPlus]
  let V_in := unitaryMapUnit inState (embedState embA start) hin
    (by rw [norm_embedState, hstart])
  let V_anc := liftRight (A := X × Bool)
    (unitaryMapUnit (embedState eA ketPlus) anc0 (by rw [norm_embedState, norm_ketPlus]) hanc)
  V_in.trans
    ((extendById embA (symmPhaseGate η)).trans
      ((extendById embA (ccWeakPhaseInv eY η u)).trans
        ((extendById embA (ccWeakPhase eY η u)).trans
          ((extendById embA (lemma62Post Z x₀ hd)).trans V_anc))))

/-- **Lemma 6.2** (`lem:po_to_PACo`): `pacOracleFromWeakPhase` is a valid state-preparation oracle
for `(perturbedDeltaDist Z x₀, c)` whenever `c x₀ = false` and `c (eY j) = u j`. -/
theorem pacOracleFromWeakPhase_isStatePrepOracle {Anc : Type*} [Fintype Anc]
    (eA : Bool ↪ Anc)
    (Z : Finset X) (x₀ : X) (hx₀ : x₀ ∈ Z) (hd : 0 < (Z.erase x₀).card)
    (eY : Fin (Z.erase x₀).card ≃ {y : X // y ∈ Z.erase x₀})
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (anc0 : EuclideanSpace ℂ Anc) (hanc : ‖anc0‖ = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (u : Fin (Z.erase x₀).card → Bool) (c : X → Bool)
    (hc0 : c x₀ = false) (hcY : ∀ j : Fin (Z.erase x₀).card, c (eY j).1 = u j) :
    IsStatePrepOracle (perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4) c inState anc0
      (pacOracleFromWeakPhase eA Z x₀ hd eY inState hin anc0 hanc
        (Real.arcsin (2 * Real.sqrt ε)) u) := by
  classical
  let embA : (X × Bool) × Bool ↪ (X × Bool) × Anc :=
    ⟨fun q => (q.1, eA q.2), fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (eA.injective h.2)⟩
  rw [isStatePrepOracle_iff]
  unfold pacOracleFromWeakPhase
  simp only [LinearIsometryEquiv.trans_apply]
  rw [unitaryMapUnit_apply, extendById_embedState, extendById_embedState, extendById_embedState,
    extendById_embedState, lemma62_core_action Z x₀ hx₀ hd eY hε0 hε4 u c hc0 hcY]
  have hemb_tensor : embedState embA
      (tensorState (quantumSample (perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4) c) ketPlus) =
      tensorState (quantumSample (perturbedDeltaDist Z x₀ hx₀ hd hε0 hε4) c)
        (embedState eA ketPlus) := by
    ext ⟨p, a⟩
    by_cases ha : ∃ b : Bool, eA b = a
    · obtain ⟨b, rfl⟩ := ha
      change (embedState embA _).ofLp (embA (p, b)) = _
      rw [embedState_apply_mem, tensorState_apply, tensorState_apply, embedState_apply_mem]
    · have hna : ∀ b : Bool, eA b ≠ a := fun b hb => ha ⟨b, hb⟩
      have hne : ∀ q : (X × Bool) × Bool, embA q ≠ (p, a) := fun q hq =>
        hna q.2 (congrArg Prod.snd hq)
      rw [embedState_apply_not_mem embA _ hne, tensorState_apply,
        embedState_apply_not_mem eA _ hna, mul_zero]
  rw [hemb_tensor, liftRight_tensorState, unitaryMapUnit_apply]

end PerturbedDeltaAndLemma62

/-! ### Compiling a PAC learner into a `2T`-query weak phase-kickback circuit (Theorem 6.3 & 1.2) -/

section LowerBoundMain

variable {X : Type*} [Fintype X] [DecidableEq X]

private abbrev CompiledPhaseWork (X Anc W : Type*) :=
  Option (X × Bool) × Bool × Anc × W

private noncomputable def phaseEmbed {Anc W : Type*} {Y : Finset X}
    (hd : 0 < Y.card) (eY : Fin Y.card ≃ {y : X // y ∈ Y}) :
    ((((X × Bool) × Anc) × W) × Bool) ↪ (Fin Y.card × Bool) × CompiledPhaseWork X Anc W :=
  ⟨fun ⟨⟨⟨⟨x, b₁⟩, a⟩, w⟩, ctrl⟩ =>
    if hx : x ∈ Y then ((eY.symm ⟨x, hx⟩, ctrl), (none, b₁, a, w))
    else ((⟨0, hd⟩, false), (some (x, ctrl), b₁, a, w)),
   fun ⟨⟨⟨⟨x₁, b₁⟩, a₁⟩, w₁⟩, c₁⟩ ⟨⟨⟨⟨x₂, b₂⟩, a₂⟩, w₂⟩, c₂⟩ h => by
    by_cases hx1 : x₁ ∈ Y <;> by_cases hx2 : x₂ ∈ Y
    · simp only [hx1, hx2, ↓reduceDIte, Prod.mk.injEq] at h
      rcases h with ⟨⟨hj, rfl⟩, _, rfl, rfl, rfl⟩
      have hx : (⟨x₁, hx1⟩ : {y : X // y ∈ Y}) = ⟨x₂, hx2⟩ := eY.symm.injective hj
      have hx' : x₁ = x₂ := congrArg Subtype.val hx
      subst hx'; rfl
    · simp [hx1, hx2] at h
    · simp [hx1, hx2] at h
    · simp only [hx1, hx2, ↓reduceDIte, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨_, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      rfl⟩

private noncomputable def toffoliCtrl {Anc W : Type*} [Fintype Anc] [Fintype W] [DecidableEq Anc]
    (eA : Bool ↪ Anc) (targetB2 : Bool) :
    EuclideanSpace ℂ ((((X × Bool) × Anc) × W) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((((X × Bool) × Anc) × W) × Bool) :=
  permUnitaryLB
    { toFun := fun ⟨⟨⟨⟨x, b₁⟩, a⟩, w⟩, ctrl⟩ =>
        ((((x, b₁), a), w), if b₁ && decide (a = eA targetB2) then !ctrl else ctrl)
      invFun := fun ⟨⟨⟨⟨x, b₁⟩, a⟩, w⟩, ctrl⟩ =>
        ((((x, b₁), a), w), if b₁ && decide (a = eA targetB2) then !ctrl else ctrl)
      left_inv := fun ⟨⟨⟨⟨x, b₁⟩, a⟩, w⟩, ctrl⟩ => by
        by_cases h : b₁ && decide (a = eA targetB2) <;> simp [h]
      right_inv := fun ⟨⟨⟨⟨x, b₁⟩, a⟩, w⟩, ctrl⟩ => by
        by_cases h : b₁ && decide (a = eA targetB2) <;> simp [h] }

private theorem toffoli_phaseOracle_sim {Anc W : Type*} [Fintype Anc] [Fintype W] [DecidableEq Anc]
    (eA : Bool ↪ Anc) {Y : Finset X} (hd : 0 < Y.card)
    (eY : Fin Y.card ≃ {y : X // y ∈ Y}) (η : ℝ) (u : Fin Y.card → Bool)
    (targetB2 : Bool) (isInv : Bool)
    (ψ : EuclideanSpace ℂ (((X × Bool) × Anc) × W)) :
    let ι := phaseEmbed (Anc := Anc) (W := W) hd eY
    let Tgate := extendById ι (toffoliCtrl (X := X) (W := W) eA targetB2)
    let m : PhaseOracleMode := if isInv then .ctrlOracleInv else .ctrlOracle
    let embA : (X × Bool) × Bool ↪ (X × Bool) × Anc :=
      ⟨fun q => (q.1, eA q.2), fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (eA.injective h.2)⟩
    let ccGate : EuclideanSpace ℂ ((X × Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Bool) :=
      match targetB2, isInv with
      | false, true => ccWeakPhaseInv eY η u
      | false, false => (ccWeakPhaseInv eY η u).symm
      | true, false => ccWeakPhase eY η u
      | true, true => (ccWeakPhase eY η u).symm
    Tgate (phaseOracleGate m η u (Tgate (embedState ι (tensorState ψ (ket false))))) =
      embedState ι (tensorState (liftLeft (extendById embA ccGate) ψ) (ket false)) := by
  classical
  intro ι Tgate m embA ccGate
  let phaseAt : X → Bool → Anc → ℂ := fun x b₁ a =>
    if hx : x ∈ Y then
      if b₁ && decide (a = eA targetB2) && u (eY.symm ⟨x, hx⟩) then
        if isInv then Complex.exp (-(2 * (η : ℂ) * Complex.I))
        else Complex.exp (2 * (η : ℂ) * Complex.I)
      else 1
    else 1
  have hstar_pos : star (Complex.exp (2 * (η : ℂ) * Complex.I)) =
      Complex.exp (-(2 * (η : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_assoc, map_ofNat]
  have hstar_neg : star (Complex.exp (-(2 * (η : ℂ) * Complex.I))) =
      Complex.exp (2 * (η : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_assoc, map_ofNat]
  have hcc_diag : ∀ (v : EuclideanSpace ℂ ((X × Bool) × Anc)) (x : X) (b₁ : Bool) (a : Anc),
      (extendById embA ccGate v).ofLp ((x, b₁), a) = phaseAt x b₁ a * v.ofLp ((x, b₁), a) := by
    intro v x b₁ a
    by_cases ha : ∃ b₂ : Bool, eA b₂ = a
    · obtain ⟨b₂, rfl⟩ := ha
      change (extendById embA ccGate v).ofLp (embA ((x, b₁), b₂)) = _
      rw [extendById_apply_mem]
      cases targetB2 <;> cases isInv <;>
        simp only [ccGate, ccWeakPhaseInv, ccWeakPhase, diagUnitary_apply,
          diagUnitary_symm_apply, phaseAt, embA] <;>
        by_cases hx : x ∈ Y
      all_goals
        first
        | (simp only [hx, ↓reduceDIte]; cases b₁ <;> cases b₂ <;> cases hu : u (eY.symm ⟨x, hx⟩) <;>
            (simp [eA.injective.eq_iff, hstar_pos, hstar_neg]; rfl))
        | (simp [hx]; rfl)
    · have hna : ∀ b₂ : Bool, eA b₂ ≠ a := fun b₂ hb => ha ⟨b₂, hb⟩
      have hnex : ∀ q : (X × Bool) × Bool, embA q ≠ ((x, b₁), a) := fun q hq =>
        hna q.2 (congrArg Prod.snd hq)
      have hph1 : phaseAt x b₁ a = 1 := by
        dsimp only [phaseAt]
        by_cases hx : x ∈ Y
        · have hne : a ≠ eA targetB2 := (hna targetB2).symm
          simp [hx, hne]
        · simp [hx]
      rw [hph1, one_mul, extendById_apply_not_mem embA ccGate v hnex]
  have h1 : Tgate (embedState ι (tensorState ψ (ket false))) =
      embedState ι (toffoliCtrl (X := X) (W := W) eA targetB2 (tensorState ψ (ket false))) :=
    extendById_embedState ι _ _
  rw [h1]
  have hmid : phaseOracleGate m η u
      (embedState ι (toffoliCtrl (X := X) (W := W) eA targetB2 (tensorState ψ (ket false)))) =
      embedState ι (toffoliCtrl (X := X) (W := W) eA targetB2
        (tensorState (liftLeft (extendById embA ccGate) ψ) (ket false))) := by
    ext q
    by_cases hq : ∃ p, ι p = q
    · obtain ⟨⟨⟨⟨⟨x, b₁⟩, a⟩, w⟩, ctrl⟩, rfl⟩ := hq
      rw [embedState_apply_mem]
      by_cases hx : x ∈ Y
      · have hι : ι ((((x, b₁), a), w), ctrl) = ((eY.symm ⟨x, hx⟩, ctrl), (none, b₁, a, w)) := by
          change (if hx' : x ∈ Y then _ else _) = _
          rw [dite_eq_left hx]
        rw [hι, phaseOracleGate_apply, ← hι, embedState_apply_mem, toffoliCtrl,
          permUnitaryLB_apply, permUnitaryLB_apply]
        dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk]
        simp only [tensorState_apply, ket_apply, liftLeft_apply, hcc_diag]
        by_cases hcond : b₁ && decide (a = eA targetB2)
        · cases ctrl
          · simp [hcond]
          · simp only [hcond, ↓reduceIte, Bool.not_true, mul_one, phaseAt, hx, ↓reduceDIte]
            cases isInv <;> cases hu : u (eY.symm ⟨x, hx⟩) <;>
              simp [m, phaseFactor_ctrlOracle, phaseFactor_ctrlOracleInv, hu]
        · cases ctrl
          · simp only [hcond, ↓reduceIte, mul_one, phaseAt, hx, ↓reduceDIte, Bool.false_and,
              Bool.false_eq_true]
            cases isInv <;> simp [m, phaseFactor_ctrlOracle, phaseFactor_ctrlOracleInv]
          · simp [hcond]
      · have hι : ι ((((x, b₁), a), w), ctrl) = ((⟨0, hd⟩, false), (some (x, ctrl), b₁, a, w)) := by
          change (if hx' : x ∈ Y then _ else _) = _
          rw [dite_eq_right hx]
        rw [hι, phaseOracleGate_apply, ← hι]
        have hph : phaseFactor m η u ⟨0, hd⟩ false = 1 := by
          cases isInv <;> simp [m, phaseFactor_ctrlOracle, phaseFactor_ctrlOracleInv]
        rw [hph, one_mul, embedState_apply_mem, toffoliCtrl, permUnitaryLB_apply,
          permUnitaryLB_apply]
        dsimp only [Equiv.symm_mk, Equiv.coe_fn_mk]
        simp only [tensorState_apply, liftLeft_apply, hcc_diag, phaseAt, hx, ↓reduceDIte, one_mul]
    · have hnq : ∀ p, ι p ≠ q := fun p hp => hq ⟨p, hp⟩
      rcases q with ⟨⟨j, b⟩, w'⟩
      rw [phaseOracleGate_apply, embedState_apply_not_mem ι _ hnq, mul_zero,
        embedState_apply_not_mem ι _ hnq]
  rw [hmid, extendById_embedState]
  congr 1
  ext ⟨⟨⟨⟨x, b₁⟩, a⟩, w⟩, ctrl⟩
  simp only [toffoliCtrl, permUnitaryLB_apply]
  by_cases h : b₁ = true ∧ a = eA targetB2 <;> simp [h]

private theorem weakPhaseRunPrefix_congr {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool)
    {t₁ t₂ : ℕ} (h : t₁ = t₂) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) :
    alg.runPrefix η u t₁ h₁ = alg.runPrefix η u t₂ h₂ := by
  subst h; rfl

/-- Compile any `T`-query `QuantumOracleCircuit` into a `2 * T`-query `WeakPhaseQueryCircuit`
that simulates `alg` with oracle `pacOracleFromWeakPhase` and outputs the restriction of `alg`'s
predicted hypothesis to `Y`. -/
private noncomputable def compilePACToWeakPhase {Anc W : Type*} [Fintype Anc] [Fintype W]
    [DecidableEq Anc]
    (eA : Bool ↪ Anc)
    (Z : Finset X) (x₀ : X) (hd : 0 < (Z.erase x₀).card)
    (eY : Fin (Z.erase x₀).card ≃ {y : X // y ∈ Z.erase x₀})
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (anc0 : EuclideanSpace ℂ Anc) (hanc : ‖anc0‖ = 1)
    (η : ℝ) {T : ℕ} (alg : QuantumOracleCircuit X Anc W (X → Bool) T) :
    WeakPhaseQueryCircuit (Z.erase x₀).card (CompiledPhaseWork X Anc W)
      (Fin (Z.erase x₀).card → Bool) (2 * T) :=
  let ι := phaseEmbed (Anc := Anc) (W := W) hd eY
  let embA : (X × Bool) × Bool ↪ (X × Bool) × Anc :=
    ⟨fun q => (q.1, eA q.2), fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (eA.injective h.2)⟩
  let start : EuclideanSpace ℂ ((X × Bool) × Bool) :=
    tensorState (tensorState (unifSetState (Z.erase x₀)) ketPlus) ketPlus
  have hstart : ‖start‖ = 1 := by
    simp [start, norm_tensorState, norm_unifSetState hd, norm_ketPlus]
  let V_in := unitaryMapUnit inState (embedState embA start) hin
    (by rw [norm_embedState, hstart])
  let V_anc := liftRight (A := X × Bool)
    (unitaryMapUnit (embedState eA ketPlus) anc0 (by rw [norm_embedState, norm_ketPlus]) hanc)
  let U_preA := V_in.trans (extendById embA (symmPhaseGate η))
  let U_postA := (extendById embA (lemma62Post Z x₀ hd)).trans V_anc
  let liftOnBig : (EuclideanSpace ℂ (((X × Bool) × Anc) × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((X × Bool) × Anc) × W)) →
      (EuclideanSpace ℂ ((Fin (Z.erase x₀).card × Bool) × CompiledPhaseWork X Anc W) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin (Z.erase x₀).card × Bool) × CompiledPhaseWork X Anc W)) :=
    fun U => extendById ι (liftLeft (B := Bool) U)
  let T0 := extendById ι (toffoliCtrl (X := X) (W := W) eA false)
  let T1 := extendById ι (toffoliCtrl (X := X) (W := W) eA true)
  let preGate : Fin T → _ := fun t =>
    if alg.isInv t then (liftOnBig (liftLeft U_postA.symm)).trans T1
    else (liftOnBig (liftLeft U_preA)).trans T0
  let midGate : Fin T → _ := fun t =>
    if alg.isInv t then T1.trans T0 else T0.trans T1
  let postGate : Fin T → _ := fun t =>
    if alg.isInv t then T0.trans (liftOnBig (liftLeft U_preA.symm))
    else T1.trans (liftOnBig (liftLeft U_postA))
  { init := embedState ι (tensorState alg.init (ket false))
    norm_init := by
      rw [norm_embedState, norm_tensorState, alg.norm_init, norm_ket, mul_one]
    mode := fun s => if s.1 % 2 = 0 then .ctrlOracleInv else .ctrlOracle
    step := fun s =>
      if hT0 : T = 0 then
        liftOnBig (alg.step 0)
      else if s.1 = 0 then
        (liftOnBig (alg.step 0)).trans (preGate ⟨0, Nat.pos_of_ne_zero hT0⟩)
      else if hsEnd : s.1 = 2 * T then
        (postGate ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero hT0) Nat.one_pos⟩).trans
          (liftOnBig (alg.step ⟨T, Nat.lt_succ_self T⟩))
      else if s.1 % 2 = 1 then
        midGate ⟨s.1 / 2, by omega⟩
      else
        let t := s.1 / 2
        (postGate ⟨t - 1, by omega⟩).trans
          ((liftOnBig (alg.step ⟨t, by omega⟩)).trans (preGate ⟨t, by omega⟩))
    out := fun q =>
      match q.2.1 with
      | none =>
          let x : X := (eY q.1.1).1
          let h := alg.out (((x, q.2.2.1), q.2.2.2.1), q.2.2.2.2)
          fun j => h (eY j).1
      | some xc =>
          let h := alg.out (((xc.1, q.2.2.1), q.2.2.2.1), q.2.2.2.2)
          fun j => h (eY j).1 }

private theorem compilePACToWeakPhase_run {Anc W : Type*} [Fintype Anc] [Fintype W]
    [DecidableEq Anc]
    (eA : Bool ↪ Anc)
    (Z : Finset X) (x₀ : X) (hd : 0 < (Z.erase x₀).card)
    (eY : Fin (Z.erase x₀).card ≃ {y : X // y ∈ Z.erase x₀})
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (anc0 : EuclideanSpace ℂ Anc) (hanc : ‖anc0‖ = 1)
    (η : ℝ) (u : Fin (Z.erase x₀).card → Bool)
    {T : ℕ} (alg : QuantumOracleCircuit X Anc W (X → Bool) T) :
    (compilePACToWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η alg).run η u =
      embedState (phaseEmbed (Anc := Anc) (W := W) hd eY)
        (tensorState
          (alg.run (pacOracleFromWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η u))
          (ket false)) := by
  let ι := phaseEmbed (Anc := Anc) (W := W) hd eY
  let Q := pacOracleFromWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η u
  let C := compilePACToWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η alg
  let embA : (X × Bool) × Bool ↪ (X × Bool) × Anc :=
    ⟨fun q => (q.1, eA q.2), fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (eA.injective h.2)⟩
  let start : EuclideanSpace ℂ ((X × Bool) × Bool) :=
    tensorState (tensorState (unifSetState (Z.erase x₀)) ketPlus) ketPlus
  have hstart : ‖start‖ = 1 := by
    simp [start, norm_tensorState, norm_unifSetState hd, norm_ketPlus]
  let V_in := unitaryMapUnit inState (embedState embA start) hin
    (by rw [norm_embedState, hstart])
  let V_anc := liftRight (A := X × Bool)
    (unitaryMapUnit (embedState eA ketPlus) anc0 (by rw [norm_embedState, norm_ketPlus]) hanc)
  let U_preA := V_in.trans (extendById embA (symmPhaseGate η))
  let U_postA := (extendById embA (lemma62Post Z x₀ hd)).trans V_anc
  let liftOnBig : (EuclideanSpace ℂ (((X × Bool) × Anc) × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((X × Bool) × Anc) × W)) → _ :=
    fun U => extendById ι (liftLeft (B := Bool) U)
  let T0 := extendById ι (toffoliCtrl (X := X) (W := W) eA false)
  let T1 := extendById ι (toffoliCtrl (X := X) (W := W) eA true)
  let preGate : Fin T → _ := fun t =>
    if alg.isInv t then (liftOnBig (liftLeft U_postA.symm)).trans T1
    else (liftOnBig (liftLeft U_preA)).trans T0
  let midGate : Fin T → _ := fun t =>
    if alg.isInv t then T1.trans T0 else T0.trans T1
  let postGate : Fin T → _ := fun t =>
    if alg.isInv t then T0.trans (liftOnBig (liftLeft U_preA.symm))
    else T1.trans (liftOnBig (liftLeft U_postA))
  have hlift_emb : ∀ (U : EuclideanSpace ℂ (((X × Bool) × Anc) × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((X × Bool) × Anc) × W)) (ψ : EuclideanSpace ℂ (((X × Bool) × Anc) × W)),
      liftOnBig U (embedState ι (tensorState ψ (ket false))) =
        embedState ι (tensorState (U ψ) (ket false)) := by
    intro U ψ
    exact (extendById_embedState ι (liftLeft (B := Bool) U) _).trans
      (by rw [liftLeft_tensorState])
  have hone_call : ∀ (t : Fin T) (ψ : EuclideanSpace ℂ (((X × Bool) × Anc) × W)),
      postGate t (phaseOracleGate .ctrlOracle η u
        (midGate t (phaseOracleGate .ctrlOracleInv η u
          (preGate t (embedState ι (tensorState ψ (ket false))))))) =
      embedState ι (tensorState
        (liftLeft (if alg.isInv t then Q.symm else Q) ψ) (ket false)) := by
    intro t ψ
    cases hinv : alg.isInv t
    · dsimp only [preGate, midGate, postGate]
      rw [hinv]
      simp only [Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.trans_apply]
      rw [hlift_emb]
      have hs1 := toffoli_phaseOracle_sim eA hd eY η u false true (liftLeft U_preA ψ)
      dsimp only at hs1
      change (liftOnBig (liftLeft U_postA))
        (T1 ((phaseOracleGate .ctrlOracle η u) (T1 (T0 ((phaseOracleGate .ctrlOracleInv η u)
          (T0 (embedState ι (tensorState (liftLeft U_preA ψ) (ket false))))))))) = _
      rw [show T0 ((phaseOracleGate .ctrlOracleInv η u)
          (T0 (embedState ι (tensorState (liftLeft U_preA ψ) (ket false))))) = _ from hs1]
      have hs2 := toffoli_phaseOracle_sim eA hd eY η u true false
        (liftLeft (extendById embA (ccWeakPhaseInv eY η u)) (liftLeft U_preA ψ))
      dsimp only at hs2
      rw [show T1 ((phaseOracleGate .ctrlOracle η u)
          (T1 (embedState ι (tensorState
            (liftLeft (extendById embA (ccWeakPhaseInv eY η u)) (liftLeft U_preA ψ))
            (ket false))))) = _ from hs2]
      rw [hlift_emb]
      congr 2
      have hQeq : Q = U_preA.trans
          ((extendById embA (ccWeakPhaseInv eY η u)).trans
            ((extendById embA (ccWeakPhase eY η u)).trans U_postA)) := by
        ext v; rfl
      rw [hQeq]
      simp only [← liftLeft_trans, LinearIsometryEquiv.trans_apply]
      rfl
    · dsimp only [preGate, midGate, postGate]
      rw [hinv]
      simp only [↓reduceIte, LinearIsometryEquiv.trans_apply]
      rw [hlift_emb]
      have hs1 := toffoli_phaseOracle_sim eA hd eY η u true true (liftLeft U_postA.symm ψ)
      dsimp only at hs1
      change (liftOnBig (liftLeft U_preA.symm))
        (T0 ((phaseOracleGate .ctrlOracle η u) (T0 (T1 ((phaseOracleGate .ctrlOracleInv η u)
          (T1 (embedState ι (tensorState (liftLeft U_postA.symm ψ) (ket false))))))))) = _
      rw [show T1 ((phaseOracleGate .ctrlOracleInv η u)
          (T1 (embedState ι (tensorState (liftLeft U_postA.symm ψ) (ket false))))) = _ from hs1]
      have hs2 := toffoli_phaseOracle_sim eA hd eY η u false false
        (liftLeft (extendById embA (ccWeakPhase eY η u).symm) (liftLeft U_postA.symm ψ))
      dsimp only at hs2
      rw [show T0 ((phaseOracleGate .ctrlOracle η u)
          (T0 (embedState ι (tensorState
            (liftLeft (extendById embA (ccWeakPhase eY η u).symm) (liftLeft U_postA.symm ψ))
            (ket false))))) = _ from hs2]
      rw [hlift_emb]
      congr 2
      have hQsymm : Q.symm = U_postA.symm.trans
          ((extendById embA (ccWeakPhase eY η u).symm).trans
            ((extendById embA (ccWeakPhaseInv eY η u).symm).trans U_preA.symm)) := by
        apply LinearIsometryEquiv.ext
        intro v
        apply Q.injective
        rw [Q.apply_symm_apply]
        have hQeq : Q = U_preA.trans
            ((extendById embA (ccWeakPhaseInv eY η u)).trans
              ((extendById embA (ccWeakPhase eY η u)).trans U_postA)) := by
          ext w; rfl
        rw [hQeq]
        simp only [LinearIsometryEquiv.trans_apply, ← extendById_symm,
          LinearIsometryEquiv.apply_symm_apply]
      rw [hQsymm]
      simp only [← liftLeft_trans, LinearIsometryEquiv.trans_apply]
      rfl
  by_cases hT0 : T = 0
  · subst hT0
    rw [WeakPhaseQueryCircuit.run_eq_runPrefix, QuantumOracleCircuit.run_eq_runPrefix,
      WeakPhaseQueryCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
    have hstep0 : C.step 0 = liftOnBig (alg.step 0) := by
      dsimp only [C, compilePACToWeakPhase]
      rw [dite_eq_left rfl]
    rw [hstep0]
    exact hlift_emb (alg.step 0) alg.init
  · have hinv_lt : ∀ (t : ℕ) (ht : t < T),
        C.runPrefix η u (2 * t) (by omega) =
          preGate ⟨t, ht⟩ (embedState ι (tensorState (alg.runPrefix Q t ht.le) (ket false))) := by
      intro t
      induction t with
      | zero =>
          intro ht
          rw [weakPhaseRunPrefix_congr C η u (Nat.mul_zero 2) _ (Nat.zero_le _),
            WeakPhaseQueryCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
          have hstep0 : C.step 0 = (liftOnBig (alg.step 0)).trans (preGate ⟨0, ht⟩) := by
            dsimp only [C, compilePACToWeakPhase]
            rw [dite_eq_right hT0, ite_eq_left (Fin.val_zero _)]
          rw [hstep0, LinearIsometryEquiv.trans_apply,
            show C.init = embedState ι (tensorState alg.init (ket false)) from rfl, hlift_emb]
      | succ t ih =>
          intro ht
          have ht_lt : t < T := Nat.lt_of_succ_lt ht
          have hprev := ih ht_lt
          have hstep1 : C.runPrefix η u (2 * t + 1) (by omega) =
              midGate ⟨t, ht_lt⟩ (phaseOracleGate .ctrlOracleInv η u
                (C.runPrefix η u (2 * t) (by omega))) := by
            rw [WeakPhaseQueryCircuit.runPrefix_succ]
            have hmode : C.mode ⟨2 * t, by omega⟩ = .ctrlOracleInv := by
              dsimp only [C, compilePACToWeakPhase]
              rw [ite_eq_left (by omega : (2 * t) % 2 = 0)]
            have hstep : C.step ⟨2 * t + 1, by omega⟩ = midGate ⟨t, ht_lt⟩ := by
              dsimp only [C, compilePACToWeakPhase]
              rw [dite_eq_right hT0, ite_eq_right (by omega : 2 * t + 1 ≠ 0),
                dite_eq_right (by omega : 2 * t + 1 ≠ 2 * T),
                ite_eq_left (by omega : (2 * t + 1) % 2 = 1)]
              have hfin : (⟨(2 * t + 1) / 2, by omega⟩ : Fin T) = ⟨t, ht_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin]
            rw [hmode, hstep]
          have hle2 : (2 * t + 1) + 1 ≤ 2 * T := by omega
          have hstep2 : C.runPrefix η u (2 * (t + 1)) (by omega) =
              (preGate ⟨t + 1, ht⟩)
                (liftOnBig (alg.step ⟨t + 1, Nat.lt_succ_of_le ht.le⟩)
                  (postGate ⟨t, ht_lt⟩ (phaseOracleGate .ctrlOracle η u
                    (C.runPrefix η u (2 * t + 1) (by omega))))) := by
            rw [weakPhaseRunPrefix_congr C η u (by omega : 2 * (t + 1) = (2 * t + 1) + 1) _ hle2,
              WeakPhaseQueryCircuit.runPrefix_succ]
            have hmode : C.mode ⟨2 * t + 1, hle2⟩ = .ctrlOracle := by
              dsimp only [C, compilePACToWeakPhase]
              rw [ite_eq_right (by omega : (2 * t + 1) % 2 ≠ 0)]
            have hstep : C.step ⟨(2 * t + 1) + 1, Nat.lt_succ_of_le hle2⟩ =
                (postGate ⟨t, ht_lt⟩).trans
                  ((liftOnBig (alg.step ⟨t + 1, Nat.lt_succ_of_le ht.le⟩)).trans
                    (preGate ⟨t + 1, ht⟩)) := by
              dsimp only [C, compilePACToWeakPhase]
              rw [dite_eq_right hT0, ite_eq_right (by omega : (2 * t + 1) + 1 ≠ 0),
                dite_eq_right (by omega : (2 * t + 1) + 1 ≠ 2 * T),
                ite_eq_right (by omega : ((2 * t + 1) + 1) % 2 ≠ 1)]
              have hdiv : ((2 * t + 1) + 1) / 2 = t + 1 := by omega
              have hidx1 : (⟨((2 * t + 1) + 1) / 2 - 1, by omega⟩ : Fin T) = ⟨t, ht_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              have hidx2 : (⟨((2 * t + 1) + 1) / 2, by omega⟩ : Fin (T + 1)) =
                  ⟨t + 1, Nat.lt_succ_of_le ht.le⟩ := Fin.ext hdiv
              have hidx3 : (⟨((2 * t + 1) + 1) / 2, by omega⟩ : Fin T) = ⟨t + 1, ht⟩ :=
                Fin.ext hdiv
              rw [hidx1, hidx2, hidx3]
            rw [hmode, hstep, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
          rw [hstep2, hstep1, hprev, hone_call ⟨t, ht_lt⟩, hlift_emb,
            QuantumOracleCircuit.runPrefix_succ]
    have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    have hTm1 : T - 1 < T := Nat.sub_lt hTpos Nat.one_pos
    have hprev := hinv_lt (T - 1) hTm1
    have hstep1 : C.runPrefix η u (2 * (T - 1) + 1) (by omega) =
        midGate ⟨T - 1, hTm1⟩ (phaseOracleGate .ctrlOracleInv η u
          (C.runPrefix η u (2 * (T - 1)) (by omega))) := by
      rw [WeakPhaseQueryCircuit.runPrefix_succ]
      have hmode : C.mode ⟨2 * (T - 1), by omega⟩ = .ctrlOracleInv := by
        dsimp only [C, compilePACToWeakPhase]
        rw [ite_eq_left (by omega : (2 * (T - 1)) % 2 = 0)]
      have hstep : C.step ⟨2 * (T - 1) + 1, by omega⟩ = midGate ⟨T - 1, hTm1⟩ := by
        dsimp only [C, compilePACToWeakPhase]
        rw [dite_eq_right hT0, ite_eq_right (by omega : 2 * (T - 1) + 1 ≠ 0),
          dite_eq_right (by omega : 2 * (T - 1) + 1 ≠ 2 * T),
          ite_eq_left (by omega : (2 * (T - 1) + 1) % 2 = 1)]
        have hfin : (⟨(2 * (T - 1) + 1) / 2, by omega⟩ : Fin T) = ⟨T - 1, hTm1⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
      rw [hmode, hstep]
    have hle_fin : (2 * (T - 1) + 1) + 1 ≤ 2 * T := by omega
    rw [WeakPhaseQueryCircuit.run_eq_runPrefix,
      weakPhaseRunPrefix_congr C η u (by omega : 2 * T = (2 * (T - 1) + 1) + 1) le_rfl hle_fin,
      WeakPhaseQueryCircuit.runPrefix_succ]
    have hmode : C.mode ⟨2 * (T - 1) + 1, hle_fin⟩ = .ctrlOracle := by
      dsimp only [C, compilePACToWeakPhase]
      rw [ite_eq_right (by omega : (2 * (T - 1) + 1) % 2 ≠ 0)]
    have hstep : C.step ⟨(2 * (T - 1) + 1) + 1, Nat.lt_succ_of_le hle_fin⟩ =
        (postGate ⟨T - 1, hTm1⟩).trans (liftOnBig (alg.step ⟨T, Nat.lt_succ_self T⟩)) := by
      dsimp only [C, compilePACToWeakPhase]
      rw [dite_eq_right hT0, ite_eq_right (by omega : (2 * (T - 1) + 1) + 1 ≠ 0),
        dite_eq_left (by omega : (2 * (T - 1) + 1) + 1 = 2 * T)]
    rw [hmode, hstep, LinearIsometryEquiv.trans_apply, hstep1, hprev, hone_call ⟨T - 1, hTm1⟩,
      hlift_emb, QuantumOracleCircuit.run_eq_runPrefix]
    congr 2
    have hTsuc : T = (T - 1) + 1 := (Nat.sub_add_cancel hTpos).symm
    have hrun_alg : alg.runPrefix Q T le_rfl = alg.runPrefix Q ((T - 1) + 1) (by omega) := by
      have hcongr : ∀ {a b : ℕ} (h : a = b) (ha : a ≤ T) (hb : b ≤ T),
          alg.runPrefix Q a ha = alg.runPrefix Q b hb := fun h _ _ => by subst h; rfl
      exact hcongr hTsuc le_rfl (by omega)
    rw [hrun_alg, QuantumOracleCircuit.runPrefix_succ]
    have hidxT : (⟨(T - 1) + 1, Nat.lt_succ_of_le (by omega : (T - 1) + 1 ≤ T)⟩ : Fin (T + 1)) =
        ⟨T, Nat.lt_succ_self T⟩ := Fin.ext hTsuc.symm
    rw [hidxT]

private theorem compilePACToWeakPhase_outputPMF {Anc W : Type*} [Fintype Anc] [Fintype W]
    [DecidableEq Anc]
    (eA : Bool ↪ Anc)
    (Z : Finset X) (x₀ : X) (hd : 0 < (Z.erase x₀).card)
    (eY : Fin (Z.erase x₀).card ≃ {y : X // y ∈ Z.erase x₀})
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (anc0 : EuclideanSpace ℂ Anc) (hanc : ‖anc0‖ = 1)
    (η : ℝ) (u : Fin (Z.erase x₀).card → Bool)
    {T : ℕ} (alg : QuantumOracleCircuit X Anc W (X → Bool) T) :
    (compilePACToWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η alg).outputPMF η u =
      (alg.outputPMF (pacOracleFromWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η u)).map
        (fun h j => h (eY j).1) := by
  classical
  set ι := phaseEmbed (Anc := Anc) (W := W) hd eY
  set Q := pacOracleFromWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η u
  set C := compilePACToWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η alg
  apply PMF.ext
  intro v
  rw [WeakPhaseQueryCircuit.outputPMF_eq_measureOut, measureOut_eq_ofReal_measureProb,
    PMF.map_apply, tsum_fintype, QuantumOracleCircuit.outputPMF_eq_measureOut]
  have hrhs : ENNReal.ofReal (∑ p : ((X × Bool) × Anc) × W,
      if (fun j => alg.out p (eY j).1) = v then ‖(alg.run Q).ofLp p‖ ^ 2 else 0) =
      ∑ h : X → Bool,
        if v = (fun j => h (eY j).1) then measureOut (alg.run Q) (alg.norm_run Q) alg.out h
        else 0 := by
    simp_rw [measureOut_eq_ofReal_measureProb]
    have hnn : ∀ h : X → Bool,
        0 ≤ (if v = (fun j => h (eY j).1) then
          measureProb (alg.run Q) (univ.filter fun p => alg.out p = h) else 0) := by
      intro h; split_ifs <;> [exact measureProb_nonneg _ _; exact le_rfl]
    have hite : ∀ h : X → Bool,
        (if v = (fun j => h (eY j).1) then
          ENNReal.ofReal (measureProb (alg.run Q) (univ.filter fun p => alg.out p = h)) else 0) =
        ENNReal.ofReal (if v = (fun j => h (eY j).1) then
          measureProb (alg.run Q) (univ.filter fun p => alg.out p = h) else 0) := by
      intro h; split_ifs <;> simp
    simp_rw [hite, ← ENNReal.ofReal_sum_of_nonneg fun h _ => hnn h]
    congr 1
    simp only [measureProb, sum_filter]
    have hpush : ∀ h : X → Bool,
        (if v = (fun j => h (eY j).1) then
          ∑ p : ((X × Bool) × Anc) × W, if alg.out p = h then ‖(alg.run Q).ofLp p‖ ^ 2 else 0
        else 0) =
        ∑ p : ((X × Bool) × Anc) × W,
          if v = (fun j => h (eY j).1) then
            (if alg.out p = h then ‖(alg.run Q).ofLp p‖ ^ 2 else 0)
          else 0 := fun h => by split_ifs <;> simp
    simp_rw [hpush]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single (alg.out p)]
    · by_cases hv : v = (fun j => alg.out p (eY j).1)
      · simp [hv]
      · have hv' : (fun j => alg.out p (eY j).1) ≠ v := Ne.symm hv
        simp [hv, hv']
    · intro h _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_univ _) hnot
  refine Eq.trans ?_ (hrhs.trans (sum_congr rfl fun b _ => by split_ifs <;> rfl))
  congr 1
  rw [compilePACToWeakPhase_run]
  simp only [measureProb, sum_filter]
  rw [← sum_subset (subset_univ (univ.map ι))]
  · rw [sum_map, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool]
    have htrue : ‖(embedState (phaseEmbed hd eY) (tensorState
        (alg.run (pacOracleFromWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η u))
        (ket false))).ofLp (ι (p, true))‖ ^ 2 = 0 := by
      change ‖(embedState ι (tensorState (alg.run Q) (ket false))).ofLp (ι (p, true))‖ ^ 2 = 0
      rw [embedState_apply_mem, tensorState_apply, ket_apply]; simp
    have hfalse : ‖(embedState (phaseEmbed hd eY) (tensorState
        (alg.run (pacOracleFromWeakPhase eA Z x₀ hd eY inState hin anc0 hanc η u))
        (ket false))).ofLp (ι (p, false))‖ ^ 2 = ‖(alg.run Q).ofLp p‖ ^ 2 := by
      change ‖(embedState ι (tensorState (alg.run Q) (ket false))).ofLp (ι (p, false))‖ ^ 2 = _
      rw [embedState_apply_mem, tensorState_apply, ket_apply]; simp
    have hout : C.out (ι (p, false)) = fun j => alg.out p (eY j).1 := by
      rcases p with ⟨⟨⟨x, b₁⟩, a⟩, w⟩
      have hι : ι ((((x, b₁), a), w), false) =
          if hx : x ∈ Z.erase x₀ then ((eY.symm ⟨x, hx⟩, false), (none, b₁, a, w))
          else ((⟨0, hd⟩, false), (some (x, false), b₁, a, w)) := rfl
      by_cases hx : x ∈ Z.erase x₀
      · rw [hι, dite_eq_left hx]
        simp [C, compilePACToWeakPhase]
      · rw [hι, dite_eq_right hx]
        simp [C, compilePACToWeakPhase]
    simp [htrue, hfalse, hout]
  · intro q _ hnot
    have hnq : ∀ p, ι p ≠ q := fun p hp => hnot (mem_map.mpr ⟨p, mem_univ p, hp⟩)
    rw [embedState_apply_not_mem ι _ hnq]
    simp

omit [DecidableEq X] in
/-- **Theorem 6.3** (shattered-set form of **Theorem 1.2**): if concept class `C` shatters a finite
set `Z` of size `d + 1` (`d ≥ 1`), then any `T`-query quantum PAC learner for `C` (with ancilla
dimension `≥ 2`, accuracy `0 < ε ≤ 1/4`, failure probability `0 ≤ δ < 1/3`) makes at least
`((1 - 3 δ)² / (64 √ε)) * d` queries to `Q` and `Q†`. -/
theorem quantum_pac_lower_bound_of_shattered {Anc W : Type*} [Fintype Anc] [Fintype W]
    {C : ConceptClass X Bool} {Z : Finset X} {d : ℕ}
    (hd : 0 < d) (hZcard : Z.card = d + 1) (hshat : SetShatters C (Z : Set X))
    (hAnc : 2 ≤ Fintype.card Anc)
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 3)
    {T : ℕ} (alg : QuantumOracleCircuit X Anc W (X → Bool) T)
    (hpac : IsQuantumPACLearner C ε δ inState anc0 alg) :
    (1 - 3 * δ) ^ 2 * (d : ℝ) / (64 * Real.sqrt ε) ≤ (T : ℝ) := by
  classical
  have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hZne
  have hYcard : (Z.erase x₀).card = d := by
    rw [card_erase_of_mem hx₀, hZcard]; omega
  have hdY : 0 < (Z.erase x₀).card := hYcard ▸ hd
  let eY : Fin (Z.erase x₀).card ≃ {y : X // y ∈ Z.erase x₀} :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe (Z.erase x₀)).symm)).trans
      (Fintype.equivFin {y : X // y ∈ Z.erase x₀}).symm
  have htwo_anc : ∃ a₀ a₁ : Anc, a₀ ≠ a₁ :=
    Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Anc)
  obtain ⟨a₀, a₁, ha_ne⟩ := htwo_anc
  let eA : Bool ↪ Anc :=
    ⟨fun b => if b then a₁ else a₀, fun b₁ b₂ h => by
      cases b₁ <;> cases b₂ <;> simp_all [Ne.symm]⟩
  set D := perturbedDeltaDist Z x₀ hx₀ hdY hε0.le hε4
  set η := Real.arcsin (2 * Real.sqrt ε)
  set algP := compilePACToWeakPhase eA Z x₀ hdY eY inState hin anc0 hanc η alg
  have hpac_fail := (isQuantumPACLearner_iff_failure_le hδ0 (by linarith)).mp hpac
  have hrec : ∀ u : Fin (Z.erase x₀).card → Bool,
      1 - δ ≤ ((algP.outputPMF η u).toOuterMeasure
        {v | (3 / 4 : ℝ) * ((Z.erase x₀).card : ℝ) ≤
          ((univ.filter fun j : Fin (Z.erase x₀).card => v j = u j).card : ℝ)}).toReal := by
    intro u
    let S : Set X := {x | ∃ hx : x ∈ Z.erase x₀, u (eY.symm ⟨x, hx⟩) = true}
    have hSZ : S ⊆ (Z : Set X) := fun x ⟨hx, _⟩ => mem_of_mem_erase hx
    obtain ⟨c, hcC, hcS⟩ := hshat S hSZ
    have hc0 : c x₀ = false := by
      by_contra htrue
      have hct : c x₀ = true := by cases h : c x₀ <;> simp_all
      have hmem : x₀ ∈ c ⁻¹' {true} ∩ (Z : Set X) := ⟨hct, hx₀⟩
      rw [hcS] at hmem
      exact Finset.notMem_erase x₀ Z hmem.1
    have hcY : ∀ j : Fin (Z.erase x₀).card, c (eY j).1 = u j := by
      intro j
      have hmem_iff : (eY j).1 ∈ c ⁻¹' {true} ∩ (Z : Set X) ↔ (eY j).1 ∈ S := by rw [hcS]
      have hZmem : (eY j).1 ∈ (Z : Set X) := mem_of_mem_erase (eY j).2
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hZmem, and_true,
        S, Set.mem_ofPred_eq] at hmem_iff
      cases huj : u j
      · cases hcj : c (eY j).1
        · rfl
        · obtain ⟨hx, hu⟩ := hmem_iff.mp hcj
          have : eY.symm ⟨(eY j).1, hx⟩ = j := by apply eY.injective; simp
          rw [this, huj] at hu; simp at hu
      · exact hmem_iff.mpr ⟨(eY j).2, by
          have : eY.symm ⟨(eY j).1, (eY j).2⟩ = j := by apply eY.injective; simp
          rw [this, huj]⟩
    have hQ := pacOracleFromWeakPhase_isStatePrepOracle eA Z x₀ hx₀ hdY eY inState hin anc0 hanc
      hε0.le hε4 u c hc0 hcY
    have hfail_u := hpac_fail D c hcC _ hQ
    have hfail_real : ((alg.outputPMF
        (pacOracleFromWeakPhase eA Z x₀ hdY eY inState hin anc0 hanc η u)).toOuterMeasure
        {h | ε < classifierDist D h c}).toReal ≤ δ :=
      (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hδ0).mp hfail_u
    have hcomp := toOuterMeasure_toReal_add_compl
      (alg.outputPMF (pacOracleFromWeakPhase eA Z x₀ hdY eY inState hin anc0 hanc η u))
      {h | classifierDist D h c ≤ ε}
    have hcompl_eq : {h : X → Bool | classifierDist D h c ≤ ε}ᶜ =
        {h | ε < classifierDist D h c} := by ext h; simp
    rw [hcompl_eq] at hcomp
    have hpac_real : 1 - δ ≤ ((alg.outputPMF
        (pacOracleFromWeakPhase eA Z x₀ hdY eY inState hin anc0 hanc η u)).toOuterMeasure
        {h | classifierDist D h c ≤ ε}).toReal := by linarith
    have hsub : {h : X → Bool | classifierDist D h c ≤ ε} ⊆
        (fun h j => h (eY j).1) ⁻¹'
          {v | (3 / 4 : ℝ) * ((Z.erase x₀).card : ℝ) ≤
            ((univ.filter fun j : Fin (Z.erase x₀).card => v j = u j).card : ℝ)} := by
      intro h hh
      have hdR : (0 : ℝ) < (Z.erase x₀).card := Nat.cast_pos.mpr hdY
      have hdis_le : ((univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 ≠ u j).card : ℝ) *
          (4 * ε / ((Z.erase x₀).card : ℝ)) ≤ classifierDist D h c := by
        have hcd_eq : classifierDist D h c = ∑ x : X, if h x ≠ c x then (D x).toReal else 0 := by
          have h1 := classifierDist_eq_toOuterMeasure D h c
          rw [PMF.toOuterMeasure_apply_fintype] at h1
          have h2 := congrArg ENNReal.toReal h1
          rw [ENNReal.toReal_ofReal (classifierDist_nonneg D h c),
            ENNReal.toReal_sum (fun x _ => by
              by_cases hx : h x ≠ c x <;> simp [Set.indicator, hx, D.apply_ne_top])] at h2
          rw [h2]
          refine sum_congr rfl fun x _ => by by_cases hx : h x ≠ c x <;> simp [Set.indicator, hx]
        rw [hcd_eq]
        calc ((univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 ≠ u j).card : ℝ) *
              (4 * ε / ((Z.erase x₀).card : ℝ))
            = ∑ j : Fin (Z.erase x₀).card,
                if h (eY j).1 ≠ c (eY j).1 then (D (eY j).1).toReal else 0 := by
              rw [card_filter, Nat.cast_sum, sum_mul]
              refine sum_congr rfl fun j _ => ?_
              rw [hcY j, perturbedDeltaDist_mem_erase Z x₀ hx₀ hdY hε0.le hε4 (eY j).2,
                ENNReal.toReal_ofReal (by positivity)]
              split_ifs <;> ring
          _ = ∑ y : {y : X // y ∈ Z.erase x₀}, if h y.1 ≠ c y.1 then (D y.1).toReal else 0 :=
              Equiv.sum_comp eY (fun y : {y : X // y ∈ Z.erase x₀} =>
                if h y.1 ≠ c y.1 then (D y.1).toReal else 0)
          _ = ∑ x ∈ Z.erase x₀, if h x ≠ c x then (D x).toReal else 0 :=
              Finset.sum_coe_sort (Z.erase x₀)
                (fun x => if h x ≠ c x then (D x).toReal else 0)
          _ ≤ ∑ x : X, if h x ≠ c x then (D x).toReal else 0 :=
              sum_le_univ_sum_of_nonneg fun x => by
                split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]
      have hdis_card : ((univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 ≠ u j).card : ℝ) ≤
          ((Z.erase x₀).card : ℝ) / 4 := by
        have hmul : ((univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 ≠ u j).card : ℝ) *
            (4 * ε / ((Z.erase x₀).card : ℝ)) ≤ ε := hdis_le.trans hh
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have hcross := (mul_le_iff_le_one_right hε0).mp (by
          have : ε * (4 * ((univ.filter fun j : Fin (Z.erase x₀).card =>
              h (eY j).1 ≠ u j).card : ℝ) / ((Z.erase x₀).card : ℝ)) ≤ ε := by
            linarith [show ((univ.filter fun j : Fin (Z.erase x₀).card =>
              h (eY j).1 ≠ u j).card : ℝ) * (4 * ε / ((Z.erase x₀).card : ℝ)) =
              ε * (4 * ((univ.filter fun j : Fin (Z.erase x₀).card =>
                h (eY j).1 ≠ u j).card : ℝ) / ((Z.erase x₀).card : ℝ)) by ring]
          exact this)
        rw [div_le_one hdR] at hcross
        linarith
      have hpart : (univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 = u j).card +
          (univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 ≠ u j).card =
          (Z.erase x₀).card := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (Z.erase x₀).card)))
          (p := fun j => h (eY j).1 = u j)
        simpa [Fintype.card_fin] using this
      have hpartR : ((univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 = u j).card : ℝ) +
          ((univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 ≠ u j).card : ℝ) =
          ((Z.erase x₀).card : ℝ) := by exact_mod_cast hpart
      change (3 / 4 : ℝ) * ((Z.erase x₀).card : ℝ) ≤
        ((univ.filter fun j : Fin (Z.erase x₀).card => h (eY j).1 = u j).card : ℝ)
      linarith
    rw [compilePACToWeakPhase_outputPMF, PMF.toOuterMeasure_map_apply]
    exact hpac_real.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub))
  have hlb := phase_oracle_lower_bound hdY η hδ1 algP hrec
  have hsin_η : Real.sin η = 2 * Real.sqrt ε := by
    have hsqrt_le : 2 * Real.sqrt ε ≤ 1 := by
      have : Real.sqrt ε ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
      linarith
    exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) hsqrt_le
  rw [hYcard, hsin_η, abs_of_pos (by positivity : 0 < 2 * Real.sqrt ε)] at hlb
  push_cast at hlb
  rw [div_le_iff₀ (by positivity : 0 < 64 * Real.sqrt ε)]
  linarith

omit [DecidableEq X] in
/-- **Theorem 1.2** (`eqn:q_low_bound`) / **Theorem 6.3**: for any concept class `C` of finite
VC dimension `vcDim C ≥ 2`, any `T`-query quantum PAC learner with ancilla dimension `≥ 2`
requires at least `((1 - 3 δ)² / (128 √ε)) * vcDim C` calls to `Q` and `Q†`. -/
theorem quantum_pac_lower_bound {Anc W : Type*} [Fintype Anc] [Fintype W]
    {C : ConceptClass X Bool} (hfin : HasFiniteVCDim C)
    (hvc : 2 ≤ Cslib.MachineLearning.PACLearning.vcDim C)
    (hAnc : 2 ≤ Fintype.card Anc)
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 3)
    {T : ℕ} (alg : QuantumOracleCircuit X Anc W (X → Bool) T)
    (hpac : IsQuantumPACLearner C ε δ inState anc0 alg) :
    (1 - 3 * δ) ^ 2 * (Cslib.MachineLearning.PACLearning.vcDim C : ℝ) / (128 * Real.sqrt ε) ≤
      (T : ℝ) := by
  have hex : ∃ Z : Finset X, SetShatters C (Z : Set X) ∧
      Z.card = Cslib.MachineLearning.PACLearning.vcDim C := by
    let S : Set ℕ := {n : ℕ | ∃ W : Finset X, W.card = n ∧ SetShatters C (W : Set X)}
    have hne : S.Nonempty := by
      by_contra h
      have h0 : Cslib.MachineLearning.PACLearning.vcDim C = 0 := by
        change sSup S = 0
        rw [Set.not_nonempty_iff_eq_empty.mp h, csSup_empty, Nat.bot_eq_zero]
      omega
    have hmem : Cslib.MachineLearning.PACLearning.vcDim C ∈ S := Nat.sSup_mem hne hfin
    obtain ⟨Z, hZc, hZs⟩ := hmem
    exact ⟨Z, hZs, hZc⟩
  obtain ⟨Z, hshat, hZcard⟩ := hex
  have hd : 0 < Cslib.MachineLearning.PACLearning.vcDim C - 1 := by omega
  have hZcard' : Z.card = (Cslib.MachineLearning.PACLearning.vcDim C - 1) + 1 := by omega
  have hlb := quantum_pac_lower_bound_of_shattered hd hZcard' hshat hAnc hin hanc hε0 hε4 hδ0 hδ1
    alg hpac
  have hhalf : (Cslib.MachineLearning.PACLearning.vcDim C : ℝ) / 2 ≤
      ((Cslib.MachineLearning.PACLearning.vcDim C - 1 : ℕ) : ℝ) := by
    have h2 : Cslib.MachineLearning.PACLearning.vcDim C ≤
        2 * (Cslib.MachineLearning.PACLearning.vcDim C - 1) := by omega
    have h2R : (Cslib.MachineLearning.PACLearning.vcDim C : ℝ) ≤
        2 * ((Cslib.MachineLearning.PACLearning.vcDim C - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hnn : 0 ≤ (1 - 3 * δ) ^ 2 / (64 * Real.sqrt ε) := by positivity
  calc (1 - 3 * δ) ^ 2 * (Cslib.MachineLearning.PACLearning.vcDim C : ℝ) / (128 * Real.sqrt ε)
      = ((1 - 3 * δ) ^ 2 / (64 * Real.sqrt ε)) *
          ((Cslib.MachineLearning.PACLearning.vcDim C : ℝ) / 2) := by ring
    _ ≤ ((1 - 3 * δ) ^ 2 / (64 * Real.sqrt ε)) *
          ((Cslib.MachineLearning.PACLearning.vcDim C - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hhalf hnn
    _ = (1 - 3 * δ) ^ 2 * ((Cslib.MachineLearning.PACLearning.vcDim C - 1 : ℕ) : ℝ) /
          (64 * Real.sqrt ε) := by ring
    _ ≤ (T : ℝ) := hlb

end LowerBoundMain

end Papers.arxiv_2309_10887
