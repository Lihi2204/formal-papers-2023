module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Section2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Joint Non-Vacuity and Counterexamples for Nonautonomous $C^r$-Topological Equivalence

This module constructs an explicit autonomous diagonal contraction system on `Vec n` (`n > 0`)
satisfying all standing and local hypotheses `(2.3)`, **(P1)--(P5)**, **(N)**, and `K * γ < α` of
Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence involving
contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`). Using this model and an
auxiliary negative-perturbation variant, we establish:

* Joint non-vacuity of all standing and local hypotheses (`joint_standing_hypotheses_nonvacuous`).
* Disproofs of the literal upper and lower bounds in Proposition 2.4 (`\label{1}`,
  `main.tex:201-207`) and of uniqueness in Proposition 2.2 (`\label{10}`, `main.tex:180-188`)
  without the initial condition `X(0, η) = 0`.
* Disproofs under standard Lean axioms of Lemma 3.3 (`\label{lema infinito}`,
  `main.tex:359-364`) in both its full `t ≥ 0` and restricted `t > 0` forms, the uniform-in-time
  continuity claim of Lemma 3.5 (`\label{zj uc}`, `main.tex:553, 598-602`), and the claim that the
  Palmer--Lin maps `(H, G)` constructed in Section 3 witness Definitions 3.1, 4.1, or 5.1
  (`main.tex:247-340, 611-628, 774-776, 886-887`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Concrete Model Systems -/

/-- Autonomous diagonal contraction matrix `A(t) = -2 I_n` on `Vec n`. -/
def modelA (n : ℕ) (_ : ℝ) : LinOp n :=
  (-2 : ℝ) • ContinuousLinearMap.id ℝ (Vec n)

theorem modelA_def (n : ℕ) :
    modelA n = fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ (Vec n) := by rfl

@[simp]
theorem modelA_apply (n : ℕ) (t : ℝ) :
    modelA n t = (-2 : ℝ) • ContinuousLinearMap.id ℝ (Vec n) := by rfl

/-- Transition matrix `Φ(t, s) = e^{-2(t - s)} I_n` of `x' = -2 x`. -/
def modelPhi (n : ℕ) (t s : ℝ) : LinOp n :=
  Real.exp (-2 * (t - s)) • ContinuousLinearMap.id ℝ (Vec n)

theorem modelPhi_def (n : ℕ) :
    modelPhi n = fun t s ↦ Real.exp (-2 * (t - s)) • ContinuousLinearMap.id ℝ (Vec n) := by rfl

@[simp]
theorem modelPhi_apply (n : ℕ) (t s : ℝ) :
    modelPhi n t s = Real.exp (-2 * (t - s)) • ContinuousLinearMap.id ℝ (Vec n) := by rfl

/-- Unbounded linear perturbation `f(t, y) = y` satisfying **(P2)--(P5)** with `γ = 1, μ = 0`. -/
def modelF (n : ℕ) (_ : ℝ) (y : Vec n) : Vec n :=
  y

theorem modelF_def (n : ℕ) :
    modelF n = fun _ y ↦ y := by rfl

@[simp]
theorem modelF_apply (n : ℕ) (t : ℝ) (y : Vec n) :
    modelF n t y = y := by rfl

/-- Nonlinear solution flow `y(t, τ, η) = e^{-(t - τ)} η` of `y' = -2 y + y = -y`. -/
def modelY (n : ℕ) (t τ : ℝ) (η : Vec n) : Vec n :=
  Real.exp (-(t - τ)) • η

theorem modelY_def (n : ℕ) :
    modelY n = fun t τ η ↦ Real.exp (-(t - τ)) • η := by rfl

@[simp]
theorem modelY_apply (n : ℕ) (t τ : ℝ) (η : Vec n) :
    modelY n t τ η = Real.exp (-(t - τ)) • η := by rfl

/-- Explicit solution `z^*(s; (t, ξ)) = (e^s - 1) e^{-2(s - t)} ξ` of the Volterra equation (3.2)
for the model system. -/
def modelZStar (n : ℕ) (s t : ℝ) (ξ : Vec n) : Vec n :=
  ((Real.exp s - 1) * Real.exp (-2 * (s - t))) • ξ

theorem modelZStar_def (n : ℕ) :
    modelZStar n = fun s t ξ ↦ ((Real.exp s - 1) * Real.exp (-2 * (s - t))) • ξ := by rfl

@[simp]
theorem modelZStar_apply (n : ℕ) (s t : ℝ) (ξ : Vec n) :
    modelZStar n s t ξ = ((Real.exp s - 1) * Real.exp (-2 * (s - t))) • ξ := by rfl

/-- Explicit Palmer--Lin map `H(t, ξ) = e^t ξ` on the model system. -/
def modelH (n : ℕ) (t : ℝ) (ξ : Vec n) : Vec n :=
  Real.exp t • ξ

theorem modelH_def (n : ℕ) :
    modelH n = fun t ξ ↦ Real.exp t • ξ := by rfl

@[simp]
theorem modelH_apply (n : ℕ) (t : ℝ) (ξ : Vec n) :
    modelH n t ξ = Real.exp t • ξ := by rfl

/-- Explicit inverse Palmer--Lin map `G(t, η) = e^{-t} η` on the model system. -/
def modelG (n : ℕ) (t : ℝ) (η : Vec n) : Vec n :=
  Real.exp (-t) • η

theorem modelG_def (n : ℕ) :
    modelG n = fun t η ↦ Real.exp (-t) • η := by rfl

@[simp]
theorem modelG_apply (n : ℕ) (t : ℝ) (η : Vec n) :
    modelG n t η = Real.exp (-t) • η := by rfl

/-- Auxiliary negative perturbation `f_-(t, y) = -y` used to refute the literal lower bound of
Proposition 2.4. -/
def modelFNeg (n : ℕ) (_ : ℝ) (y : Vec n) : Vec n :=
  -y

theorem modelFNeg_def (n : ℕ) :
    modelFNeg n = fun _ y ↦ -y := by rfl

@[simp]
theorem modelFNeg_apply (n : ℕ) (t : ℝ) (y : Vec n) :
    modelFNeg n t y = -y := by rfl

/-- Solution flow `y_-(t, τ, η) = e^{-3(t - τ)} η` of `y' = -2 y - y = -3 y`. -/
def modelYNeg (n : ℕ) (t τ : ℝ) (η : Vec n) : Vec n :=
  Real.exp (-3 * (t - τ)) • η

theorem modelYNeg_def (n : ℕ) :
    modelYNeg n = fun t τ η ↦ Real.exp (-3 * (t - τ)) • η := by rfl

@[simp]
theorem modelYNeg_apply (n : ℕ) (t τ : ℝ) (η : Vec n) :
    modelYNeg n t τ η = Real.exp (-3 * (t - τ)) • η := by rfl

/-! ### 2. Unit Basis Helpers and Explicit Closed-Form Evaluations -/

/-- First standard basis vector in `Vec n` for `0 < n`. -/
private def unitVec {n : ℕ} (hn : 0 < n) : Vec n :=
  EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩

private theorem norm_unitVec {n : ℕ} (hn : 0 < n) : ‖unitVec hn‖ = 1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩

private theorem norm_id_vec {n : ℕ} (hn : 0 < n) :
    ‖ContinuousLinearMap.id ℝ (Vec n)‖ = 1 := by
  refine le_antisymm ContinuousLinearMap.norm_id_le ?_
  have h := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.id ℝ (Vec n)) (unitVec hn)
  simpa [norm_unitVec hn] using h

/-- Uniform boundedness `(2.3)` for `modelA n` with `M = 2` whenever `0 < n`. -/
theorem modelA_isUniformlyBounded {n : ℕ} (hn : 0 < n) :
    IsUniformlyBoundedMatrix (modelA n) 2 := by
  have hnorm : ∀ s : ℝ, ‖modelA n s‖ = 2 := by
    intro s
    rw [modelA_apply, norm_smul, norm_id_vec hn]
    norm_num
  refine ⟨continuous_const, by norm_num, ?_, ?_⟩
  · rintro _ ⟨s, _, rfl⟩
    dsimp only
    rw [hnorm s]
  · intro b hb
    have hmem : ‖modelA n 0‖ ∈ (fun s : ℝ ↦ ‖modelA n s‖) '' Ici (0 : ℝ) :=
      ⟨0, le_rfl, rfl⟩
    have hle := hb hmem
    rwa [hnorm 0] at hle

/-- `modelPhi n` is the transition matrix of `modelA n`. -/
theorem modelPhi_isTransitionMatrix (n : ℕ) :
    IsTransitionMatrix (modelA n) (modelPhi n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-2 * (p.1 - p.2))) := by fun_prop
    exact hc.smul continuous_const
  · intro t _
    simp
  · intro t s r _ _ _
    ext ξ
    simp only [ContinuousLinearMap.comp_apply, modelPhi_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]
    have harg : -2 * (t - s) + -2 * (s - r) = -2 * (t - r) := by ring
    rw [harg]
  · intro t s _ _ ξ
    have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * (τ - s)) (-2) t := by
      simpa using ((hasDerivAt_id t).sub_const s).const_mul (-2 : ℝ)
    have h3 := h1.exp.smul_const ξ
    refine h3.congr_deriv ?_
    simp only [modelA_apply, modelPhi_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    refine congrArg (· • ξ) ?_
    ring
  · intro t s _ _ ξ
    have h1 : HasDerivAt (fun σ : ℝ ↦ -2 * (t - σ)) 2 s := by
      have hs : HasDerivAt (fun σ : ℝ ↦ t - σ) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t
      simpa using hs.const_mul (-2 : ℝ)
    have h3 := h1.exp.smul_const ξ
    refine h3.congr_deriv ?_
    simp only [modelA_apply, modelPhi_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← neg_smul]
    refine congrArg (· • ξ) ?_
    ring

/-- `modelY n` is the nonlinear solution flow for `(modelA n, modelF n)`. -/
theorem modelY_isNonlinearFlow (n : ℕ) :
    IsNonlinearFlow (modelA n) (modelF n) (modelY n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ × Vec n ↦ Real.exp (-(p.1 - p.2.1))) := by fun_prop
    exact hc.smul (continuous_snd.comp continuous_snd)
  · intro τ _ η
    simp
  · intro t s τ _ _ _ η
    simp only [modelY_apply, smul_smul, ← Real.exp_add]
    refine congrArg (· • η) ?_
    congr 1
    ring
  · intro t τ _ _ η
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s - τ)) (-1) t :=
      ((hasDerivAt_id t).sub_const τ).neg
    have h3 := h1.exp.smul_const η
    refine h3.congr_deriv ?_
    simp only [modelA_apply, modelF_apply, modelY_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul]
    rw [← add_smul]
    refine congrArg (· • η) ?_
    ring

/-- `modelYNeg n` is the nonlinear solution flow for `(modelA n, modelFNeg n)`. -/
theorem modelYNeg_isNonlinearFlow (n : ℕ) :
    IsNonlinearFlow (modelA n) (modelFNeg n) (modelYNeg n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ × Vec n ↦ Real.exp (-3 * (p.1 - p.2.1))) := by fun_prop
    exact hc.smul (continuous_snd.comp continuous_snd)
  · intro τ _ η
    simp
  · intro t s τ _ _ _ η
    simp only [modelYNeg_apply, smul_smul, ← Real.exp_add]
    refine congrArg (· • η) ?_
    congr 1
    ring
  · intro t τ _ _ η
    have h1 : HasDerivAt (fun s : ℝ ↦ -3 * (s - τ)) (-3) t := by
      simpa using ((hasDerivAt_id t).sub_const τ).const_mul (-3 : ℝ)
    have h3 := h1.exp.smul_const η
    refine h3.congr_deriv ?_
    simp only [modelA_apply, modelFNeg_apply, modelYNeg_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    rw [← neg_smul, ← add_smul]
    refine congrArg (· • η) ?_
    ring

/-- `modelPhi n` satisfies **(P1)** with `K = 1` and `α = 2`. -/
theorem modelPhi_satisfiesP1 (n : ℕ) :
    SatisfiesP1 (modelPhi n) 1 2 := by
  rw [satisfiesP1_iff]
  refine ⟨by norm_num, by norm_num, fun t s _ _ ↦ ?_⟩
  rw [modelPhi_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  calc Real.exp (-2 * (t - s)) * ‖ContinuousLinearMap.id ℝ (Vec n)‖
      ≤ Real.exp (-2 * (t - s)) * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_pos _).le
    _ = Real.exp (-2 * (t - s)) := mul_one _

/-- `modelF n` satisfies **(P2)** with Lipschitz constant `γ = 1`. -/
theorem modelF_satisfiesP2 (n : ℕ) :
    SatisfiesP2 (modelF n) 1 := by
  rw [satisfiesP2_iff]
  refine ⟨continuous_snd, by norm_num, fun _ _ y₁ y₂ ↦ ?_⟩
  simp

/-- `modelF n` satisfies **(P3)** with `μ = 0`. -/
theorem modelF_satisfiesP3 (n : ℕ) :
    SatisfiesP3 (modelF n) 0 := by
  rw [satisfiesP3_iff]
  refine ⟨le_rfl, fun _ _ ↦ by simp, fun x ↦ ⟨‖x‖, fun _ _ ↦ by simp⟩⟩

/-- `modelF n` satisfies **(P4)**. -/
theorem modelF_satisfiesP4 (n : ℕ) :
    SatisfiesP4 (modelF n) := by
  rw [satisfiesP4_iff]
  intro _ _ R
  exact ⟨R, fun x hx ↦ by simpa using hx⟩

/-- `modelF n` satisfies **(P5)** for every `r ≥ 1`. -/
theorem modelF_satisfiesP5 (n : ℕ) :
    ∀ r : ℕ, 1 ≤ r → SatisfiesP5 (modelF n) r := by
  intro r hr
  rw [satisfiesP5_iff]
  refine ⟨hr, continuous_snd, fun _ _ ↦ contDiff_id, fun k hk ↦ ?_⟩
  have hcont : Continuous (iteratedFDeriv ℝ k (id : Vec n → Vec n)) :=
    (contDiff_id (𝕜 := ℝ) (E := Vec n) (n := (r : WithTop ℕ∞))).continuous_iteratedFDeriv
      (hm := by exact_mod_cast hk)
  have hcomp : Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (modelF n p.1) p.2) :=
    hcont.comp continuous_snd
  exact hcomp.continuousOn

/-- `modelFNeg n` satisfies **(P2)** with `γ = 1`. -/
theorem modelFNeg_satisfiesP2 (n : ℕ) :
    SatisfiesP2 (modelFNeg n) 1 := by
  rw [satisfiesP2_iff]
  refine ⟨continuous_snd.neg, by norm_num, fun _ _ y₁ y₂ ↦ ?_⟩
  simp only [modelFNeg_apply, one_mul]
  rw [neg_sub_neg, norm_sub_rev]

/-- `modelFNeg n` satisfies **(P3)** with `μ = 0`. -/
theorem modelFNeg_satisfiesP3 (n : ℕ) :
    SatisfiesP3 (modelFNeg n) 0 := by
  rw [satisfiesP3_iff]
  refine ⟨le_rfl, fun _ _ ↦ by simp, fun x ↦ ⟨‖x‖, fun _ _ ↦ by simp⟩⟩

/-- `modelFNeg n` satisfies **(P4)**. -/
theorem modelFNeg_satisfiesP4 (n : ℕ) :
    SatisfiesP4 (modelFNeg n) := by
  rw [satisfiesP4_iff]
  intro _ _ R
  exact ⟨R, fun x hx ↦ by simpa using hx⟩

/-- `modelFNeg n` satisfies **(P5)** for every `r ≥ 1`. -/
theorem modelFNeg_satisfiesP5 (n : ℕ) :
    ∀ r : ℕ, 1 ≤ r → SatisfiesP5 (modelFNeg n) r := by
  intro r hr
  rw [satisfiesP5_iff]
  refine ⟨hr, continuous_snd.neg, fun _ _ ↦ contDiff_neg, fun k hk ↦ ?_⟩
  have hcont : Continuous (iteratedFDeriv ℝ k (Neg.neg : Vec n → Vec n)) :=
    (contDiff_neg (𝕜 := ℝ) (F := Vec n) (n := (r : WithTop ℕ∞))).continuous_iteratedFDeriv
      (hm := by exact_mod_cast hk)
  have hcomp : Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (modelFNeg n p.1) p.2) :=
    hcont.comp continuous_snd
  exact hcomp.continuousOn

/-- Termwise integration of the truncated exponential Taylor tail. -/
private theorem integral_sum_taylor_tail (m : ℕ) (s : ℝ) :
    (∫ r in (0 : ℝ)..s, ∑ k ∈ Finset.range m, r ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      ∑ k ∈ Finset.range m, s ^ (k + 2) / ((k + 2).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcont : Continuous (fun r : ℝ ↦
        ∑ k ∈ Finset.range m, r ^ (k + 1) / ((k + 1).factorial : ℝ)) := by fun_prop
    have hterm : Continuous (fun r : ℝ ↦ r ^ (m + 1) / ((m + 1).factorial : ℝ)) := by fun_prop
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 s)
      (hterm.intervalIntegrable 0 s), ih]
    congr 1
    rw [intervalIntegral.integral_div, integral_pow]
    simp only [Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul,
      zero_pow (Nat.succ_ne_zero (m + 1)), sub_zero]
    rw [div_div]

/-- Explicit closed form of the Picard iterates `z_j^*(s; (t, ξ))` on the model system:
`z_j^*(s; (t, ξ)) = (∑_{k=0}^j s^{k+1} / (k+1)!) e^{-2(s - t)} ξ`. -/
theorem model_zStarIter_eq (n : ℕ) (j : ℕ) (s t : ℝ) (ξ : Vec n) :
    zStarIter (modelPhi n) (modelF n) j s t ξ =
      ((∑ k ∈ Finset.range (j + 1), s ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        Real.exp (-2 * (s - t))) • ξ := by
  induction j generalizing s with
  | zero =>
    rw [zStarIter_zero]
    have hrew : (fun r : ℝ ↦ modelPhi n s r (modelF n r (linearSol (modelPhi n) r t ξ))) =
        fun _ : ℝ ↦ Real.exp (-2 * (s - t)) • ξ := by
      funext r
      simp only [modelPhi_apply, modelF_apply, linearSol_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]
      refine congrArg (· • ξ) ?_
      congr 1
      ring
    rw [hrew, intervalIntegral.integral_const, sub_zero, smul_smul]
    refine congrArg (· • ξ) ?_
    simp
  | succ j ih =>
    rw [zStarIter_succ]
    have hrew : (fun r : ℝ ↦ modelPhi n s r (modelF n r
          (linearSol (modelPhi n) r t ξ + zStarIter (modelPhi n) (modelF n) j r t ξ))) =
        fun r : ℝ ↦
          (1 + ∑ k ∈ Finset.range (j + 1), r ^ (k + 1) / ((k + 1).factorial : ℝ)) •
            (Real.exp (-2 * (s - t)) • ξ) := by
      funext r
      rw [ih r]
      simp only [modelPhi_apply, modelF_apply, linearSol_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      rw [← add_smul, smul_smul, smul_smul]
      refine congrArg (· • ξ) ?_
      have hexp : Real.exp (-2 * (s - r)) * Real.exp (-2 * (r - t)) = Real.exp (-2 * (s - t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-2 * (s - r)) *
            (Real.exp (-2 * (r - t)) +
              (∑ k ∈ Finset.range (j + 1), r ^ (k + 1) / ((k + 1).factorial : ℝ)) *
                Real.exp (-2 * (r - t)))
          = (1 + ∑ k ∈ Finset.range (j + 1), r ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              (Real.exp (-2 * (s - r)) * Real.exp (-2 * (r - t))) := by ring
        _ = (1 + ∑ k ∈ Finset.range (j + 1), r ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              Real.exp (-2 * (s - t)) := by rw [hexp]
    rw [hrew, intervalIntegral.integral_smul_const, smul_smul]
    refine congrArg (· • ξ) ?_
    refine congrArg (· * Real.exp (-2 * (s - t))) ?_
    have hcont_sum : Continuous (fun r : ℝ ↦
        ∑ k ∈ Finset.range (j + 1), r ^ (k + 1) / ((k + 1).factorial : ℝ)) := by fun_prop
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 s)
        (hcont_sum.intervalIntegrable 0 s),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      integral_sum_taylor_tail (j + 1) s,
      Finset.sum_range_succ' (fun k ↦ s ^ (k + 1) / ((k + 1).factorial : ℝ)) (j + 1)]
    have hterm0 : s ^ (0 + 1) / ((0 + 1).factorial : ℝ) = s := by simp
    rw [hterm0, add_comm]

/-- The model system satisfies hypothesis **(N)**. -/
theorem model_satisfiesN (n : ℕ) :
    SatisfiesN (modelPhi n) (modelF n) := by
  rw [satisfiesN_iff]
  intro j s t hs _ R
  refine ⟨R * Real.exp (2 * (s - t)), fun ξ hξ ↦ ?_⟩
  rw [model_zStarIter_eq]
  simp only [linearSol_apply, modelPhi_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.range (j + 1), s ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hcomb : Real.exp (-2 * (s - t)) • ξ +
      ((∑ k ∈ Finset.range (j + 1), s ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        Real.exp (-2 * (s - t))) • ξ =
      ((1 + ∑ k ∈ Finset.range (j + 1), s ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        Real.exp (-2 * (s - t))) • ξ := by
    rw [← add_smul]
    refine congrArg (· • ξ) ?_
    ring
  rw [hcomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hge1 : 1 ≤ 1 + ∑ k ∈ Finset.range (j + 1), s ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    linarith
  have hmul : R ≤ Real.exp (-2 * (s - t)) * ‖ξ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hξ (Real.exp_pos (-2 * (s - t))).le
    have hcancel : Real.exp (-2 * (s - t)) * (R * Real.exp (2 * (s - t))) = R := by
      calc Real.exp (-2 * (s - t)) * (R * Real.exp (2 * (s - t)))
          = R * (Real.exp (-2 * (s - t)) * Real.exp (2 * (s - t))) := by ring
        _ = R * Real.exp (-2 * (s - t) + 2 * (s - t)) := by rw [← Real.exp_add]
        _ = R := by simp
    rwa [hcancel] at h1
  calc R ≤ Real.exp (-2 * (s - t)) * ‖ξ‖ := hmul
    _ = 1 * Real.exp (-2 * (s - t)) * ‖ξ‖ := by ring
    _ ≤ (1 + ∑ k ∈ Finset.range (j + 1), s ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          Real.exp (-2 * (s - t)) * ‖ξ‖ := by gcongr

/-- `modelZStar n` satisfies the Volterra integral equation (3.2) for all `s, t ∈ ℝ` and `ξ`. -/
theorem modelZStar_eq_integral (n : ℕ) (s t : ℝ) (ξ : Vec n) :
    modelZStar n s t ξ =
      ∫ r in (0 : ℝ)..s,
        modelPhi n s r (modelF n r (linearSol (modelPhi n) r t ξ + modelZStar n r t ξ)) := by
  have hrew : (fun r : ℝ ↦
        modelPhi n s r (modelF n r (linearSol (modelPhi n) r t ξ + modelZStar n r t ξ))) =
      fun r : ℝ ↦ Real.exp r • (Real.exp (-2 * (s - t)) • ξ) := by
    funext r
    simp only [modelPhi_apply, modelF_apply, linearSol_apply, modelZStar_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [← add_smul, smul_smul, smul_smul]
    refine congrArg (· • ξ) ?_
    have hexp : Real.exp (-2 * (s - r)) * Real.exp (-2 * (r - t)) = Real.exp (-2 * (s - t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-2 * (s - r)) *
          (Real.exp (-2 * (r - t)) + (Real.exp r - 1) * Real.exp (-2 * (r - t)))
        = Real.exp r * (Real.exp (-2 * (s - r)) * Real.exp (-2 * (r - t))) := by ring
      _ = Real.exp r * Real.exp (-2 * (s - t)) := by rw [hexp]
  rw [hrew, intervalIntegral.integral_smul_const, integral_exp, Real.exp_zero, smul_smul,
    modelZStar_apply]

/-- Initial condition `modelZStar n 0 t ξ = 0` of (3.3). -/
theorem modelZStar_at_zero (n : ℕ) (t : ℝ) (ξ : Vec n) :
    modelZStar n 0 t ξ = 0 := by
  simp [modelZStar_apply]

/-- Differential equation (3.3) for `modelZStar n`. -/
theorem modelZStar_hasDerivAt (n : ℕ) (s t : ℝ) (ξ : Vec n) :
    HasDerivAt (fun u ↦ modelZStar n u t ξ)
      (modelA n s (modelZStar n s t ξ) +
        modelF n s (linearSol (modelPhi n) s t ξ + modelZStar n s t ξ)) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).sub_const 1
  have ha : HasDerivAt (fun u : ℝ ↦ -2 * (u - t)) (-2) s := by
    simpa using ((hasDerivAt_id s).sub_const t).const_mul (-2 : ℝ)
  have hprod := (h1.mul ha.exp).smul_const ξ
  refine hprod.congr_deriv ?_
  simp only [modelA_apply, modelF_apply, linearSol_apply, modelPhi_apply, modelZStar_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  rw [← add_smul, ← add_smul]
  refine congrArg (· • ξ) ?_
  ring

/-- `s ↦ modelZStar n s t ξ` is continuous on `ℝ` and bounded on `ℝ⁺ = [0, +∞)`. -/
theorem modelZStar_continuous_and_bounded (n : ℕ) (t : ℝ) (ξ : Vec n) :
    ContinuousOn (fun s ↦ modelZStar n s t ξ) (Ici (0 : ℝ)) ∧
      ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ‖modelZStar n s t ξ‖ ≤ C := by
  refine ⟨?_, Real.exp (2 * t) * ‖ξ‖, fun s hs ↦ ?_⟩
  · have hc : Continuous (fun s : ℝ ↦ (Real.exp s - 1) * Real.exp (-2 * (s - t))) := by fun_prop
    exact (hc.smul continuous_const).continuousOn
  · rw [modelZStar_apply, norm_smul]
    have hge : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
    rw [Real.norm_of_nonneg (mul_nonneg hge (Real.exp_pos _).le)]
    have hcoeff : (Real.exp s - 1) * Real.exp (-2 * (s - t)) ≤ Real.exp (2 * t) := by
      have hexp1 : Real.exp s * Real.exp (-2 * (s - t)) = Real.exp (-s) * Real.exp (2 * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hle1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc (Real.exp s - 1) * Real.exp (-2 * (s - t))
          ≤ Real.exp s * Real.exp (-2 * (s - t)) := by
            have := Real.exp_pos (-2 * (s - t))
            nlinarith
        _ = Real.exp (-s) * Real.exp (2 * t) := hexp1
        _ ≤ 1 * Real.exp (2 * t) :=
            mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
        _ = Real.exp (2 * t) := one_mul _
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- Uniqueness of continuous solutions of the Volterra equation (3.2) on `ℝ⁺` for the model
system: every continuous solution on `[0, +∞)` agrees with `modelZStar n` on `[0, +∞)`. -/
theorem modelZStar_unique_integral (n : ℕ) (t : ℝ) (ξ : Vec n) {z : ℝ → Vec n}
    (hz_cont : ContinuousOn z (Ici (0 : ℝ)))
    (hz_eq : ∀ s : ℝ, 0 ≤ s →
      z s = ∫ r in (0 : ℝ)..s,
        modelPhi n s r (modelF n r (linearSol (modelPhi n) r t ξ + z r))) :
    ∀ s : ℝ, 0 ≤ s → z s = modelZStar n s t ξ := by
  intro s hs
  set d : ℝ → Vec n := fun r ↦ z r - modelZStar n r t ξ
  have hd_cont : ContinuousOn d (Ici (0 : ℝ)) :=
    hz_cont.sub (modelZStar_continuous_and_bounded n t ξ).1
  have hd_cont_Icc : ContinuousOn (fun r ↦ ‖d r‖) (Icc (0 : ℝ) s) :=
    (hd_cont.mono Icc_subset_Ici_self).norm
  have hne : (Icc (0 : ℝ) s).Nonempty := ⟨0, le_rfl, hs⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hd_cont_Icc
  have hdiff_eq : d u₀ = ∫ r in (0 : ℝ)..u₀, modelPhi n u₀ r (d r) := by
    have hlin : Continuous (fun r : ℝ ↦ linearSol (modelPhi n) r t ξ) := by
      simp only [linearSol_apply, modelPhi_apply, smul_apply, ContinuousLinearMap.id_apply]
      have hc : Continuous (fun r : ℝ ↦ Real.exp (-2 * (r - t))) := by fun_prop
      exact hc.smul continuous_const
    have hcont1 : ContinuousOn (fun r ↦ linearSol (modelPhi n) r t ξ + z r) (Ici (0 : ℝ)) :=
      hlin.continuousOn.add hz_cont
    have hcont2 : ContinuousOn (fun r ↦ linearSol (modelPhi n) r t ξ + modelZStar n r t ξ)
        (Ici (0 : ℝ)) :=
      hlin.continuousOn.add (modelZStar_continuous_and_bounded n t ξ).1
    have hi1 := intervalIntegrable_phi_apply (modelPhi_isTransitionMatrix n) hcont1 le_rfl
      hu₀_mem.1 (t := u₀)
    have hi2 := intervalIntegrable_phi_apply (modelPhi_isTransitionMatrix n) hcont2 le_rfl
      hu₀_mem.1 (t := u₀)
    dsimp only [d]
    rw [hz_eq u₀ hu₀_mem.1, modelZStar_eq_integral n u₀ t ξ]
    simp only [modelF_apply]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← map_sub, add_sub_add_left_eq_sub]
  have hbound : ‖d u₀‖ ≤ 1 * ‖d u₀‖ / 2 :=
    calc ‖d u₀‖ = ‖∫ r in (0 : ℝ)..u₀, modelPhi n u₀ r (d r)‖ := by rw [hdiff_eq]
      _ ≤ 1 * ‖d u₀‖ / 2 :=
        norm_duhamelIntegral_le (modelPhi_satisfiesP1 n) hu₀_mem.1 (norm_nonneg _)
          fun r hr ↦ hu₀_max ⟨hr.1, hr.2.trans hu₀_mem.2⟩
  have hzero_max : ‖d u₀‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  have hs_le : ‖d s‖ ≤ ‖d u₀‖ := hu₀_max ⟨hs, le_rfl⟩
  have hzero_s : ‖d s‖ = 0 := le_antisymm (hs_le.trans hzero_max.le) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero_s)

/-- Explicit closed form of `w^*(s; (t, η))` on the model system:
`w^*(s; (t, η)) = -(e^s - 1) e^{-2s + t} η`. -/
theorem model_wStar_eq (n : ℕ) (s t : ℝ) (η : Vec n) :
    wStar (modelPhi n) (modelF n) (modelY n) s t η =
      (-(Real.exp s - 1) * Real.exp (-2 * s + t)) • η := by
  rw [wStar_apply]
  have hrew : (fun r : ℝ ↦ modelPhi n s r (modelF n r (modelY n r t η))) =
      fun r : ℝ ↦ Real.exp r • (Real.exp (-2 * s + t) • η) := by
    funext r
    simp only [modelPhi_apply, modelF_apply, modelY_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]
    refine congrArg (· • η) ?_
    congr 1
    ring
  rw [hrew, intervalIntegral.integral_smul_const, integral_exp, Real.exp_zero, smul_smul,
    ← neg_smul]
  refine congrArg (· • η) ?_
  ring

/-- Diagonal specialization `w^*(t; (t, η)) = -(1 - e^{-t}) η` on the model system. -/
theorem model_wStar_diag_eq (n : ℕ) (t : ℝ) (η : Vec n) :
    wStar (modelPhi n) (modelF n) (modelY n) t t η =
      (-(1 - Real.exp (-t))) • η := by
  rw [model_wStar_eq]
  refine congrArg (· • η) ?_
  have h1 : Real.exp t * Real.exp (-2 * t + t) = 1 := by
    rw [← Real.exp_add]
    have : t + (-2 * t + t) = 0 := by ring
    rw [this, Real.exp_zero]
  have h2 : Real.exp (-2 * t + t) = Real.exp (-t) := by
    congr 1
    ring
  calc -(Real.exp t - 1) * Real.exp (-2 * t + t)
      = -(Real.exp t * Real.exp (-2 * t + t)) + Real.exp (-2 * t + t) := by ring
    _ = -1 + Real.exp (-t) := by rw [h1, h2]
    _ = -(1 - Real.exp (-t)) := by ring

/-- Explicit closed form `mapG (modelPhi n) (modelF n) (modelY n) t η = modelG n t η`. -/
theorem model_mapG_eq (n : ℕ) (t : ℝ) (η : Vec n) :
    mapG (modelPhi n) (modelF n) (modelY n) t η = modelG n t η := by
  rw [mapG_def, model_wStar_diag_eq, modelG_apply]
  calc η + (-(1 - Real.exp (-t))) • η
      = (1 : ℝ) • η + (-(1 - Real.exp (-t))) • η := by rw [one_smul]
    _ = (1 + -(1 - Real.exp (-t))) • η := (add_smul _ _ _).symm
    _ = Real.exp (-t) • η := by refine congrArg (· • η) ?_; ring

/-- Explicit closed form `ξ + modelZStar n t t ξ = modelH n t ξ`. -/
theorem model_mapH_eq (n : ℕ) (t : ℝ) (ξ : Vec n) :
    ξ + modelZStar n t t ξ = modelH n t ξ := by
  rw [modelZStar_apply, modelH_apply]
  have h0 : Real.exp (-2 * (t - t)) = 1 := by simp
  rw [h0, mul_one]
  calc ξ + (Real.exp t - 1) • ξ
      = (1 : ℝ) • ξ + (Real.exp t - 1) • ξ := by rw [one_smul]
    _ = (1 + (Real.exp t - 1)) • ξ := (add_smul _ _ _).symm
    _ = Real.exp t • ξ := by refine congrArg (· • ξ) ?_; ring

/-! ### 3. Public Joint Non-Vacuity Theorem -/

/-- **Joint non-vacuity of all standing and local hypotheses**: for every dimension `n > 0` and
smoothness order `r ≥ 1`, the diagonal contraction system `(modelA n, modelPhi n, modelF n,
modelY n)` with parameters `(M = 2, K = 1, α = 2, γ = 1, μ = 0)` simultaneously satisfies every
standing and local hypothesis of `arXiv:2310.09936v1`: `(2.3)`, **(P1)** with `K ≥ 1`,
**(P2)--(P5)**, **(N)**, and `K * γ < α`. -/
theorem joint_standing_hypotheses_nonvacuous (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    IsTransitionMatrix (modelA n) (modelPhi n) ∧
    IsUniformlyBoundedMatrix (modelA n) 2 ∧
    IsNonlinearFlow (modelA n) (modelF n) (modelY n) ∧
    SatisfiesP1 (modelPhi n) 1 2 ∧
    (1 : ℝ) ≤ 1 ∧
    SatisfiesP2 (modelF n) 1 ∧
    SatisfiesP3 (modelF n) 0 ∧
    SatisfiesP4 (modelF n) ∧
    SatisfiesP5 (modelF n) r ∧
    SatisfiesN (modelPhi n) (modelF n) ∧
    (1 : ℝ) * 1 < 2 :=
  ⟨modelPhi_isTransitionMatrix n,
   modelA_isUniformlyBounded hn,
   modelY_isNonlinearFlow n,
   modelPhi_satisfiesP1 n,
   le_rfl,
   modelF_satisfiesP2 n,
   modelF_satisfiesP3 n,
   modelF_satisfiesP4 n,
   modelF_satisfiesP5 n r hr,
   model_satisfiesN n,
   by norm_num⟩

/-! ### 4. Section 2 Disproofs -/

/-- **Disproof of the literal upper bound in Proposition 2.4** (`\label{1}`,
`main.tex:201-207`): under all standing hypotheses of Section 2 (and **(N)**), the literal upper
bound `‖y(t, s, η) - y(t, s, η̄)‖ ≤ K ‖η - η̄‖ e^{α(t - s) - K γ_h |t - s|}` fails on the model
system at `t = 0, s = 1`, where it asserts `e^1 ≤ e^{-3}`. -/
theorem disproof_proposition_2_4_upper_literal (n : ℕ) (hn : 0 < n) :
    ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (h : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ_h μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A h y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 h γ_h → SatisfiesP3 h μ →
        SatisfiesP4 h → (∀ r : ℕ, 1 ≤ r → SatisfiesP5 h r) → SatisfiesN Φ h → K * γ_h < α →
        ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ η ηbar : Vec n,
          ‖y t s η - y t s ηbar‖ ≤
            K * ‖η - ηbar‖ * Real.exp (α * (t - s) - K * γ_h * |t - s|) := by
  intro hall
  have hineq := hall (modelA n) (modelPhi n) (modelF n) (modelY n) 2 1 2 1 0
    (modelPhi_isTransitionMatrix n) (modelA_isUniformlyBounded hn) (modelY_isNonlinearFlow n)
    (modelPhi_satisfiesP1 n) le_rfl (modelF_satisfiesP2 n) (modelF_satisfiesP3 n)
    (modelF_satisfiesP4 n) (modelF_satisfiesP5 n) (model_satisfiesN n) (by norm_num)
    0 1 le_rfl (by norm_num) (unitVec hn) 0
  simp only [modelY_apply, smul_zero, sub_zero, norm_smul, norm_unitVec hn, mul_one, one_mul,
    zero_sub, neg_neg, abs_neg, abs_one] at hineq
  rw [Real.norm_of_nonneg (Real.exp_pos 1).le] at hineq
  have hexp : Real.exp 1 ≤ Real.exp (-3) := by
    convert hineq using 2
    norm_num
  have h13 : (1 : ℝ) ≤ -3 := Real.exp_le_exp.mp hexp
  linarith

/-- **Disproof of the literal lower bound in Proposition 2.4** (`\label{1}`,
`main.tex:201-207`): under all standing hypotheses of Section 2, the literal lower bound
`(1 / K) ‖η - η̄‖ e^{-α(t - s) + K γ_h |t - s|} ≤ ‖y(t, s, η) - y(t, s, η̄)‖` fails on the
negative-perturbation model `(modelA n, modelPhi n, modelFNeg n, modelYNeg n)` at `t = 1, s = 0`,
where it asserts `e^{-1} ≤ e^{-3}`. -/
theorem disproof_proposition_2_4_lower_literal (n : ℕ) (hn : 0 < n) :
    ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (h : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ_h μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A h y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 h γ_h → SatisfiesP3 h μ →
        SatisfiesP4 h → (∀ r : ℕ, 1 ≤ r → SatisfiesP5 h r) → K * γ_h < α →
        ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ η ηbar : Vec n,
          (1 / K) * ‖η - ηbar‖ * Real.exp (-α * (t - s) + K * γ_h * |t - s|) ≤
            ‖y t s η - y t s ηbar‖ := by
  intro hall
  have hineq := hall (modelA n) (modelPhi n) (modelFNeg n) (modelYNeg n) 2 1 2 1 0
    (modelPhi_isTransitionMatrix n) (modelA_isUniformlyBounded hn) (modelYNeg_isNonlinearFlow n)
    (modelPhi_satisfiesP1 n) le_rfl (modelFNeg_satisfiesP2 n) (modelFNeg_satisfiesP3 n)
    (modelFNeg_satisfiesP4 n) (modelFNeg_satisfiesP5 n) (by norm_num)
    1 0 (by norm_num) le_rfl (unitVec hn) 0
  simp only [modelYNeg_apply, smul_zero, sub_zero, norm_smul, norm_unitVec hn, mul_one, one_mul,
    div_one, abs_one] at hineq
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hineq
  have h13 : (-2 + 1 : ℝ) ≤ -3 := Real.exp_le_exp.mp hineq
  linarith

/-- **Disproof of uniqueness in Proposition 2.2 without `X(0, η) = 0`** (`\label{10}`,
`main.tex:180-188`): under all hypotheses of Proposition 2.2 (with `B = ℝ`, `γ_g = 1 > 0`,
`K₀ = 0`, `K * γ_g = 1 < 2 = α`), the differential equation (2.4) `x' = A(t) x + g(t, x, η)` admits
multiple distinct bounded solutions on `ℝ⁺` (e.g. `0` and `t ↦ e^{-t} e₀`). -/
theorem disproof_proposition_2_2_uniqueness_without_initial_zero (n : ℕ) (hn : 0 < n) :
    ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (g : ℝ → Vec n → ℝ → Vec n)
        (M K α γ_g K₀ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M →
        SatisfiesP1 Φ K α → 1 ≤ K →
        Continuous (fun p : ℝ × Vec n × ℝ ↦ g p.1 p.2.1 p.2.2) →
        0 < γ_g →
        (∀ t : ℝ, 0 ≤ t → ∀ η : ℝ, ∀ x₁ x₂ : Vec n, ‖g t x₁ η - g t x₂ η‖ ≤ γ_g * ‖x₁ - x₂‖) →
        0 ≤ K₀ → (∀ t : ℝ, 0 ≤ t → ∀ η : ℝ, ‖g t 0 η‖ ≤ K₀) →
        (∀ x : Vec n, ∀ η : ℝ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖g t x η‖ ≤ C) →
        K * γ_g < α →
        ∀ η : ℝ, ∀ X₁ X₂ : ℝ → Vec n,
          (∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖X₁ t‖ ≤ C₁) →
          (∀ t : ℝ, 0 ≤ t → HasDerivAt X₁ (A t (X₁ t) + g t (X₁ t) η) t) →
          (∃ C₂ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖X₂ t‖ ≤ C₂) →
          (∀ t : ℝ, 0 ≤ t → HasDerivAt X₂ (A t (X₂ t) + g t (X₂ t) η) t) →
          ∀ t : ℝ, 0 ≤ t → X₁ t = X₂ t := by
  intro hall
  let g : ℝ → Vec n → ℝ → Vec n := fun _ x _ ↦ x
  have hg_cont : Continuous (fun p : ℝ × Vec n × ℝ ↦ g p.1 p.2.1 p.2.2) :=
    continuous_fst.comp continuous_snd
  let X₁ : ℝ → Vec n := fun _ ↦ 0
  let X₂ : ℝ → Vec n := fun t ↦ Real.exp (-t) • unitVec hn
  have hX₁_bdd : ∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖X₁ t‖ ≤ C₁ :=
    ⟨0, fun _ _ ↦ by simp [X₁]⟩
  have hX₁_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt X₁ (modelA n t (X₁ t) + g t (X₁ t) 0) t := by
    intro t _
    simpa [X₁, g] using hasDerivAt_const t (0 : Vec n)
  have hX₂_bdd : ∃ C₂ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖X₂ t‖ ≤ C₂ := by
    refine ⟨1, fun t ht ↦ ?_⟩
    simp only [X₂, norm_smul, norm_unitVec hn, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hX₂_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt X₂ (modelA n t (X₂ t) + g t (X₂ t) 0) t := by
    intro t ht
    have h1 := (modelY_isNonlinearFlow n).hasDerivAt_y t 0 ht le_rfl (unitVec hn)
    simpa [X₂, g, modelY_apply, modelF_apply] using h1
  have heq := hall (modelA n) (modelPhi n) g 2 1 2 1 0
    (modelPhi_isTransitionMatrix n) (modelA_isUniformlyBounded hn)
    (modelPhi_satisfiesP1 n) le_rfl hg_cont (by norm_num)
    (fun _ _ _ x₁ x₂ ↦ by simp [g]) le_rfl (fun _ _ _ ↦ by simp [g])
    (fun x _ ↦ ⟨‖x‖, fun _ _ ↦ by simp [g]⟩) (by norm_num)
    0 X₁ X₂ hX₁_bdd hX₁_deriv hX₂_bdd hX₂_deriv 0 le_rfl
  have hnorm : ‖X₁ 0‖ = ‖X₂ 0‖ := congrArg norm heq
  simp [X₁, X₂, norm_unitVec hn] at hnorm

/-! ### 5. Section 3--5 Disproofs (Lemma 3.3, Uniform-in-Time Lemma 3.5, and Palmer--Lin Maps) -/

/-- Auxiliary bound: for all `j : ℕ` and `t ≥ 0`,
`∑_{k=0}^j t^{k+1} / (k+1)! ≤ e^t - 1`. -/
private theorem sum_taylor_tail_le_exp_sub_one (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k ∈ Finset.range (j + 1), t ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp t - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg ht (j + 2)
  rw [Finset.sum_range_succ'] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  linarith

/-- Auxiliary lower bound: for all `j : ℕ` and `t ≥ 0`,
`t ≤ ∑_{k=0}^j t^{k+1} / (k+1)!`. -/
private theorem self_le_sum_taylor_tail (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ ∑ k ∈ Finset.range (j + 1), t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hmem : (0 : ℕ) ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
  have hle := Finset.single_le_sum
    (f := fun k : ℕ ↦ t ^ (k + 1) / ((k + 1).factorial : ℝ))
    (fun k _ ↦ by positivity) hmem
  simpa using hle

/-- On the model system, `modelZStar n t t ξ` fails uniform coercivity even over strictly
positive times `t > 0`. -/
private theorem modelZStar_not_pos_time_coercive {n : ℕ} (hn : 0 < n) :
    ¬ ∀ R : ℝ, ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ → ∀ t : ℝ, 0 < t →
        R ≤ ‖modelZStar n t t ξ‖ := by
  intro hcoerc
  obtain ⟨M_R, hM⟩ := hcoerc 1
  set c : ℝ := max M_R 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right M_R 1)
  let ξ : Vec n := c • unitVec hn
  have hnorm_ξ : ‖ξ‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, norm_unitVec hn, mul_one]
  have hξ_ge : M_R ≤ ‖ξ‖ := by
    rw [hnorm_ξ]
    exact le_max_left M_R 1
  let t : ℝ := Real.log (1 + 1 / (2 * c))
  have ht_pos : 0 < t := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have h1 := hM ξ hξ_ge t ht_pos
  have hexp : Real.exp t = 1 + 1 / (2 * c) := Real.exp_log (by positivity)
  have hval : ‖modelZStar n t t ξ‖ = 1 / 2 := by
    rw [modelZStar_apply, sub_self, mul_zero, Real.exp_zero, mul_one, hexp, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (by positivity), hnorm_ξ]
    field_simp [hc_pos.ne']
  linarith

/-- On the model system, every iterate `z_j^*(t; (t, ξ))` fails uniform coercivity even over
strictly positive times `t > 0`. -/
private theorem model_zStarIter_not_pos_time_coercive {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ¬ ∀ R : ℝ, ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ → ∀ t : ℝ, 0 < t →
        R ≤ ‖zStarIter (modelPhi n) (modelF n) j t t ξ‖ := by
  intro hcoerc
  obtain ⟨M_R, hM⟩ := hcoerc 1
  set c : ℝ := max M_R 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right M_R 1)
  let ξ : Vec n := c • unitVec hn
  have hnorm_ξ : ‖ξ‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, norm_unitVec hn, mul_one]
  have hξ_ge : M_R ≤ ‖ξ‖ := by
    rw [hnorm_ξ]
    exact le_max_left M_R 1
  let t : ℝ := Real.log (1 + 1 / (2 * c))
  have ht_pos : 0 < t := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have h1 := hM ξ hξ_ge t ht_pos
  have hexp : Real.exp t = 1 + 1 / (2 * c) := Real.exp_log (by positivity)
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.range (j + 1), t ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hle : ‖zStarIter (modelPhi n) (modelF n) j t t ξ‖ ≤ 1 / 2 := by
    rw [model_zStarIter_eq, sub_self, mul_zero, Real.exp_zero, mul_one, norm_smul,
      Real.norm_of_nonneg hsum_nonneg, hnorm_ξ]
    calc (∑ k ∈ Finset.range (j + 1), t ^ (k + 1) / ((k + 1).factorial : ℝ)) * c
        ≤ (Real.exp t - 1) * c :=
          mul_le_mul_of_nonneg_right (sum_taylor_tail_le_exp_sub_one j ht_pos.le) hc_pos.le
      _ = (1 / (2 * c)) * c := by rw [hexp, add_sub_cancel_left]
      _ = 1 / 2 := by field_simp [hc_pos.ne']
  linarith

/-- On the model system, `w^*(t; (t, η))` fails uniform coercivity even over strictly positive
times `t > 0`. -/
private theorem model_wStar_not_pos_time_coercive {n : ℕ} (hn : 0 < n) :
    ¬ ∀ R : ℝ, ∃ M_R : ℝ, ∀ η : Vec n, M_R ≤ ‖η‖ → ∀ t : ℝ, 0 < t →
        R ≤ ‖wStar (modelPhi n) (modelF n) (modelY n) t t η‖ := by
  intro hcoerc
  obtain ⟨M_R, hM⟩ := hcoerc 1
  set c : ℝ := max M_R 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right M_R 1)
  let η : Vec n := c • unitVec hn
  have hnorm_η : ‖η‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, norm_unitVec hn, mul_one]
  have hη_ge : M_R ≤ ‖η‖ := by
    rw [hnorm_η]
    exact le_max_left M_R 1
  let t : ℝ := 1 / (2 * c)
  have ht_pos : 0 < t := by positivity
  have h1 := hM η hη_ge t ht_pos
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hbound_coeff : 1 - Real.exp (-t) ≤ t := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hle : ‖wStar (modelPhi n) (modelF n) (modelY n) t t η‖ ≤ 1 / 2 := by
    rw [model_wStar_diag_eq, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hexp_le),
      hnorm_η]
    calc (1 - Real.exp (-t)) * c ≤ t * c := mul_le_mul_of_nonneg_right hbound_coeff hc_pos.le
      _ = (1 / (2 * c)) * c := rfl
      _ = 1 / 2 := by field_simp [hc_pos.ne']
  linarith

/-- **Disproof of Lemma 3.3(i) even for strictly positive times `t > 0`**
(`\label{lema infinito}`, `main.tex:359-362`): under all standing and local hypotheses `(2.3)`,
**(P1)--(P5)**, **(N)**, and `K * γ < α`, BOTH `z^*(t; (t, ξ))` and every iterate
`z_j^*(t; (t, ξ))` (`j ∈ ℕ`) fail uniform coercivity even when `t` is restricted to `(0, +∞)`. -/
theorem disproof_lemma_3_3_part_i_pos_time (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    (¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A f y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 f γ → SatisfiesP3 f μ →
        SatisfiesP4 f → SatisfiesP5 f r → SatisfiesN Φ f → K * γ < α →
        ∀ zStar : ℝ → ℝ → Vec n → Vec n,
          (∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n,
            ContinuousOn (fun s ↦ zStar s t ξ) (Ici (0 : ℝ)) ∧
            (∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ‖zStar s t ξ‖ ≤ C) ∧
            ∀ s : ℝ, 0 ≤ s →
              zStar s t ξ = ∫ u in (0 : ℝ)..s,
                Φ s u (f u (linearSol Φ u t ξ + zStar u t ξ))) →
          ∀ R : ℝ, ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ → ∀ t : ℝ, 0 < t →
            R ≤ ‖zStar t t ξ‖) ∧
    (∀ j : ℕ,
      ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A f y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 f γ → SatisfiesP3 f μ →
        SatisfiesP4 f → SatisfiesP5 f r → SatisfiesN Φ f → K * γ < α →
        ∀ R : ℝ, ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ → ∀ t : ℝ, 0 < t →
          R ≤ ‖zStarIter Φ f j t t ξ‖) := by
  obtain ⟨hΦ, hA, hy, hP1, hK, hP2, hP3, hP4, hP5, hN, hsmall⟩ :=
    joint_standing_hypotheses_nonvacuous n r hn hr
  refine ⟨?_, fun j hall ↦ ?_⟩
  · intro hall
    have hcoerc := hall (modelA n) (modelPhi n) (modelF n) (modelY n) 2 1 2 1 0
      hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall (modelZStar n)
      (fun t _ ξ ↦
        ⟨(modelZStar_continuous_and_bounded n t ξ).1,
         (modelZStar_continuous_and_bounded n t ξ).2,
         fun s _ ↦ modelZStar_eq_integral n s t ξ⟩)
    exact modelZStar_not_pos_time_coercive hn hcoerc
  · have hcoerc := hall (modelA n) (modelPhi n) (modelF n) (modelY n) 2 1 2 1 0
      hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall
    exact model_zStarIter_not_pos_time_coercive hn j hcoerc

/-- **Disproof of Lemma 3.3(i)** (`\label{lema infinito}`, `main.tex:359-362`): under all
standing and local hypotheses `(2.3)`, **(P1)--(P5)**, **(N)**, and `K * γ < α`, BOTH
`IsUniformInTimeCoercive (fun t ξ ↦ z^*(t; (t, ξ)))` and
`IsUniformInTimeCoercive (fun t ξ ↦ z_j^*(t; (t, ξ)))` (for every `j : ℕ`) are false. -/
theorem disproof_lemma_3_3_part_i (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    (¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A f y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 f γ → SatisfiesP3 f μ →
        SatisfiesP4 f → SatisfiesP5 f r → SatisfiesN Φ f → K * γ < α →
        ∀ zStar : ℝ → ℝ → Vec n → Vec n,
          (∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n,
            ContinuousOn (fun s ↦ zStar s t ξ) (Ici (0 : ℝ)) ∧
            (∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ‖zStar s t ξ‖ ≤ C) ∧
            ∀ s : ℝ, 0 ≤ s →
              zStar s t ξ = ∫ u in (0 : ℝ)..s,
                Φ s u (f u (linearSol Φ u t ξ + zStar u t ξ))) →
          IsUniformInTimeCoercive (fun t ξ ↦ zStar t t ξ)) ∧
    (∀ j : ℕ,
      ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A f y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 f γ → SatisfiesP3 f μ →
        SatisfiesP4 f → SatisfiesP5 f r → SatisfiesN Φ f → K * γ < α →
        IsUniformInTimeCoercive (fun t ξ ↦ zStarIter Φ f j t t ξ)) := by
  have hpos := disproof_lemma_3_3_part_i_pos_time n r hn hr
  refine ⟨fun hall ↦ hpos.1 fun A Φ f y M K α γ μ hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall
      zStar hz R ↦ ?_,
    fun j hall ↦ hpos.2 j fun A Φ f y M K α γ μ hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall
      R ↦ ?_⟩
  · obtain ⟨M_R, hM⟩ := (isUniformInTimeCoercive_iff _).mp
      (hall A Φ f y M K α γ μ hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall zStar hz) R
    exact ⟨M_R, fun ξ hξ t ht ↦ hM ξ hξ t ht.le⟩
  · obtain ⟨M_R, hM⟩ := (isUniformInTimeCoercive_iff _).mp
      (hall A Φ f y M K α γ μ hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall) R
    exact ⟨M_R, fun ξ hξ t ht ↦ hM ξ hξ t ht.le⟩

/-- **Disproof of Lemma 3.3(ii) even for strictly positive times `t > 0`**
(`\label{lema infinito}`, `main.tex:359-363`): under all standing and local hypotheses `(2.3)`,
**(P1)--(P5)**, **(N)**, and `K * γ < α`, `w^*(t; (t, η))` fails uniform coercivity even over
strictly positive times `t > 0`. -/
theorem disproof_lemma_3_3_part_ii_pos_time (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A f y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 f γ → SatisfiesP3 f μ →
        SatisfiesP4 f → SatisfiesP5 f r → SatisfiesN Φ f → K * γ < α →
        ∀ R : ℝ, ∃ M_R : ℝ, ∀ η : Vec n, M_R ≤ ‖η‖ → ∀ t : ℝ, 0 < t →
          R ≤ ‖wStar Φ f y t t η‖ := by
  intro hall
  obtain ⟨hΦ, hA, hy, hP1, hK, hP2, hP3, hP4, hP5, hN, hsmall⟩ :=
    joint_standing_hypotheses_nonvacuous n r hn hr
  have hcoerc := hall (modelA n) (modelPhi n) (modelF n) (modelY n) 2 1 2 1 0
    hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall
  exact model_wStar_not_pos_time_coercive hn hcoerc

/-- **Disproof of Lemma 3.3(ii)** (`\label{lema infinito}`, `main.tex:359-363`): under all
standing and local hypotheses `(2.3)`, **(P1)--(P5)**, **(N)**, and `K * γ < α`,
`IsUniformInTimeCoercive (fun t η ↦ wStar Φ f y t t η)` is false. -/
theorem disproof_lemma_3_3_part_ii (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A f y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 f γ → SatisfiesP3 f μ →
        SatisfiesP4 f → SatisfiesP5 f r → SatisfiesN Φ f → K * γ < α →
        IsUniformInTimeCoercive (fun t η ↦ wStar Φ f y t t η) := by
  intro hall
  refine disproof_lemma_3_3_part_ii_pos_time n r hn hr
    fun A Φ f y M K α γ μ hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall R ↦ ?_
  obtain ⟨M_R, hM⟩ := (isUniformInTimeCoercive_iff _).mp
    (hall A Φ f y M K α γ μ hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall) R
  exact ⟨M_R, fun η hη t ht ↦ hM η hη t ht.le⟩

/-- **Disproof of the uniform-in-time claim of Lemma 3.5** (`\label{zj uc}`,
`main.tex:553, 598-602`): under all standing and local hypotheses `(2.3)`, **(P1)--(P5)**,
**(N)**, and `K * γ < α`, for EVERY `j : ℕ`, `z_j^*(t; (t, ξ))` fails uniform-in-time continuity
in `ξ` (the inductive claim at `main.tex:553`). -/
theorem disproof_lemma_3_5_uniform_in_time (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    ∀ j : ℕ,
      ¬ ∀ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
        (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
        IsTransitionMatrix A Φ → IsUniformlyBoundedMatrix A M → IsNonlinearFlow A f y →
        SatisfiesP1 Φ K α → 1 ≤ K → SatisfiesP2 f γ → SatisfiesP3 f μ →
        SatisfiesP4 f → SatisfiesP5 f r → SatisfiesN Φ f → K * γ < α →
        IsUniformInTimeContinuous (fun t ξ ↦ zStarIter Φ f j t t ξ) := by
  intro j hall
  obtain ⟨hΦ, hA, hy, hP1, hK, hP2, hP3, hP4, hP5, hN, hsmall⟩ :=
    joint_standing_hypotheses_nonvacuous n r hn hr
  have huc := (isUniformInTimeContinuous_iff _).mp
    (hall (modelA n) (modelPhi n) (modelF n) (modelY n) 2 1 2 1 0
      hΦ hA hy hP1 hK hP2 hP3 hP4 hP5 hN hsmall)
  obtain ⟨δ, hδ, hbound⟩ := huc 0 1 zero_lt_one
  let x : Vec n := (δ / 2) • unitVec hn
  have hx_lt : ‖x - 0‖ < δ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec hn, mul_one]
    linarith
  let t : ℝ := 2 / δ
  have ht_nonneg : 0 ≤ t := by positivity
  have hlt := hbound x hx_lt t ht_nonneg
  have hzero : zStarIter (modelPhi n) (modelF n) j t t 0 = 0 := by
    rw [model_zStarIter_eq, smul_zero]
  rw [hzero, sub_zero, model_zStarIter_eq, sub_self, mul_zero, Real.exp_zero, mul_one,
    norm_smul] at hlt
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.range (j + 1), t ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  rw [Real.norm_of_nonneg hsum_nonneg] at hlt
  have hnorm_x : ‖x‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec hn, mul_one]
  rw [hnorm_x] at hlt
  have hge1 : 1 ≤ (∑ k ∈ Finset.range (j + 1), t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (δ / 2) :=
    calc (1 : ℝ) = t * (δ / 2) := by
            dsimp only [t]
            field_simp [hδ.ne']
      _ ≤ (∑ k ∈ Finset.range (j + 1), t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (δ / 2) :=
            mul_le_mul_of_nonneg_right (self_le_sum_taylor_tail j ht_nonneg) (by positivity)
  linarith

/-- On the model system, `modelH n t ξ = e^t ξ` fails uniform-in-time continuity (Definition 3.1
(ii)). -/
private theorem modelH_not_uniformInTimeContinuous {n : ℕ} (hn : 0 < n) :
    ¬ IsUniformInTimeContinuous (modelH n) := by
  rw [isUniformInTimeContinuous_iff]
  intro huc
  obtain ⟨δ, hδ, hbound⟩ := huc 0 1 zero_lt_one
  let x : Vec n := (δ / 2) • unitVec hn
  have hx_lt : ‖x - 0‖ < δ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec hn, mul_one]
    linarith
  let t : ℝ := 2 / δ
  have ht_nonneg : 0 ≤ t := by positivity
  have hlt := hbound x hx_lt t ht_nonneg
  simp only [modelH_apply, smul_zero, sub_zero, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hlt
  have hnorm_x : ‖x‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec hn, mul_one]
  rw [hnorm_x] at hlt
  have ht_le_exp : t ≤ Real.exp t := by
    have := Real.add_one_le_exp t
    linarith
  have hge1 : 1 ≤ Real.exp t * (δ / 2) := by
    calc (1 : ℝ) = t * (δ / 2) := by
          dsimp only [t]
          field_simp [hδ.ne']
      _ ≤ Real.exp t * (δ / 2) := mul_le_mul_of_nonneg_right ht_le_exp (by positivity)
  linarith

/-- On the model system, `modelG n t η = e^{-t} η` fails uniform-in-time coercivity
(Definition 3.1 (iii)). -/
private theorem modelG_not_uniformInTimeCoercive {n : ℕ} (hn : 0 < n) :
    ¬ IsUniformInTimeCoercive (modelG n) := by
  rw [isUniformInTimeCoercive_iff]
  intro hcoerc
  obtain ⟨M_R, hM⟩ := hcoerc 1
  set c : ℝ := max M_R 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right M_R 1)
  let η : Vec n := c • unitVec hn
  have hnorm_η : ‖η‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, norm_unitVec hn, mul_one]
  have hη_ge : M_R ≤ ‖η‖ := by
    rw [hnorm_η]
    exact le_max_left M_R 1
  let t : ℝ := 2 * c
  have ht_nonneg : 0 ≤ t := by positivity
  have h1 := hM η hη_ge t ht_nonneg
  rw [modelG_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_η] at h1
  have hexp_ge : 2 * c ≤ Real.exp t := by
    have := Real.add_one_le_exp t
    dsimp only [t] at this ⊢
    linarith
  have hlt1 : Real.exp (-t) * c < 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_lt_one (Real.exp_pos t)]
    linarith
  linarith

/-- **Disproof of the Palmer--Lin construction for Definitions 3.1, 4.1, and 5.1**
(`main.tex:247-340, 611-628, 774-776, 886-887`): for every dimension `n > 0` and smoothness order
`r ≥ 1`, there exists a system satisfying ALL standing and local hypotheses `(2.3)`,
**(P1)--(P5)**, **(N)**, and `K * γ < α`, for which the Volterra equation (3.2) has a bounded
continuous solution `z^*` on `ℝ⁺`, and for EVERY bounded continuous solution `z^*` of (3.2), the
Palmer--Lin maps `H(t, ξ) = ξ + z^*(t; (t, ξ))` and `G(t, η) = mapG Φ f y t η` FAIL:
* `IsUniformInTimeContinuous H` (Definition 3.1 (ii)),
* `IsUniformInTimeCoercive G` (Definition 3.1 (iii)),
* `IsRPlusTopologicallyEquivalent A f H G` (Definition 3.1),
* `IsRPlusContinuouslyTopologicallyEquivalent A f H G` (Definition 4.1), and
* `IsCrContinuouslyTopologicallyEquivalent A f H G r` (Definition 5.1). -/
theorem disproof_palmer_lin_maps_top_equiv (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    ∃ (A : ℝ → LinOp n) (Φ : ℝ → ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
      (y : ℝ → ℝ → Vec n → Vec n) (M K α γ μ : ℝ),
      IsTransitionMatrix A Φ ∧ IsUniformlyBoundedMatrix A M ∧ IsNonlinearFlow A f y ∧
      SatisfiesP1 Φ K α ∧ 1 ≤ K ∧ SatisfiesP2 f γ ∧ SatisfiesP3 f μ ∧
      SatisfiesP4 f ∧ SatisfiesP5 f r ∧ SatisfiesN Φ f ∧ K * γ < α ∧
      (∃ zStar : ℝ → ℝ → Vec n → Vec n,
        ∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n,
          ContinuousOn (fun s ↦ zStar s t ξ) (Ici (0 : ℝ)) ∧
          (∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ‖zStar s t ξ‖ ≤ C) ∧
          ∀ s : ℝ, 0 ≤ s →
            zStar s t ξ = ∫ u in (0 : ℝ)..s,
              Φ s u (f u (linearSol Φ u t ξ + zStar u t ξ))) ∧
      ∀ zStar : ℝ → ℝ → Vec n → Vec n,
        (∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n,
          ContinuousOn (fun s ↦ zStar s t ξ) (Ici (0 : ℝ)) ∧
          (∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ‖zStar s t ξ‖ ≤ C) ∧
          ∀ s : ℝ, 0 ≤ s →
            zStar s t ξ = ∫ u in (0 : ℝ)..s,
              Φ s u (f u (linearSol Φ u t ξ + zStar u t ξ))) →
        let H : ℝ → Vec n → Vec n := fun t ξ ↦ ξ + zStar t t ξ
        let G : ℝ → Vec n → Vec n := mapG Φ f y
        ¬ IsUniformInTimeContinuous H ∧
        ¬ IsUniformInTimeCoercive G ∧
        ¬ IsRPlusTopologicallyEquivalent A f H G ∧
        ¬ IsRPlusContinuouslyTopologicallyEquivalent A f H G ∧
        ¬ IsCrContinuouslyTopologicallyEquivalent A f H G r := by
  obtain ⟨hΦ, hA, hy, hP1, hK, hP2, hP3, hP4, hP5, hN, hsmall⟩ :=
    joint_standing_hypotheses_nonvacuous n r hn hr
  refine ⟨modelA n, modelPhi n, modelF n, modelY n, 2, 1, 2, 1, 0,
    hΦ, hA, hy, hP1, hK, hP2, hP3, hP4, hP5, hN, hsmall, ?_, ?_⟩
  · exact ⟨modelZStar n, fun t _ ξ ↦
      ⟨(modelZStar_continuous_and_bounded n t ξ).1,
       (modelZStar_continuous_and_bounded n t ξ).2,
       fun s _ ↦ modelZStar_eq_integral n s t ξ⟩⟩
  · intro zStar hzStar
    have hH_eq : ∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n, ξ + zStar t t ξ = modelH n t ξ := by
      intro t ht ξ
      obtain ⟨hcont, _, heq⟩ := hzStar t ht ξ
      rw [modelZStar_unique_integral n t ξ hcont heq t ht, model_mapH_eq]
    have hnot_H : ¬ IsUniformInTimeContinuous (fun t ξ ↦ ξ + zStar t t ξ) := by
      intro huc
      refine modelH_not_uniformInTimeContinuous hn ?_
      rw [isUniformInTimeContinuous_iff] at huc ⊢
      intro x₀ ε hε
      obtain ⟨δ, hδ, hbound⟩ := huc x₀ ε hε
      refine ⟨δ, hδ, fun x hx t ht ↦ ?_⟩
      simpa [hH_eq t ht x, hH_eq t ht x₀] using hbound x hx t ht
    have hnot_G : ¬ IsUniformInTimeCoercive (mapG (modelPhi n) (modelF n) (modelY n)) := by
      intro hcoerc
      refine modelG_not_uniformInTimeCoercive hn ?_
      rw [isUniformInTimeCoercive_iff] at hcoerc ⊢
      intro R
      obtain ⟨M_R, hM⟩ := hcoerc R
      refine ⟨M_R, fun η hη t ht ↦ ?_⟩
      have h := hM η hη t ht
      rwa [model_mapG_eq] at h
    have hnot_top : ¬ IsRPlusTopologicallyEquivalent (modelA n) (modelF n)
        (fun t ξ ↦ ξ + zStar t t ξ) (mapG (modelPhi n) (modelF n) (modelY n)) :=
      fun h ↦ hnot_H h.uniform_cont_H
    have hnot_cont : ¬ IsRPlusContinuouslyTopologicallyEquivalent (modelA n) (modelF n)
        (fun t ξ ↦ ξ + zStar t t ξ) (mapG (modelPhi n) (modelF n) (modelY n)) :=
      fun h ↦ hnot_top h.toTopEq
    have hnot_cr : ¬ IsCrContinuouslyTopologicallyEquivalent (modelA n) (modelF n)
        (fun t ξ ↦ ξ + zStar t t ξ) (mapG (modelPhi n) (modelF n) (modelY n)) r :=
      fun h ↦ hnot_cont h.toContTopEq
    exact ⟨hnot_H, hnot_G, hnot_top, hnot_cont, hnot_cr⟩

end Papers.arxiv_2310_09936

end
