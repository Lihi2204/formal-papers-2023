module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v3), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Papers.arxiv_2310_05013.QuantumGates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Equation Systems and Grover's Algorithm Framework

Formalization of multilinear Boolean equation systems (Section 1, Eq. (1)) and the Grover
search framework (Section 2.2, Eqs. (2)–(7)) from `arXiv:2310.05013v3`, built on canonical
`MvPolynomial (Fin n) (ZMod 2)` (`BooleanFunction.IsMultilinearPoly`, `BooleanFunction.anfPoly`),
`QuantumInformation.QubitSpace`, `QuantumInformation.bornProb`, and `QuantumQuery` primitives
(`QuantumQuery.phaseFlip`, `QuantumQuery.reflectUnitVec`, `QuantumQuery.grover_iterate_pow`).

## Main declarations

- **Boolean equation systems**: `evalBoolPoly`, `isMultilinearPoly_eval_eq_sum_subsets`,
  `existsUnique_isMultilinearPoly_eval_eq`, `isSystemSolution`, `solutionSet`, `solutionCount`.
- **Uniform state, oracle, diffusion, and ancilla invariance**: `uniformState`,
  `uniformState_eq`, `uniformState_apply`, `norm_uniformState`, `oraclePhaseFlip`,
  `zeroPhaseReflection`, `diffusionOp`, `diffusionOp_apply`,
  `diffusionOp_eq_hadamard_conj_zeroPhaseReflection`, `ancillaZeroEmbed`, `liftVariableUnitary`,
  `grover_joint_iteration_ancilla_invariant`.
- **Grover amplitude amplification and optimal iteration count**: `nonSolutionState`,
  `solutionState`, `groverAngle`, `groverOperator`, `uniformState_eq_rotation`,
  `groverOperator_one_uniformState`, `groverOperator_pow_uniformState`, `grover_solution_prob`,
  `groverOptimalIters`, `groverOptimalIters_prob_ge`.

## Source correspondence

From `main.tex` (`arXiv:2310.05013v3`):
- Section 1 (`\label{eq:original-problem}`): `evalBoolPoly`,
  `isMultilinearPoly_eval_eq_sum_subsets`, `existsUnique_isMultilinearPoly_eval_eq`,
  `isSystemSolution`, `solutionSet`, `solutionCount`.
- Section 2.2 (`\label{sec:Grover}`):
  - `\label{eq:psi}`: `uniformState`, `uniformState_eq`, `uniformState_apply`, `norm_uniformState`.
  - `\label{eq:oracle-action}`: `oraclePhaseFlip`, `ancillaZeroEmbed`, `liftVariableUnitary`,
    `grover_joint_iteration_ancilla_invariant`.
  - `\label{eq:householder-action}`: `zeroPhaseReflection`, `diffusionOp`, `diffusionOp_apply`,
    `diffusionOp_eq_hadamard_conj_zeroPhaseReflection`.
  - `\label{eq:apply-first-G}`, `\label{eq:apply-k-times-of-G}`, `\label{fig:Grover-Rotation}`:
    `nonSolutionState`, `solutionState`, `groverAngle`, `groverOperator`,
    `uniformState_eq_rotation`, `groverOperator_one_uniformState`,
    `groverOperator_pow_uniformState`, `grover_solution_prob`.
  - `\label{eq:GroverIterNum}`: `groverOptimalIters`, `groverOptimalIters_prob_ge`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation
open scoped InnerProductSpace

/-! ### Multilinear Boolean Equation Systems -/

/-- Evaluation of a polynomial `f : MvPolynomial (Fin n) (ZMod 2)` at a Boolean assignment
`x : Fin n → Bool` via `BooleanFunction.boolFunEquivZMod2`. -/
noncomputable def evalBoolPoly {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → Bool) : ZMod 2 :=
  MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2 (Fin n) x) f

/-- Definitional expansion of `evalBoolPoly`. -/
theorem evalBoolPoly_def {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalBoolPoly f x = MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2 (Fin n) x) f := by
  rfl

@[grind =]
theorem evalBoolPoly_apply {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalBoolPoly f x = MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2 (Fin n) x) f := by
  rfl

@[simp]
theorem evalBoolPoly_zero {n : ℕ} (x : Fin n → Bool) :
    evalBoolPoly (0 : MvPolynomial (Fin n) (ZMod 2)) x = 0 := by
  simp [evalBoolPoly_def]

@[simp]
theorem evalBoolPoly_one {n : ℕ} (x : Fin n → Bool) :
    evalBoolPoly (1 : MvPolynomial (Fin n) (ZMod 2)) x = 1 := by
  simp [evalBoolPoly_def]

@[simp]
theorem evalBoolPoly_C {n : ℕ} (c : ZMod 2) (x : Fin n → Bool) :
    evalBoolPoly (MvPolynomial.C c : MvPolynomial (Fin n) (ZMod 2)) x = c := by
  simp [evalBoolPoly_def]

@[simp]
theorem evalBoolPoly_X {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    evalBoolPoly (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) x =
      BooleanFunction.boolEquivZMod2 (x i) := by
  simp [evalBoolPoly_def]

@[simp]
theorem evalBoolPoly_add {n : ℕ} (f g : MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalBoolPoly (f + g) x = evalBoolPoly f x + evalBoolPoly g x := by
  simp [evalBoolPoly_def]

@[simp]
theorem evalBoolPoly_mul {n : ℕ} (f g : MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalBoolPoly (f * g) x = evalBoolPoly f x * evalBoolPoly g x := by
  simp [evalBoolPoly_def]

/-- Sum-of-products expansion of a multilinear Boolean polynomial over variable subsets
`m.support`. -/
theorem isMultilinearPoly_eval_eq_sum_subsets {n : ℕ}
    {f : MvPolynomial (Fin n) (ZMod 2)} (hf : BooleanFunction.IsMultilinearPoly f)
    (x : Fin n → Bool) :
    evalBoolPoly f x =
      ∑ m ∈ f.support, f.coeff m * ∏ i ∈ m.support, BooleanFunction.boolEquivZMod2 (x i) := by
  rw [evalBoolPoly_def, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hle : m i ≤ 1 := hf m hm i
  have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hm1 : m i = 1 := by omega
  simp [hm1]

/-- Every Boolean function `(Fin n → Bool) → ZMod 2` is uniquely represented by a multilinear
polynomial in `MvPolynomial (Fin n) (ZMod 2)`. -/
theorem existsUnique_isMultilinearPoly_eval_eq {n : ℕ} (g : (Fin n → Bool) → ZMod 2) :
    ∃! p : MvPolynomial (Fin n) (ZMod 2),
      BooleanFunction.IsMultilinearPoly p ∧ ∀ x : Fin n → Bool, evalBoolPoly p x = g x := by
  refine ⟨BooleanFunction.anfPoly (g ∘ (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm),
    ⟨BooleanFunction.isMultilinearPoly_anfPoly _, fun x ↦ ?_⟩, ?_⟩
  · simp [evalBoolPoly_def]
  · intro q ⟨hq, hq_eval⟩
    refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq hq
      (BooleanFunction.isMultilinearPoly_anfPoly _) fun u ↦ ?_
    have hq_u : MvPolynomial.eval u q = g ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u) := by
      have hx := hq_eval ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u)
      simpa [evalBoolPoly_def] using hx
    rw [hq_u, BooleanFunction.eval_anfPoly]; rfl

/-- Predicate stating that `x : Fin n → Bool` solves all `R` equations `fs j = 0`. -/
def isSystemSolution {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → Bool) : Prop :=
  ∀ j : Fin R, evalBoolPoly (fs j) x = 0

/-- Definitional expansion of `isSystemSolution`. -/
theorem isSystemSolution_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → Bool) :
    isSystemSolution fs x = ∀ j : Fin R, evalBoolPoly (fs j) x = 0 := by
  rfl

@[simp, grind =]
theorem isSystemSolution_iff {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → Bool) :
    isSystemSolution fs x ↔ ∀ j : Fin R, evalBoolPoly (fs j) x = 0 := by
  rfl

/-- Finite solution set `𝒮` of an `R`-equation Boolean system on `n` variables. -/
noncomputable def solutionSet {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun x ↦ isSystemSolution fs x

/-- Definitional expansion of `solutionSet`. -/
theorem solutionSet_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    solutionSet fs = @Finset.filter (Fin n → Bool) (isSystemSolution fs)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_solutionSet_iff {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → Bool) :
    x ∈ solutionSet fs ↔ isSystemSolution fs x := by
  classical
  simp [solutionSet]

/-- Number of solutions `M = |𝒮|` of a Boolean equation system. -/
noncomputable def solutionCount {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) : ℕ :=
  (solutionSet fs).card

/-- Definitional expansion of `solutionCount`. -/
theorem solutionCount_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    solutionCount fs = (solutionSet fs).card := by
  rfl

/-- Upper bound `M ≤ 2 ^ n` on the solution count of an `n`-variable Boolean system. -/
theorem solutionCount_le {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    solutionCount fs ≤ 2 ^ n := by
  have h := Finset.card_le_univ (solutionSet fs)
  simpa [solutionCount_def, Fintype.card_fun, Fintype.card_bool] using h

/-! ### Uniform Superposition, Oracle, Diffusion, and Ancilla Invariance -/

/-- Uniform superposition initial state `|ψ⟩ = H^{⊗ n} |0⋯0⟩`. -/
noncomputable def uniformState (n : ℕ) : QubitSpace n :=
  hadamardTensor n (ket (fun _ ↦ false))

/-- Definitional expansion of `uniformState`. -/
theorem uniformState_def (n : ℕ) :
    uniformState n = hadamardTensor n (ket (fun _ ↦ false)) := by
  rfl

/-- Expansion of `uniformState` as the equal-amplitude sum `N^{-1/2} ∑_x |x⟩`. -/
theorem uniformState_eq (n : ℕ) :
    uniformState n = ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) • ∑ x : Fin n → Bool, ket x := by
  rw [uniformState_def, hadamardTensor_zero]

@[simp]
theorem uniformState_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformState n).ofLp x = ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) := by
  rw [uniformState_def, hadamardTensor_apply]
  simp [ket_apply]

/-- Normalization `‖|ψ⟩‖ = 1` of the uniform superposition state. -/
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  rw [uniformState_def, LinearIsometryEquiv.norm_map, norm_ket]

/-- The uniform superposition state satisfies `IsNormalizedState`. -/
theorem isNormalizedState_uniformState (n : ℕ) : IsNormalizedState (uniformState n) :=
  (isNormalizedState_iff _).mpr (norm_uniformState n)

/-- Born measurement probability of every basis state in `|ψ⟩` is `1 / 2 ^ n`. -/
theorem bornProb_uniformState (n : ℕ) (x : Fin n → Bool) :
    bornProb (uniformState n) x = 1 / (2 ^ n : ℝ) := by
  rw [bornProb_apply, uniformState_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    one_div_pow, Real.sq_sqrt (by positivity)]

/-- Phase-flip Grover oracle `O_S` negating basis states in `S : Finset (Fin n → Bool)`. -/
noncomputable def oraclePhaseFlip {n : ℕ} (S : Finset (Fin n → Bool)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  QuantumQuery.phaseFlip (fun x ↦ x ∈ S)

/-- Definitional expansion of `oraclePhaseFlip`. -/
theorem oraclePhaseFlip_def {n : ℕ} (S : Finset (Fin n → Bool)) :
    oraclePhaseFlip S = QuantumQuery.phaseFlip (fun x ↦ x ∈ S) := by
  rfl

@[simp]
theorem oraclePhaseFlip_apply {n : ℕ} (S : Finset (Fin n → Bool)) (v : QubitSpace n)
    (x : Fin n → Bool) :
    (oraclePhaseFlip S v).ofLp x = if x ∈ S then -v.ofLp x else v.ofLp x := by
  rw [oraclePhaseFlip_def, QuantumQuery.phaseFlip_apply]

@[simp, grind =]
theorem oraclePhaseFlip_ket {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    oraclePhaseFlip S (ket x) = if x ∈ S then -ket x else ket x := by
  ext y
  rw [oraclePhaseFlip_apply]
  by_cases hy : y = x
  · subst hy; split_ifs <;> simp
  · split_ifs <;> simp [ket_apply, hy]

/-- Conditional phase flip sending `|0⋯0⟩ ↦ |0⋯0⟩` and `|x⟩ ↦ -|x⟩` for `x ≠ 0⋯0`. -/
noncomputable def zeroPhaseReflection (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  QuantumQuery.phaseFlip (fun x : Fin n → Bool ↦ x ≠ fun _ ↦ false)

/-- Definitional expansion of `zeroPhaseReflection`. -/
theorem zeroPhaseReflection_def (n : ℕ) :
    zeroPhaseReflection n =
      QuantumQuery.phaseFlip (fun x : Fin n → Bool ↦ x ≠ fun _ ↦ false) := by
  rfl

@[simp]
theorem zeroPhaseReflection_apply (n : ℕ) (v : QubitSpace n) (x : Fin n → Bool) :
    (zeroPhaseReflection n v).ofLp x =
      if x = (fun _ ↦ false) then v.ofLp x else -v.ofLp x := by
  rw [zeroPhaseReflection_def, QuantumQuery.phaseFlip_apply]
  split_ifs with h1 h2 <;> simp_all

/-- Grover Householder diffusion operator `W = 2|ψ⟩⟨ψ| - I`. -/
noncomputable def diffusionOp (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  QuantumQuery.reflectUnitVec (uniformState n) (norm_uniformState n)

/-- Definitional expansion of `diffusionOp`. -/
theorem diffusionOp_def (n : ℕ) :
    diffusionOp n = QuantumQuery.reflectUnitVec (uniformState n) (norm_uniformState n) := by
  rfl

/-- Inversion-about-the-mean coordinate formula for the diffusion operator `W`. -/
theorem diffusionOp_apply (n : ℕ) (v : QubitSpace n) (x : Fin n → Bool) :
    (diffusionOp n v).ofLp x =
      -v.ofLp x + 2 * ((∑ y : Fin n → Bool, v.ofLp y) / (2 ^ n : ℂ)) := by
  rw [diffusionOp_def, QuantumQuery.reflectUnitVec_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, uniformState_apply]
  have hinner : inner ℂ (uniformState n) v =
      ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ∑ y : Fin n → Bool, v.ofLp y := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, uniformState_apply, Complex.conj_ofReal]
    rw [← Finset.sum_mul, mul_comm]
  have hsq : ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) =
      (1 / (2 ^ n : ℂ)) := by
    have hnn : (0 : ℝ) ≤ (2 ^ n : ℕ) := Nat.cast_nonneg _
    have hpow : ((2 ^ n : ℕ) : ℝ) = (2 ^ n : ℝ) := by push_cast; rfl
    rw [← Complex.ofReal_mul, one_div_mul_one_div, ← hpow, Real.mul_self_sqrt hnn, hpow]
    push_cast; rfl
  rw [hinner]
  calc 2 * (((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ∑ y : Fin n → Bool, v.ofLp y) *
        ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) - v.ofLp x
    _ = -v.ofLp x + 2 * ((((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) *
          ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ)) * ∑ y : Fin n → Bool, v.ofLp y) := by ring
    _ = -v.ofLp x + 2 * ((1 / (2 ^ n : ℂ)) * ∑ y : Fin n → Bool, v.ofLp y) := by rw [hsq]
    _ = -v.ofLp x + 2 * ((∑ y : Fin n → Bool, v.ofLp y) / (2 ^ n : ℂ)) := by ring

/-- Circuit decomposition `W = H^{⊗ n} P H^{⊗ n}` of the Grover diffusion operator. -/
theorem diffusionOp_eq_hadamard_conj_zeroPhaseReflection (n : ℕ) :
    diffusionOp n =
      ((hadamardTensor n).trans (zeroPhaseReflection n)).trans (hadamardTensor n) := by
  have href : QuantumQuery.reflectUnitVec (ket (fun _ : Fin n ↦ false)) (norm_ket _) =
      zeroPhaseReflection n := by
    ext v x
    rw [QuantumQuery.reflectUnitVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      zeroPhaseReflection_apply, inner_ket_left, ket_apply]
    split_ifs with h
    · rw [h]; ring
    · simp
  have hconj := QuantumQuery.reflectUnitVec_conj (hadamardTensor n)
    (ket (fun _ : Fin n ↦ false)) (norm_ket _)
  have hsymm : (hadamardTensor n).symm = hadamardTensor n := by
    apply LinearIsometryEquiv.ext
    intro v
    exact (hadamardTensor n).symm_apply_eq.mpr (hadamardTensor_self n v).symm
  rw [hsymm, href] at hconj
  exact hconj.symm

private noncomputable def ancillaZeroEmbedRaw (n m : ℕ) (v : QubitSpace n) :
    QubitSpace (n + m) :=
  WithLp.toLp 2 fun z ↦
    if (splitBitsEquiv n m z).2 = (fun _ : Fin m ↦ false) then
      v.ofLp (splitBitsEquiv n m z).1
    else 0

/-- Isometric embedding `|v⟩ ↦ |v⟩|0^{⊗ m}⟩` of `n` variable qubits into `(n + m)` qubits. -/
noncomputable def ancillaZeroEmbed (n m : ℕ) : QubitSpace n →ₗᵢ[ℂ] QubitSpace (n + m) where
  toLinearMap :=
    { toFun := ancillaZeroEmbedRaw n m
      map_add' := fun u v ↦ by
        ext z
        simp only [ancillaZeroEmbedRaw, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext z
        simp only [ancillaZeroEmbedRaw, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  norm_map' := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (splitBitsEquiv n m).symm,
      Fintype.sum_prod_type]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hterm : ∀ a : Fin m → Bool,
        ‖(ancillaZeroEmbedRaw n m v).ofLp ((splitBitsEquiv n m).symm (x, a))‖ ^ 2 =
          if a = (fun _ : Fin m ↦ false) then ‖v.ofLp x‖ ^ 2 else 0 := fun a ↦ by
      simp only [ancillaZeroEmbedRaw, WithLp.ofLp_toLp, Equiv.apply_symm_apply]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp

/-- Definitional coordinate expansion of `ancillaZeroEmbed`. -/
theorem ancillaZeroEmbed_def (n m : ℕ) (v : QubitSpace n) (z : Fin (n + m) → Bool) :
    (ancillaZeroEmbed n m v).ofLp z =
      if (splitBitsEquiv n m z).2 = (fun _ : Fin m ↦ false) then
        v.ofLp (splitBitsEquiv n m z).1
      else 0 := by
  rfl

@[simp]
theorem ancillaZeroEmbed_apply (n m : ℕ) (v : QubitSpace n) (z : Fin (n + m) → Bool) :
    (ancillaZeroEmbed n m v).ofLp z =
      if (splitBitsEquiv n m z).2 = (fun _ : Fin m ↦ false) then
        v.ofLp (splitBitsEquiv n m z).1
      else 0 := by
  rfl

@[simp]
theorem ancillaZeroEmbed_ket (n m : ℕ) (x : Fin n → Bool) :
    ancillaZeroEmbed n m (ket x) = jointKet x (fun _ ↦ false) := by
  ext z
  rw [ancillaZeroEmbed_apply, jointKet_apply, ket_apply]
  have heq : z = Fin.append x (fun _ ↦ false) ↔
      (splitBitsEquiv n m z).2 = (fun _ : Fin m ↦ false) ∧
      (splitBitsEquiv n m z).1 = x := by
    rw [← splitBitsEquiv_symm_apply, Equiv.eq_symm_apply]
    constructor
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩; exact Prod.ext h1 h2
  by_cases ha : (splitBitsEquiv n m z).2 = (fun _ : Fin m ↦ false)
  · by_cases hx : (splitBitsEquiv n m z).1 = x
    · have hz : z = Fin.append x (fun _ ↦ false) := heq.mpr ⟨ha, hx⟩
      simp only [ha, hx, ite_true]
      simp only [hz, ite_true]
    · have hz : z ≠ Fin.append x (fun _ ↦ false) := fun h ↦ hx (heq.mp h).2
      simp only [ha, hx, hz, ite_true, ite_false]
  · have hz : z ≠ Fin.append x (fun _ ↦ false) := fun h ↦ ha (heq.mp h).1
    simp only [ha, hz, ite_false]

private noncomputable def liftVariableSlice {n m : ℕ} (w : QubitSpace (n + m))
    (a : Fin m → Bool) : QubitSpace n :=
  WithLp.toLp 2 fun x' ↦ w.ofLp (Fin.append x' a)

private noncomputable def liftVariableRaw (n m : ℕ)
    (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (w : QubitSpace (n + m)) :
    QubitSpace (n + m) :=
  WithLp.toLp 2 fun z ↦
    (U (liftVariableSlice w (splitBitsEquiv n m z).2)).ofLp (splitBitsEquiv n m z).1

private lemma liftVariableSlice_add {n m : ℕ} (u v : QubitSpace (n + m)) (a : Fin m → Bool) :
    liftVariableSlice (u + v) a = liftVariableSlice u a + liftVariableSlice v a := by
  ext x'; simp [liftVariableSlice]

private lemma liftVariableSlice_smul {n m : ℕ} (c : ℂ) (w : QubitSpace (n + m))
    (a : Fin m → Bool) :
    liftVariableSlice (c • w) a = c • liftVariableSlice w a := by
  ext x'; simp [liftVariableSlice]

private lemma liftVariableSlice_liftVariableRaw {n m : ℕ}
    (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (w : QubitSpace (n + m)) (a : Fin m → Bool) :
    liftVariableSlice (liftVariableRaw n m U w) a = U (liftVariableSlice w a) := by
  ext x'
  simp [liftVariableSlice, liftVariableRaw]

private lemma liftVariableRaw_inv {n m : ℕ}
    (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (w : QubitSpace (n + m)) :
    liftVariableRaw n m U.symm (liftVariableRaw n m U w) = w := by
  ext z
  rw [liftVariableRaw, WithLp.ofLp_toLp, liftVariableSlice_liftVariableRaw,
    LinearIsometryEquiv.symm_apply_apply]
  change w.ofLp (Fin.append (splitBitsEquiv n m z).1 (splitBitsEquiv n m z).2) = w.ofLp z
  rw [← splitBitsEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Lifting an `n`-qubit variable-register unitary to `QubitSpace (n + m)` as `U ⊗ I_m`. -/
noncomputable def liftVariableUnitary (n m : ℕ) (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (n + m) ≃ₗᵢ[ℂ] QubitSpace (n + m) where
  toLinearEquiv :=
    { toFun := liftVariableRaw n m U
      map_add' := fun u v ↦ by
        ext z
        simp only [liftVariableRaw, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply,
          liftVariableSlice_add, map_add]
      map_smul' := fun c w ↦ by
        ext z
        simp only [liftVariableRaw, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, liftVariableSlice_smul, map_smul]
      invFun := liftVariableRaw n m U.symm
      left_inv := liftVariableRaw_inv U
      right_inv := fun w ↦ by
        simpa using liftVariableRaw_inv U.symm w }
  norm_map' := fun w ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (splitBitsEquiv n m).symm,
      ← Equiv.sum_comp (splitBitsEquiv n m).symm, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hLHS : (∑ x : Fin n → Bool,
        ‖(liftVariableRaw n m U w).ofLp ((splitBitsEquiv n m).symm (x, a))‖ ^ 2) =
        ‖U (liftVariableSlice w a)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [liftVariableRaw]
    have hRHS : (∑ x : Fin n → Bool,
        ‖w.ofLp ((splitBitsEquiv n m).symm (x, a))‖ ^ 2) =
        ‖liftVariableSlice w a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [liftVariableSlice]
    change (∑ x : Fin n → Bool,
        ‖(liftVariableRaw n m U w).ofLp ((splitBitsEquiv n m).symm (x, a))‖ ^ 2) =
      ∑ x : Fin n → Bool, ‖w.ofLp ((splitBitsEquiv n m).symm (x, a))‖ ^ 2
    rw [hLHS, hRHS, LinearIsometryEquiv.norm_map]

/-- Definitional coordinate expansion of `liftVariableUnitary`. -/
theorem liftVariableUnitary_def (n m : ℕ) (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (w : QubitSpace (n + m)) (z : Fin (n + m) → Bool) :
    (liftVariableUnitary n m U w).ofLp z =
      (U (WithLp.toLp 2 fun x' ↦ w.ofLp (Fin.append x' (splitBitsEquiv n m z).2))).ofLp
        (splitBitsEquiv n m z).1 := by
  rfl

@[simp]
theorem liftVariableUnitary_apply (n m : ℕ) (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (w : QubitSpace (n + m)) (z : Fin (n + m) → Bool) :
    (liftVariableUnitary n m U w).ofLp z =
      (U (WithLp.toLp 2 fun x' ↦ w.ofLp (Fin.append x' (splitBitsEquiv n m z).2))).ofLp
        (splitBitsEquiv n m z).1 := by
  rfl

@[simp]
theorem liftVariableUnitary_ancillaZeroEmbed (n m : ℕ)
    (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (v : QubitSpace n) :
    liftVariableUnitary n m U (ancillaZeroEmbed n m v) = ancillaZeroEmbed n m (U v) := by
  ext z
  rw [liftVariableUnitary_apply, ancillaZeroEmbed_apply]
  by_cases ha : (splitBitsEquiv n m z).2 = (fun _ : Fin m ↦ false)
  · have hslice : (WithLp.toLp 2 fun x' ↦
        (ancillaZeroEmbed n m v).ofLp (Fin.append x' (splitBitsEquiv n m z).2)) = v := by
      ext x'
      rw [ancillaZeroEmbed_apply]
      have hsp : splitBitsEquiv n m (Fin.append x' (splitBitsEquiv n m z).2) =
          (x', (splitBitsEquiv n m z).2) := by
        rw [← splitBitsEquiv_symm_apply, Equiv.apply_symm_apply]
      rw [hsp]
      simp only [ha, ite_true]
    rw [hslice]
    simp only [ha, ite_true]
  · have hslice : (WithLp.toLp 2 fun x' ↦
        (ancillaZeroEmbed n m v).ofLp (Fin.append x' (splitBitsEquiv n m z).2)) = 0 := by
      ext x'
      rw [ancillaZeroEmbed_apply]
      have hsp : splitBitsEquiv n m (Fin.append x' (splitBitsEquiv n m z).2) =
          (x', (splitBitsEquiv n m z).2) := by
        rw [← splitBitsEquiv_symm_apply, Equiv.apply_symm_apply]
      rw [hsp]
      simp only [ha, ite_false, PiLp.zero_apply]
    rw [hslice, map_zero, PiLp.zero_apply]
    simp only [ha, ite_false]

private lemma ket_basis_expansion {n : ℕ} (v : QubitSpace n) :
    v = ∑ x : Fin n → Bool, v.ofLp x • ket x := by
  ext y
  have hsum : ∀ T : Finset (Fin n → Bool),
      (∑ x ∈ T, v.ofLp x • ket x).ofLp y = ∑ x ∈ T, v.ofLp x * (ket x).ofLp y := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum Finset.univ]
  simp [ket_apply]

/-- Any `(n + m)`-qubit unitary oracle `Ojoint` acting on `|x⟩|0^m⟩` as
`(-1)^{1[x ∈ S]} |x⟩|0^m⟩` preserves the clean ancilla subspace across arbitrarily many Grover
iterations `W_joint ∘ Ojoint`. -/
theorem grover_joint_iteration_ancilla_invariant {n m : ℕ}
    (S : Finset (Fin n → Bool)) (Ojoint : QubitSpace (n + m) ≃ₗᵢ[ℂ] QubitSpace (n + m))
    (hO : ∀ x : Fin n → Bool,
      Ojoint (jointKet x (fun _ ↦ false)) =
        (if x ∈ S then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false))
    (k : ℕ) (v : QubitSpace n) :
    let Wjoint := liftVariableUnitary n m (diffusionOp n)
    let Gjoint := Ojoint.trans Wjoint
    let G := (oraclePhaseFlip S).trans (diffusionOp n)
    (Gjoint ^ k) (ancillaZeroEmbed n m v) = ancillaZeroEmbed n m ((G ^ k) v) := by
  have hO_embed : ∀ u : QubitSpace n,
      Ojoint (ancillaZeroEmbed n m u) = ancillaZeroEmbed n m (oraclePhaseFlip S u) := by
    intro u
    conv_lhs => rw [ket_basis_expansion u, map_sum, map_sum]
    conv_rhs => rw [ket_basis_expansion u, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, ancillaZeroEmbed_ket, hO x, oraclePhaseFlip_ket]
    split_ifs <;> simp [map_neg]
  intro Wjoint Gjoint G
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow1 : (Gjoint ^ (k + 1)) (ancillaZeroEmbed n m v) =
        Gjoint ((Gjoint ^ k) (ancillaZeroEmbed n m v)) := by
      rw [pow_succ']; rfl
    have hpow2 : (G ^ (k + 1)) v = G ((G ^ k) v) := by
      rw [pow_succ']; rfl
    rw [hpow1, hpow2, ih]
    change Wjoint (Ojoint (ancillaZeroEmbed n m ((G ^ k) v))) =
      ancillaZeroEmbed n m (diffusionOp n (oraclePhaseFlip S ((G ^ k) v)))
    rw [hO_embed, liftVariableUnitary_ancillaZeroEmbed]

/-! ### Grover Amplitude Amplification and Optimal Iteration Count -/

/-- Normalized uniform superposition over non-solutions `x ∉ S`:
`|α⟩ = (N - M)^{-1/2} ∑_{x ∉ S} |x⟩`. -/
noncomputable def nonSolutionState {n : ℕ} (S : Finset (Fin n → Bool)) : QubitSpace n :=
  ((1 / Real.sqrt ((2 ^ n - S.card : ℕ) : ℝ) : ℝ) : ℂ) • ∑ x ∈ Finset.univ \ S, ket x

/-- Definitional expansion of `nonSolutionState`. -/
theorem nonSolutionState_def {n : ℕ} (S : Finset (Fin n → Bool)) :
    nonSolutionState S =
      ((1 / Real.sqrt ((2 ^ n - S.card : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ x ∈ Finset.univ \ S, ket x := by
  rfl

/-- Normalized uniform superposition over solutions `x ∈ S`:
`|β⟩ = M^{-1/2} ∑_{x ∈ S} |x⟩`. -/
noncomputable def solutionState {n : ℕ} (S : Finset (Fin n → Bool)) : QubitSpace n :=
  ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) • ∑ x ∈ S, ket x

/-- Definitional expansion of `solutionState`. -/
theorem solutionState_def {n : ℕ} (S : Finset (Fin n → Bool)) :
    solutionState S = ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) • ∑ x ∈ S, ket x := by
  rfl

private lemma sum_ket_ofLp_mem {n : ℕ} (T : Finset (Fin n → Bool)) (y : Fin n → Bool) :
    (∑ x ∈ T, ket x).ofLp y = if y ∈ T then 1 else 0 := by
  classical
  have hsum : (∑ x ∈ T, ket x).ofLp y = ∑ x ∈ T, (ket x).ofLp y := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum]
  simp only [ket_apply]
  by_cases hy : y ∈ T
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy.symm]
    · intro hny; exact absurd hy hny
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro x hx; have hyx : y ≠ x := fun h ↦ hy (h ▸ hx); simp [hyx]

private lemma norm_sum_ket {n : ℕ} (T : Finset (Fin n → Bool)) :
    ‖∑ x ∈ T, ket x‖ = Real.sqrt (T.card : ℝ) := by
  classical
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.norm_sq_eq]
  simp_rw [sum_ket_ofLp_mem]
  have hterm : ∀ y : Fin n → Bool,
      ‖if y ∈ T then (1 : ℂ) else 0‖ ^ 2 = if y ∈ T then (1 : ℝ) else 0 := fun y ↦ by
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Normalization `‖|α⟩‖ = 1` when `S.card < 2 ^ n`. -/
theorem norm_nonSolutionState {n : ℕ} {S : Finset (Fin n → Bool)} (hlt : S.card < 2 ^ n) :
    ‖nonSolutionState S‖ = 1 := by
  have hcard : (Finset.univ \ S).card = 2 ^ n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpos : (0 : ℝ) < (2 ^ n - S.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  rw [nonSolutionState_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_sum_ket, hcard, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]

/-- Normalization `‖|β⟩‖ = 1` when `0 < S.card`. -/
theorem norm_solutionState {n : ℕ} {S : Finset (Fin n → Bool)} (hpos : 0 < S.card) :
    ‖solutionState S‖ = 1 := by
  have hrpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hpos
  rw [solutionState_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_sum_ket, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hrpos)]

/-- Orthogonality `⟨α | β⟩ = 0` between non-solution and solution basis superpositions. -/
theorem inner_nonSolutionState_solutionState {n : ℕ} (S : Finset (Fin n → Bool)) :
    inner ℂ (nonSolutionState S) (solutionState S) = 0 := by
  rw [nonSolutionState_def, solutionState_def, inner_smul_left, inner_smul_right,
    PiLp.inner_apply]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_))
  rw [RCLike.inner_apply, sum_ket_ofLp_mem, sum_ket_ofLp_mem]
  by_cases hy : y ∈ S
  · have hnot : y ∉ Finset.univ \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
    simp [hy, hnot]
  · simp [hy]

/-- Grover rotation angle `θ = 2 arcsin √(M / 2 ^ n)`. -/
noncomputable def groverAngle (n M : ℕ) : ℝ :=
  2 * Real.arcsin (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ)))

/-- Definitional expansion of `groverAngle`. -/
theorem groverAngle_def (n M : ℕ) :
    groverAngle n M = 2 * Real.arcsin (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ))) := by
  rfl

/-- Half-angle sine identity `sin (θ / 2) = √(M / 2 ^ n)` when `M ≤ 2 ^ n`. -/
theorem sin_groverAngle_div_two {n M : ℕ} (hle : M ≤ 2 ^ n) :
    Real.sin (groverAngle n M / 2) = Real.sqrt ((M : ℝ) / (2 ^ n : ℝ)) := by
  have hr : (M : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
    exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
  rw [groverAngle_def, mul_div_cancel_left₀ _ (by norm_num),
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((M : ℝ) / (2 ^ n : ℝ))])
      (Real.sqrt_le_one.mpr hr)]

/-- Half-angle cosine identity `cos (θ / 2) = √((2 ^ n - M) / 2 ^ n)` when `M ≤ 2 ^ n`. -/
theorem cos_groverAngle_div_two {n M : ℕ} (hle : M ≤ 2 ^ n) :
    Real.cos (groverAngle n M / 2) =
      Real.sqrt (((2 ^ n - M : ℕ) : ℝ) / (2 ^ n : ℝ)) := by
  have hr : (M : ℝ) / (2 ^ n : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
  have hcast : (((2 ^ n - M : ℕ) : ℝ)) = (2 ^ n : ℝ) - M := by
    rw [Nat.cast_sub hle]; push_cast; rfl
  have h1 : 1 - ((M : ℝ) / (2 ^ n : ℝ)) = (((2 ^ n - M : ℕ) : ℝ)) / (2 ^ n : ℝ) := by
    have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
    rw [hcast, one_sub_div hpow]
  rw [groverAngle_def, mul_div_cancel_left₀ _ (by norm_num), Real.cos_arcsin,
    Real.sq_sqrt (by positivity), h1]

/-- Decomposition `|ψ⟩ = cos(θ/2)|α⟩ + sin(θ/2)|β⟩` of the uniform superposition. -/
theorem uniformState_eq_rotation {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hlt : S.card < 2 ^ n) :
    uniformState n =
      (Real.cos (groverAngle n S.card / 2) : ℂ) • nonSolutionState S +
        (Real.sin (groverAngle n S.card / 2) : ℂ) • solutionState S := by
  have hle : S.card ≤ 2 ^ n := hlt.le
  have hnm : (0 : ℝ) < (2 ^ n - S.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hm : (0 : ℝ) < S.card := Nat.cast_pos.mpr hpos
  have hc : Real.cos (groverAngle n S.card / 2) *
      (1 / Real.sqrt ((2 ^ n - S.card : ℕ) : ℝ)) = 1 / Real.sqrt (2 ^ n) := by
    rw [cos_groverAngle_div_two hle, Real.sqrt_div (Nat.cast_nonneg _), mul_one_div,
      div_div_cancel_left₀ (Real.sqrt_ne_zero'.mpr hnm), one_div]
  have hs : Real.sin (groverAngle n S.card / 2) *
      (1 / Real.sqrt (S.card : ℝ)) = 1 / Real.sqrt (2 ^ n) := by
    rw [sin_groverAngle_div_two hle, Real.sqrt_div (Nat.cast_nonneg _), mul_one_div,
      div_div_cancel_left₀ (Real.sqrt_ne_zero'.mpr hm), one_div]
  have hcC : (Real.cos (groverAngle n S.card / 2) : ℂ) *
      ((1 / Real.sqrt ((2 ^ n - S.card : ℕ) : ℝ) : ℝ) : ℂ) =
      ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) := by exact_mod_cast hc
  have hsC : (Real.sin (groverAngle n S.card / 2) : ℂ) *
      ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) =
      ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) := by exact_mod_cast hs
  rw [uniformState_eq, nonSolutionState_def, solutionState_def, smul_smul, smul_smul, hcC, hsC,
    ← smul_add]
  congr 1
  have hsplit : (Finset.univ \ S) ∪ S = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ S)
  conv_lhs => rw [← hsplit]
  rw [Finset.sum_union Finset.sdiff_disjoint]

/-- Single Grover iteration `G_S = W ∘ O_S` on the `n`-qubit variable register. -/
noncomputable def groverOperator {n : ℕ} (S : Finset (Fin n → Bool)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  (oraclePhaseFlip S).trans (diffusionOp n)

/-- Definitional expansion of `groverOperator`. -/
theorem groverOperator_def {n : ℕ} (S : Finset (Fin n → Bool)) :
    groverOperator S = (oraclePhaseFlip S).trans (diffusionOp n) := by
  rfl

/-- Exact state after `k` Grover iterations:
`G^k |ψ⟩ = cos((2k+1)θ/2)|α⟩ + sin((2k+1)θ/2)|β⟩`. -/
theorem groverOperator_pow_uniformState {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hlt : S.card < 2 ^ n) (k : ℕ) :
    ((groverOperator S) ^ k) (uniformState n) =
      (Real.cos ((2 * k + 1 : ℝ) / 2 * groverAngle n S.card) : ℂ) • nonSolutionState S +
        (Real.sin ((2 * k + 1 : ℝ) / 2 * groverAngle n S.card) : ℂ) • solutionState S := by
  have hS0 : oraclePhaseFlip S (nonSolutionState S) = nonSolutionState S := by
    ext y
    rw [oraclePhaseFlip_apply, nonSolutionState_def, PiLp.smul_apply, smul_eq_mul,
      sum_ket_ofLp_mem]
    split_ifs with hyS hyDiff <;> simp_all
  have hS1 : oraclePhaseFlip S (solutionState S) = -solutionState S := by
    ext y
    rw [oraclePhaseFlip_apply, PiLp.neg_apply, solutionState_def, PiLp.smul_apply, smul_eq_mul,
      sum_ket_ofLp_mem]
    split_ifs <;> simp
  have hmain := QuantumQuery.grover_iterate_pow (nonSolutionState S) (solutionState S)
    (groverAngle n S.card / 2) (norm_nonSolutionState hlt) (norm_solutionState hpos)
    (inner_nonSolutionState_solutionState S) (oraclePhaseFlip S) hS0 hS1 k
  let a0 : QubitSpace n :=
    (Real.cos (groverAngle n S.card / 2) : ℂ) • nonSolutionState S +
      (Real.sin (groverAngle n S.card / 2) : ℂ) • solutionState S
  have ha0 : a0 = uniformState n := (uniformState_eq_rotation hpos hlt).symm
  have hG : (oraclePhaseFlip S).trans
      (QuantumQuery.reflectUnitVec a0 (by rw [ha0]; exact norm_uniformState n)) =
      groverOperator S := by
    apply LinearIsometryEquiv.ext
    intro v
    rw [LinearIsometryEquiv.trans_apply, groverOperator_def, LinearIsometryEquiv.trans_apply,
      diffusionOp_def]
    simp only [QuantumQuery.reflectUnitVec_apply, ha0]
  have hmain' : ((groverOperator S) ^ k) (uniformState n) =
      (Real.cos ((2 * (k : ℝ) + 1) * (groverAngle n S.card / 2)) : ℂ) • nonSolutionState S +
        (Real.sin ((2 * (k : ℝ) + 1) * (groverAngle n S.card / 2)) : ℂ) • solutionState S := by
    calc ((groverOperator S) ^ k) (uniformState n)
        = (((oraclePhaseFlip S).trans
            (QuantumQuery.reflectUnitVec a0 (by rw [ha0]; exact norm_uniformState n)) ^ k)
            a0) := by rw [hG, ha0]
      _ = _ := hmain
  rw [hmain']
  have harg : (2 * (k : ℝ) + 1) * (groverAngle n S.card / 2) =
      (2 * k + 1 : ℝ) / 2 * groverAngle n S.card := by ring
  rw [harg]

/-- First Grover iteration `G |ψ⟩ = cos(3θ/2)|α⟩ + sin(3θ/2)|β⟩`. -/
theorem groverOperator_one_uniformState {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hlt : S.card < 2 ^ n) :
    groverOperator S (uniformState n) =
      (Real.cos (3 / 2 * groverAngle n S.card) : ℂ) • nonSolutionState S +
        (Real.sin (3 / 2 * groverAngle n S.card) : ℂ) • solutionState S := by
  have h := groverOperator_pow_uniformState hpos hlt 1
  norm_num at h ⊢
  exact h

/-- Success probability of measuring a solution in `S` after `k` Grover iterations is
`sin²((2k+1)θ/2)`. -/
theorem grover_solution_prob {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hlt : S.card < 2 ^ n) (k : ℕ) :
    (∑ x ∈ S, bornProb (((groverOperator S) ^ k) (uniformState n)) x) =
      Real.sin ((2 * k + 1 : ℝ) / 2 * groverAngle n S.card) ^ 2 := by
  rw [groverOperator_pow_uniformState hpos hlt k]
  have hprob : ∀ x ∈ S,
      bornProb ((Real.cos ((2 * k + 1 : ℝ) / 2 * groverAngle n S.card) : ℂ) •
          nonSolutionState S +
        (Real.sin ((2 * k + 1 : ℝ) / 2 * groverAngle n S.card) : ℂ) •
          solutionState S) x =
        Real.sin ((2 * k + 1 : ℝ) / 2 * groverAngle n S.card) ^ 2 / (S.card : ℝ) := by
    intro x hx
    rw [bornProb_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, nonSolutionState_def, solutionState_def, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, sum_ket_ofLp_mem, sum_ket_ofLp_mem]
    have hxnot : x ∉ Finset.univ \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hx
    simp only [hxnot, ↓reduceIte, hx, mul_zero, zero_add, mul_one]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      one_div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_one_div]
  rw [Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Optimal Grover iteration count `K = round(arccos √(M/N) / θ)`. -/
noncomputable def groverOptimalIters (n M : ℕ) : ℕ :=
  Int.toNat (round (Real.arccos (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ))) / groverAngle n M))

/-- Definitional expansion of `groverOptimalIters`. -/
theorem groverOptimalIters_def (n M : ℕ) :
    groverOptimalIters n M =
      Int.toNat (round (Real.arccos (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ))) / groverAngle n M)) := by
  rfl

/-- Near-unit lower bound `sin²((2K+1)θ/2) ≥ 1 - M / 2^n` at the optimal iteration count
`K = groverOptimalIters n S.card` whenever `0 < S.card < 2 ^ n`. -/
theorem groverOptimalIters_prob_ge {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hlt : S.card < 2 ^ n) :
    1 - (S.card : ℝ) / (2 ^ n : ℝ) ≤
      Real.sin ((2 * (groverOptimalIters n S.card : ℝ) + 1 : ℝ) / 2 *
        groverAngle n S.card) ^ 2 := by
  set M : ℕ := S.card
  set θ : ℝ := groverAngle n M
  have hrpos : (0 : ℝ) < (M : ℝ) / (2 ^ n : ℝ) := by positivity
  have hrlt1 : (M : ℝ) / (2 ^ n : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hlt
  have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) / (2 ^ n : ℝ)) := Real.sqrt_pos.mpr hrpos
  have hsqrt_lt1 : Real.sqrt ((M : ℝ) / (2 ^ n : ℝ)) < 1 :=
    (Real.sqrt_lt_sqrt hrpos.le hrlt1).trans_eq Real.sqrt_one
  have hhalf_pos : 0 < θ / 2 := by
    dsimp [θ]; rw [groverAngle_def, mul_div_cancel_left₀ _ (by norm_num)]
    exact Real.arcsin_pos.mpr hsqrt_pos
  have hhalf_lt : θ / 2 < Real.pi / 2 := by
    dsimp [θ]; rw [groverAngle_def, mul_div_cancel_left₀ _ (by norm_num)]
    exact Real.arcsin_lt_pi_div_two.mpr hsqrt_lt1
  have hθ_pos : 0 < θ := by linarith
  have harccos : Real.arccos (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ))) = Real.pi / 2 - θ / 2 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    dsimp [θ]; rw [groverAngle_def, mul_div_cancel_left₀ _ (by norm_num)]
  set q : ℝ := Real.arccos (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ))) / θ
  have hq_gt : -(1 / 2 : ℝ) < q := by
    dsimp [q]
    rw [harccos, lt_div_iff₀ hθ_pos]
    linarith [Real.pi_pos, hhalf_lt]
  have hround_nn : (0 : ℤ) ≤ round q := by
    have hsub := (abs_le.mp (abs_sub_round q)).2
    have hm1 : (-1 : ℝ) < (round q : ℝ) := by linarith
    have hm1Z : (-1 : ℤ) < round q := by exact_mod_cast hm1
    omega
  have hK_eq : (groverOptimalIters n M : ℝ) = (round q : ℝ) := by
    rw [groverOptimalIters_def]
    change ((Int.toNat (round q) : ℤ) : ℝ) = (round q : ℝ)
    rw [Int.toNat_of_nonneg hround_nn]
  have hdelta_abs : |(2 * (groverOptimalIters n M : ℝ) + 1) / 2 * θ - Real.pi / 2| ≤ θ / 2 := by
    rw [hK_eq]
    have hdiff : (2 * (round q : ℝ) + 1) / 2 * θ - Real.pi / 2 = ((round q : ℝ) - q) * θ := by
      dsimp [q]; rw [harccos]; field_simp [hθ_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos hθ_pos, abs_sub_comm]
    calc |q - (round q : ℝ)| * θ ≤ (1 / 2 : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (abs_sub_round q) hθ_pos.le
      _ = θ / 2 := by ring
  set δ : ℝ := (2 * (groverOptimalIters n M : ℝ) + 1) / 2 * θ - Real.pi / 2
  have hsin_eq : Real.sin ((2 * (groverOptimalIters n M : ℝ) + 1) / 2 * θ) = Real.cos δ := by
    have harg : (2 * (groverOptimalIters n M : ℝ) + 1) / 2 * θ = δ + Real.pi / 2 := by
      dsimp [δ]; ring
    rw [harg, Real.sin_add_pi_div_two]
  have hcos_le : Real.cos (θ / 2) ≤ Real.cos δ := by
    have hcos_abs : Real.cos δ = Real.cos |δ| := (Real.cos_abs δ).symm
    rw [hcos_abs]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg δ, (hdelta_abs.trans hhalf_lt.le).trans (by linarith [Real.pi_pos])⟩
      ⟨hhalf_pos.le, hhalf_lt.le.trans (by linarith [Real.pi_pos])⟩ hdelta_abs
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhalf_lt.le⟩
  have hsq :
      Real.cos (θ / 2) ^ 2 ≤
        Real.sin ((2 * (groverOptimalIters n M : ℝ) + 1) / 2 * θ) ^ 2 := by
    rw [hsin_eq]
    exact sq_le_sq' (by linarith) hcos_le
  have hcos_sq : Real.cos (θ / 2) ^ 2 = 1 - (M : ℝ) / (2 ^ n : ℝ) := by
    dsimp [θ]
    rw [cos_groverAngle_div_two hlt.le, Real.sq_sqrt (by positivity), Nat.cast_sub hlt.le]
    have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
    push_cast
    rw [sub_div, div_self hpow]
  exact hcos_sq.symm.le.trans hsq

end Papers.arxiv_2310_05013
