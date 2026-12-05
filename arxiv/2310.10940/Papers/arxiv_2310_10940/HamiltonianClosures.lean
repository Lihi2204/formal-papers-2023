module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Joshua Burby, "A BBGKY-like
   Hierarchy for Quantum Field Theories", arXiv:2310.10940 (v1),
   https://arxiv.org/abs/2310.10940v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Ideal.Basic
public import Papers.arxiv_2310_10940.FiltrationHierarchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Non-Hamiltonian Truncations, Lie-Poisson Pushforwards, and Ideal Closures

Section 4 (`\label{sec:4}`, line 186) and Section 6 (`\label{sec:6}`, lines 261-263) of
Michael H. Updike and Joshua W. Burby, *A BBGKY-like Hierarchy for Quantum Field Theories*,
`arXiv:2310.10940v1`, formalized under standard Lean axioms over an arbitrary complete complex
Hilbert space `H`.

## Main declarations

- `Papers.arxiv_2310_10940.zeroTruncation_incompatible_with_densityState`,
  `Papers.arxiv_2310_10940.zeroTruncation_unbounded_linear_growth`: incompatibility of naive
  zero-truncation with density-state normalization and uniform unitary bounds.
- `Papers.arxiv_2310_10940.closedPairBracket`, `Papers.arxiv_2310_10940.closedPoissonBracket`,
  `Papers.arxiv_2310_10940.exists_factorized_closure_violating_jacobi`: failure of the Jacobi
  identity for explicit quadratic factorized closures on the first two hierarchy levels.
- `Papers.arxiv_2310_10940.liePoissonBracket`,
  `Papers.arxiv_2310_10940.filtrationLieDualPushforward`,
  `Papers.arxiv_2310_10940.filtrationLieDualPushforward_poissonBracket`,
  `Papers.arxiv_2310_10940.liePoisson_pushforward_flow`: exact Lie-Poisson pushforward from
  `Module.Dual ℝ 𝔤_P` to `FiltrationDualSeq ℱ`.
- `Papers.arxiv_2310_10940.lieIdealOfStarTwoSidedIdeal`,
  `Papers.arxiv_2310_10940.directSumLieIdeal`,
  `Papers.arxiv_2310_10940.quotientFiltrationSubspace`,
  `Papers.arxiv_2310_10940.quotientSumHom`,
  `Papers.arxiv_2310_10940.idealAnnihilatorSubspace`,
  `Papers.arxiv_2310_10940.idealAnnihilatorPhaseSpace`,
  `Papers.arxiv_2310_10940.idealAnnihilatorEquivQuotientDual`: Lie-ideal quotient reduction
  `P_ℐ ⊂ 𝔇` and Hamiltonian flow pushforward.
- `Papers.arxiv_2310_10940.FiniteFiltrationDual`,
  `Papers.arxiv_2310_10940.finiteHierarchyPhaseSpace`,
  `Papers.arxiv_2310_10940.truncateFiltrationDual`,
  `Papers.arxiv_2310_10940.image_truncateFiltrationDual_hierarchyPhaseSpace`: finite-`N`
  state-space projection `𝔇 → ∏_{i=1}^N 𝔡_i`.

## Source correspondence

In `Arxiv_Draft.tex` (`arXiv:2310.10940v1`):
- Section 4, line 186: `zeroTruncation_incompatible_with_densityState`,
  `zeroTruncation_unbounded_linear_growth`, `exists_factorized_closure_violating_jacobi`.
- Section 6, lines 261-262: `liePoisson_pushforward_flow`, `lieIdealOfStarTwoSidedIdeal`,
  `directSumLieIdeal`, `quotientFiltrationSubspace`, `quotientSumHom`,
  `idealAnnihilatorSubspace`, `idealAnnihilatorPhaseSpace`, `idealAnnihilatorEquivQuotientDual`.
- Section 6, line 263: `FiniteFiltrationDual`, `finiteHierarchyPhaseSpace`,
  `truncateFiltrationDual`, `image_truncateFiltrationDual_hierarchyPhaseSpace`.

## Formalization Notes

None in Section 4 line 186 and Section 6 lines 261-263 (`arXiv:2310.10940v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_2310_10940

open InnerProductSpace PaperLib.OperatorIdeal TauCeti
open scoped ComplexOrder InnerProductSpace

universe u v

/-! ### 1. Non-Hamiltonian Naive Truncations and Ad-Hoc Factorized Closures -/

section TruncationsAndClosures

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `levelDualMap ℱ j ρ = 0` and `i ≤ j`, then `levelDualMap ℱ i ρ = 0` by monotonicity. -/
theorem levelDualMap_eq_zero_of_le (ℱ : LieFiltration H) {i j : ℕ+} (hij : i ≤ j)
    {ρ : HermitianTraceClass H} (h : levelDualMap ℱ j ρ = 0) : levelDualMap ℱ i ρ = 0 := by
  ext A; simpa only [levelDualMap_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun h ⟨A.1, ℱ.mono hij A.2⟩

/-- Any normalized density state evaluates to `1` on `1 : HermitianOp H` whenever `1 ∈ 𝔤_i`. -/
theorem levelDualMap_one_eq_one_of_isDensityState (ℱ : LieFiltration H) {i : ℕ+}
    (h1 : (1 : HermitianOp H) ∈ ℱ.subspace i) {ρ : HermitianTraceClass H}
    (hρ : IsDensityState ρ.toTraceClassEnd) : levelDualMap ℱ i ρ ⟨1, h1⟩ = 1 := by
  rw [levelDualMap_apply, tracePairing_one, HermitianTraceClass.trace_apply,
    (isDensityState_iff.1 hρ).2, Complex.one_re]

/-- **Incompatibility of naive zero-truncation with normalized states**: whenever `1 ∈ 𝔤_{N+1}`,
no density state `ρ` can satisfy `levelDualMap ℱ (N + 1) ρ = 0`. -/
theorem zeroTruncation_incompatible_with_densityState (ℱ : LieFiltration H) (N : ℕ+)
    (h1 : (1 : HermitianOp H) ∈ ℱ.subspace (N + 1)) {ρ : HermitianTraceClass H}
    (hρ : IsDensityState ρ.toTraceClassEnd) : levelDualMap ℱ (N + 1) ρ ≠ 0 := fun h0 ↦ by
  have hval := DFunLike.congr_fun h0 ⟨1, h1⟩
  rw [LinearMap.zero_apply, levelDualMap_one_eq_one_of_isDensityState ℱ h1 hρ] at hval
  exact one_ne_zero hval

/-- Correspondingly, `[ρ]_{N+1} ≠ 0` in `LevelQuotient ℱ (N + 1)` for every density state `ρ`. -/
theorem levelQuotientMk_ne_zero_of_isDensityState (ℱ : LieFiltration H) (N : ℕ+)
    (h1 : (1 : HermitianOp H) ∈ ℱ.subspace (N + 1)) {ρ : HermitianTraceClass H}
    (hρ : IsDensityState ρ.toTraceClassEnd) : levelQuotientMk ℱ (N + 1) ρ ≠ 0 := fun h0 ↦ by
  apply zeroTruncation_incompatible_with_densityState ℱ N h1 hρ
  have hq := congrArg (levelQuotientPairing ℱ (N + 1)) h0
  rwa [levelQuotientPairing_mk, map_zero] at hq

private abbrev QubitSpace := EuclideanSpace ℂ (Fin 2)
private def qubitE0 : QubitSpace := EuclideanSpace.single 0 1
private def qubitE1 : QubitSpace := EuclideanSpace.single 1 1

private theorem qubitE0_norm : ‖qubitE0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
private theorem qubitE1_norm : ‖qubitE1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
private theorem inner_qubitE0_qubitE1 : ⟪qubitE0, qubitE1⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
private theorem inner_qubitE1_qubitE0 : ⟪qubitE1, qubitE0⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (1 : Fin 2) ≠ 0)
private theorem inner_qubitE0_self : ⟪qubitE0, qubitE0⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, qubitE0_norm]; norm_num
private theorem inner_qubitE1_self : ⟪qubitE1, qubitE1⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, qubitE1_norm]; norm_num
private theorem qubit_decomp (v : QubitSpace) : v = v 0 • qubitE0 + v 1 • qubitE1 := by
  ext i; fin_cases i <;> simp [qubitE0, qubitE1]
private theorem qubit_op_ext {A B : HermitianOp QubitSpace}
    (h0 : A.op qubitE0 = B.op qubitE0) (h1 : A.op qubitE1 = B.op qubitE1) : A = B := by
  apply HermitianOp.ext; ext v; rw [qubit_decomp v]; simp [map_add, map_smul, h0, h1]

private def pauliX : HermitianOp QubitSpace :=
  ⟨rankOne ℂ qubitE0 qubitE1 + rankOne ℂ qubitE1 qubitE0, by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, adjoint_rankOne, adjoint_rankOne,
      add_comm]⟩
private def pauliY : HermitianOp QubitSpace :=
  ⟨(-Complex.I) • (rankOne ℂ qubitE0 qubitE1 - rankOne ℂ qubitE1 qubitE0), by
    rw [isSelfAdjoint_iff, star_smul, star_sub, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, adjoint_rankOne, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg, ← neg_sub, smul_neg, neg_smul]⟩
private def pauliZ : HermitianOp QubitSpace :=
  ⟨rankOne ℂ qubitE0 qubitE0 - rankOne ℂ qubitE1 qubitE1, by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, adjoint_rankOne, adjoint_rankOne]⟩

private theorem pauliX_e0 : pauliX.op qubitE0 = qubitE1 := by
  simp [pauliX, rankOne_apply, inner_qubitE1_qubitE0, qubitE0_norm]
private theorem pauliX_e1 : pauliX.op qubitE1 = qubitE0 := by
  simp [pauliX, rankOne_apply, inner_qubitE0_qubitE1, qubitE1_norm]
private theorem pauliY_e0 : pauliY.op qubitE0 = Complex.I • qubitE1 := by
  simp [pauliY, rankOne_apply, inner_qubitE1_qubitE0, qubitE0_norm]
private theorem pauliY_e1 : pauliY.op qubitE1 = (-Complex.I) • qubitE0 := by
  simp [pauliY, rankOne_apply, inner_qubitE0_qubitE1, qubitE1_norm]
private theorem pauliZ_e0 : pauliZ.op qubitE0 = qubitE0 := by
  simp [pauliZ, rankOne_apply, inner_qubitE1_qubitE0, qubitE0_norm]
private theorem pauliZ_e1 : pauliZ.op qubitE1 = -qubitE1 := by
  simp [pauliZ, rankOne_apply, inner_qubitE0_qubitE1, qubitE1_norm]

private theorem pauliX_lie_pauliY : ⁅pauliX, pauliY⁆ = (2 : ℝ) • pauliZ := by
  refine qubit_op_ext ?_ ?_
  · rw [HermitianOp.op_lie, HermitianOp.op_smul, smul_apply, smul_apply, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, pauliY_e0, map_smul, pauliX_e1, pauliX_e0, pauliY_e1,
      ← sub_smul, smul_smul, pauliZ_e0, ← algebraMap_smul ℂ (2 : ℝ), Complex.coe_algebraMap]
    exact congrArg (· • qubitE0) (by push_cast; linear_combination -2 * Complex.I_sq)
  · rw [HermitianOp.op_lie, HermitianOp.op_smul, smul_apply, smul_apply, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, pauliY_e1, map_smul, pauliX_e0, pauliX_e1, pauliY_e0,
      ← sub_smul, smul_smul, pauliZ_e1, ← algebraMap_smul ℂ (2 : ℝ), Complex.coe_algebraMap,
      smul_neg, ← neg_smul]
    exact congrArg (· • qubitE1) (by push_cast; linear_combination 2 * Complex.I_sq)

private theorem pauliY_lie_pauliZ : ⁅pauliY, pauliZ⁆ = (2 : ℝ) • pauliX := by
  refine qubit_op_ext ?_ ?_
  · rw [HermitianOp.op_lie, HermitianOp.op_smul, smul_apply, smul_apply, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, pauliZ_e0, pauliY_e0, map_smul, pauliZ_e1, smul_neg,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul, pauliX_e0, ← algebraMap_smul ℂ (2 : ℝ),
      Complex.coe_algebraMap]
    exact congrArg (· • qubitE1) (by push_cast; linear_combination -2 * Complex.I_sq)
  · rw [HermitianOp.op_lie, HermitianOp.op_smul, smul_apply, smul_apply, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, pauliZ_e1, map_neg, pauliY_e1, map_smul, pauliZ_e0,
      ← neg_smul, ← sub_smul, smul_smul, pauliX_e1, ← algebraMap_smul ℂ (2 : ℝ),
      Complex.coe_algebraMap]
    exact congrArg (· • qubitE0) (by push_cast; linear_combination -2 * Complex.I_sq)

private theorem pauliZ_lie_pauliX : ⁅pauliZ, pauliX⁆ = (2 : ℝ) • pauliY := by
  refine qubit_op_ext ?_ ?_
  · rw [HermitianOp.op_lie, HermitianOp.op_smul, smul_apply, smul_apply, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, pauliX_e0, pauliZ_e1, pauliZ_e0, pauliX_e0, pauliY_e0,
      ← algebraMap_smul ℂ (2 : ℝ), Complex.coe_algebraMap, smul_smul,
      show -qubitE1 - qubitE1 = (-2 : ℂ) • qubitE1 by module, smul_smul]
    exact congrArg (· • qubitE1) (by push_cast; ring)
  · rw [HermitianOp.op_lie, HermitianOp.op_smul, smul_apply, smul_apply, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, pauliX_e1, pauliZ_e0, pauliZ_e1, map_neg, pauliX_e1,
      sub_neg_eq_add, pauliY_e1, ← algebraMap_smul ℂ (2 : ℝ), Complex.coe_algebraMap, smul_smul,
      ← two_smul ℂ qubitE0, smul_smul]
    exact congrArg (· • qubitE0) (by push_cast; ring)

/-- **Unbounded linear growth under naive `N = 2` zero-truncation**: setting levels `> 2` to zero
for a qubit Hamiltonian `H₂ = σ_x` freezes `[ρ]_2` at its initial value and drives linear drift in
`[ρ]_1`, violating the uniform unitary bound `|⟨ρ(t), σ_y⟩| ≤ ‖σ_y‖`. -/
theorem zeroTruncation_unbounded_linear_growth :
    let ℱ := (OperatorFiltration.constTop (EuclideanSpace ℂ (Fin 2))).toLieFiltration
    ∃ (H₂ : ℱ.subspace 2) (O_y : ℱ.subspace 1)
      (ρ₀ : HermitianTraceClass (EuclideanSpace ℂ (Fin 2))),
      ρ₀ ∈ phaseSpaceCone (EuclideanSpace ℂ (Fin 2)) ∧ IsDensityState ρ₀.toTraceClassEnd ∧
      let q₂ : ℝ → LevelQuotient ℱ (shiftIndex 1 2) :=
        fun _ ↦ levelQuotientMk ℱ (shiftIndex 1 2) ρ₀
      let v : LevelQuotient ℱ 1 := crossLevelLiouville ℱ 1 2 H₂ (q₂ 0)
      let q₁ : ℝ → LevelQuotient ℱ 1 := fun t ↦ levelQuotientMk ℱ 1 ρ₀ + t • v
      v ≠ 0 ∧
      (∀ (t : ℝ) (O : ℱ.subspace 1),
        HasDerivAt (fun s ↦ levelObservableEval ℱ 1 O (q₁ s))
          (levelObservableEval ℱ 1 O (crossLevelLiouville ℱ 1 2 H₂ (q₂ t))) t) ∧
      (∀ (t : ℝ) (O₂ : ℱ.subspace (shiftIndex 1 2)),
        HasDerivAt (fun s ↦ levelObservableEval ℱ (shiftIndex 1 2) O₂ (q₂ s)) 0 t) ∧
      Filter.Tendsto (fun t : ℝ ↦ |levelObservableEval ℱ 1 O_y (q₁ t)|)
        Filter.atTop Filter.atTop ∧
      (∀ (ρ : ℝ → HermitianTraceClass (EuclideanSpace ℂ (Fin 2))),
        (∀ t : ℝ, ‖ρ t‖ = 1) → ∀ t : ℝ, |tracePairing (ρ t) O_y.1| ≤ ‖O_y.1‖) ∧
      (∀ t : ℝ, |tracePairing (unitaryFlow H₂.1 t ρ₀) O_y.1| ≤ ‖O_y.1‖) := by
  intro ℱ
  let H₂ : ℱ.subspace 2 := ⟨pauliX, by simp [ℱ]⟩
  let O_y : ℱ.subspace 1 := ⟨pauliY, by simp [ℱ]⟩
  let ρ₀ : HermitianTraceClass QubitSpace := HermitianTraceClass.rankOneSelf qubitE0
  have hρ₀_cone : ρ₀ ∈ phaseSpaceCone QubitSpace := rankOneSelf_mem_phaseSpaceCone qubitE0
  have hρ₀_dens : IsDensityState ρ₀.toTraceClassEnd :=
    HermitianTraceClass.toTraceClassEnd_rankOneSelf qubitE0 ▸
      isDensityState_traceClassRankOne qubitE0_norm
  have hyv_eq : levelObservableEval ℱ 1 O_y
      (crossLevelLiouville ℱ 1 2 H₂ (levelQuotientMk ℱ (shiftIndex 1 2) ρ₀)) = -2 := by
    rw [crossLevelLiouville_mk, levelObservableEval_mk,
      ← tracePairing_commutator_eq_liouvilleVectorField, show O_y.1 = pauliY from rfl,
      show H₂.1 = pauliX from rfl, ← lie_skew, pauliX_lie_pauliY, map_neg, map_smul, smul_eq_mul,
      tracePairing_rankOneSelf_left, pauliZ_e0, inner_qubitE0_self]
    norm_num
  let q₂ : ℝ → LevelQuotient ℱ (shiftIndex 1 2) :=
    fun _ ↦ levelQuotientMk ℱ (shiftIndex 1 2) ρ₀
  let v : LevelQuotient ℱ 1 := crossLevelLiouville ℱ 1 2 H₂ (q₂ 0)
  let q₁ : ℝ → LevelQuotient ℱ 1 := fun t ↦ levelQuotientMk ℱ 1 ρ₀ + t • v
  refine ⟨H₂, O_y, ρ₀, hρ₀_cone, hρ₀_dens, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv
    have hv0 : v = 0 := hv
    have hv_y := hyv_eq
    change levelObservableEval ℱ 1 O_y v = -2 at hv_y
    rw [hv0, map_zero] at hv_y
    norm_num at hv_y
  · intro t O
    have hfun : (fun s : ℝ ↦ levelObservableEval ℱ 1 O (q₁ s)) = fun s : ℝ ↦
        levelObservableEval ℱ 1 O (levelQuotientMk ℱ 1 ρ₀) + s * levelObservableEval ℱ 1 O v := by
      funext s; simp only [q₁, map_add, map_smul, smul_eq_mul]
    change HasDerivAt (fun s : ℝ ↦ levelObservableEval ℱ 1 O (q₁ s))
      (levelObservableEval ℱ 1 O (crossLevelLiouville ℱ 1 2 H₂ (q₂ t))) t
    rw [hfun, show q₂ t = q₂ 0 from rfl]
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id t).mul_const (levelObservableEval ℱ 1 O v)).const_add
        (levelObservableEval ℱ 1 O (levelQuotientMk ℱ 1 ρ₀))
  · intro t O₂
    exact hasDerivAt_const t (levelObservableEval ℱ (shiftIndex 1 2) O₂ (q₂ 0))
  · have hy0 : levelObservableEval ℱ 1 O_y (levelQuotientMk ℱ 1 ρ₀) = 0 := by
      rw [levelObservableEval_mk, tracePairing_rankOneSelf_left, show O_y.1 = pauliY from rfl,
        pauliY_e0, inner_smul_right, inner_qubitE0_qubitE1, mul_zero, Complex.zero_re]
    have hlin : (fun t : ℝ ↦ |levelObservableEval ℱ 1 O_y (q₁ t)|) = fun t ↦ (2 : ℝ) * |t| := by
      funext t; simp only [q₁, map_add, map_smul, smul_eq_mul, hy0,
        show levelObservableEval ℱ 1 O_y v = -2 from hyv_eq, zero_add, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    change Filter.Tendsto (fun t : ℝ ↦ |levelObservableEval ℱ 1 O_y (q₁ t)|)
      Filter.atTop Filter.atTop
    rw [hlin]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (Filter.tendsto_atTop_mono le_abs_self Filter.tendsto_id)
  · intro ρ hρ t; simpa only [hρ t, one_mul] using abs_tracePairing_le (ρ t) O_y.1
  · intro t
    have hnorm : ‖unitaryFlow H₂.1 t ρ₀‖ = 1 := by
      rw [(unitaryFlow_preserves_phaseSpace H₂.1 t ρ₀).2.1, HermitianTraceClass.norm_def,
        hρ₀_dens.norm_eq_one]
    simpa only [hnorm, one_mul] using abs_tracePairing_le (unitaryFlow H₂.1 t ρ₀) O_y.1

/-- Reduced two-level dual state space `P₂ = 𝔤₁* × 𝔤₂*`. -/
abbrev ReducedDualPair (ℱ : LieFiltration H) :=
  Module.Dual ℝ (ℱ.subspace 1) × Module.Dual ℝ (ℱ.subspace 2)

/-- Canonical pairing on `P₂ × (𝔤₁ × 𝔤₂)`. -/
def reducedPairPairing (ℱ : LieFiltration H) (p : ReducedDualPair ℱ)
    (A : ℱ.subspace 1 × ℱ.subspace 2) : ℝ := p.1 A.1 + p.2 A.2

theorem reducedPairPairing_def (ℱ : LieFiltration H) (p : ReducedDualPair ℱ)
    (A : ℱ.subspace 1 × ℱ.subspace 2) : reducedPairPairing ℱ p A = p.1 A.1 + p.2 A.2 := (rfl)

theorem reducedPairPairing_separatingRight {ℱ : LieFiltration H} {A : ℱ.subspace 1 × ℱ.subspace 2}
    (h : ∀ p : ReducedDualPair ℱ, reducedPairPairing ℱ p A = 0) : A = 0 := by
  ext1
  · rw [Prod.fst_zero, ← Module.eval_apply_eq_zero_iff (K := ℝ) (V := ℱ.subspace 1)]
    ext φ; simpa only [Module.Dual.eval_apply, reducedPairPairing_def, LinearMap.zero_apply,
      add_zero] using h (φ, 0)
  · rw [Prod.snd_zero, ← Module.eval_apply_eq_zero_iff (K := ℝ) (V := ℱ.subspace 2)]
    ext ψ; simpa only [Module.Dual.eval_apply, reducedPairPairing_def, LinearMap.zero_apply,
      zero_add] using h (0, ψ)

/-- Linear observable `p ↦ p.1 A.1 + p.2 A.2` on `ReducedDualPair ℱ`. -/
def reducedLinearObservable (ℱ : LieFiltration H) (A : ℱ.subspace 1 × ℱ.subspace 2) :
    ReducedDualPair ℱ → ℝ := fun p ↦ reducedPairPairing ℱ p A

@[simp, grind =]
theorem reducedLinearObservable_apply (ℱ : LieFiltration H) (A : ℱ.subspace 1 × ℱ.subspace 2)
    (p : ReducedDualPair ℱ) : reducedLinearObservable ℱ A p = reducedPairPairing ℱ p A := (rfl)

/-- Directional functional derivative on the two-level reduced state space `P₂`. -/
def HasReducedFunctionalDerivAt (ℱ : LieFiltration H) (F : ReducedDualPair ℱ → ℝ)
    (dF : ℱ.subspace 1 × ℱ.subspace 2) (p : ReducedDualPair ℱ) : Prop :=
  ∀ δp : ReducedDualPair ℱ, HasDerivAt (fun ε : ℝ ↦ F (p + ε • δp)) (reducedPairPairing ℱ δp dF) 0

theorem HasReducedFunctionalDerivAt.unique {ℱ : LieFiltration H} {F : ReducedDualPair ℱ → ℝ}
    {dF₁ dF₂ : ℱ.subspace 1 × ℱ.subspace 2} {p : ReducedDualPair ℱ}
    (h₁ : HasReducedFunctionalDerivAt ℱ F dF₁ p)
    (h₂ : HasReducedFunctionalDerivAt ℱ F dF₂ p) : dF₁ = dF₂ := by
  refine sub_eq_zero.1 <| reducedPairPairing_separatingRight fun δp ↦ ?_
  have h := (h₁ δp).unique (h₂ δp)
  simp only [reducedPairPairing_def, Prod.fst_sub, Prod.snd_sub, map_sub] at h ⊢; linarith

theorem hasReducedFunctionalDerivAt_linearObservable (ℱ : LieFiltration H)
    (A : ℱ.subspace 1 × ℱ.subspace 2) (p : ReducedDualPair ℱ) :
    HasReducedFunctionalDerivAt ℱ (reducedLinearObservable ℱ A) A p := fun δp ↦ by
  rw [show (fun ε : ℝ ↦ reducedLinearObservable ℱ A (p + ε • δp)) =
    fun ε : ℝ ↦ reducedPairPairing ℱ p A + ε * reducedPairPairing ℱ δp A by
      funext ε; simp only [reducedLinearObservable_apply, reducedPairPairing_def, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]; ring]
  simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const
    (reducedPairPairing ℱ δp A)).const_add (reducedPairPairing ℱ p A)

theorem hasReducedFunctionalDerivAt_const (ℱ : LieFiltration H) (c : ℝ)
    (p : ReducedDualPair ℱ) : HasReducedFunctionalDerivAt ℱ (fun _ ↦ c) 0 p := fun δp ↦ by
  simpa only [reducedPairPairing_def, Prod.fst_zero, Prod.snd_zero, map_zero, add_zero] using
    hasDerivAt_const (0 : ℝ) c

theorem HasReducedFunctionalDerivAt.const_smul (c : ℝ) {ℱ : LieFiltration H}
    {F : ReducedDualPair ℱ → ℝ} {dF : ℱ.subspace 1 × ℱ.subspace 2} {p : ReducedDualPair ℱ}
    (hF : HasReducedFunctionalDerivAt ℱ F dF p) :
    HasReducedFunctionalDerivAt ℱ (fun q ↦ c * F q) (c • dF) p := fun δp ↦ by
  rw [reducedPairPairing_def, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_add]; exact (hF δp).const_mul c

theorem HasReducedFunctionalDerivAt.mul {ℱ : LieFiltration H} {F G : ReducedDualPair ℱ → ℝ}
    {dF dG : ℱ.subspace 1 × ℱ.subspace 2} {p : ReducedDualPair ℱ}
    (hF : HasReducedFunctionalDerivAt ℱ F dF p) (hG : HasReducedFunctionalDerivAt ℱ G dG p) :
    HasReducedFunctionalDerivAt ℱ (fun q ↦ F q * G q) (F p • dG + G p • dF) p := fun δp ↦ by
  have hm := (hF δp).mul (hG δp); simp only [zero_smul, add_zero] at hm
  refine hm.congr_deriv ?_; simp only [reducedPairPairing_def, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, map_add, map_smul, smul_eq_mul]; ring

/-- Functional derivative on `ReducedDualPair ℱ`. -/
def reducedFunctionalDeriv (ℱ : LieFiltration H) (F : ReducedDualPair ℱ → ℝ)
    (p : ReducedDualPair ℱ) : ℱ.subspace 1 × ℱ.subspace 2 := by
  classical exact if h : ∃ dF, HasReducedFunctionalDerivAt ℱ F dF p then h.choose else 0

theorem HasReducedFunctionalDerivAt.reducedFunctionalDeriv_eq {ℱ : LieFiltration H}
    {F : ReducedDualPair ℱ → ℝ} {dF : ℱ.subspace 1 × ℱ.subspace 2} {p : ReducedDualPair ℱ}
    (h : HasReducedFunctionalDerivAt ℱ F dF p) : reducedFunctionalDeriv ℱ F p = dF := by
  classical change (if hex : ∃ Y, HasReducedFunctionalDerivAt ℱ F Y p then hex.choose else 0) = dF
  split_ifs with hex; exacts [hex.choose_spec.unique h, False.elim (hex ⟨dF, h⟩)]

@[simp]
theorem reducedFunctionalDeriv_linearObservable (ℱ : LieFiltration H)
    (A : ℱ.subspace 1 × ℱ.subspace 2) (p : ReducedDualPair ℱ) :
    reducedFunctionalDeriv ℱ (reducedLinearObservable ℱ A) p = A :=
  (hasReducedFunctionalDerivAt_linearObservable ℱ A p).reducedFunctionalDeriv_eq

/-- Closed bracket on linear observables `(A₁, A₂), (B₁, B₂) ∈ 𝔤₁ × 𝔤₂` induced by `C`. -/
def closedPairBracket (ℱ : LieFiltration H) (C : ReducedDualPair ℱ → FiltrationDualSeq ℱ)
    (A B : ℱ.subspace 1 × ℱ.subspace 2) (p : ReducedDualPair ℱ) : ℝ :=
  hierarchyPairing ℱ (C p)
    ⁅FiltrationDirectSum.single ℱ 1 A.1 + FiltrationDirectSum.single ℱ 2 A.2,
      FiltrationDirectSum.single ℱ 1 B.1 + FiltrationDirectSum.single ℱ 2 B.2⁆

theorem closedPairBracket_def (ℱ : LieFiltration H)
    (C : ReducedDualPair ℱ → FiltrationDualSeq ℱ) (A B : ℱ.subspace 1 × ℱ.subspace 2)
    (p : ReducedDualPair ℱ) :
    closedPairBracket ℱ C A B p = hierarchyPairing ℱ (C p)
      ⁅FiltrationDirectSum.single ℱ 1 A.1 + FiltrationDirectSum.single ℱ 2 A.2,
        FiltrationDirectSum.single ℱ 1 B.1 + FiltrationDirectSum.single ℱ 2 B.2⁆ := (rfl)

/-- Closed Poisson-type bracket `{F, G}_C` on `ReducedDualPair ℱ` induced by a closure `C`. -/
def closedPoissonBracket (ℱ : LieFiltration H) (C : ReducedDualPair ℱ → FiltrationDualSeq ℱ)
    (F G : ReducedDualPair ℱ → ℝ) (p : ReducedDualPair ℱ) : ℝ :=
  closedPairBracket ℱ C (reducedFunctionalDeriv ℱ F p) (reducedFunctionalDeriv ℱ G p) p

theorem closedPoissonBracket_def (ℱ : LieFiltration H)
    (C : ReducedDualPair ℱ → FiltrationDualSeq ℱ) (F G : ReducedDualPair ℱ → ℝ)
    (p : ReducedDualPair ℱ) :
    closedPoissonBracket ℱ C F G p =
      closedPairBracket ℱ C (reducedFunctionalDeriv ℱ F p) (reducedFunctionalDeriv ℱ G p) p :=
  (rfl)

theorem closedPoissonBracket_eq_of_hasReducedFunctionalDerivAt {ℱ : LieFiltration H}
    {C : ReducedDualPair ℱ → FiltrationDualSeq ℱ} {F G : ReducedDualPair ℱ → ℝ}
    {dF dG : ℱ.subspace 1 × ℱ.subspace 2} {p : ReducedDualPair ℱ}
    (hF : HasReducedFunctionalDerivAt ℱ F dF p) (hG : HasReducedFunctionalDerivAt ℱ G dG p) :
    closedPoissonBracket ℱ C F G p = closedPairBracket ℱ C dF dG p := by
  rw [closedPoissonBracket_def, hF.reducedFunctionalDeriv_eq, hG.reducedFunctionalDeriv_eq]

theorem closedPoissonBracket_skew (ℱ : LieFiltration H)
    (C : ReducedDualPair ℱ → FiltrationDualSeq ℱ) (F G : ReducedDualPair ℱ → ℝ)
    (p : ReducedDualPair ℱ) :
    closedPoissonBracket ℱ C F G p = -closedPoissonBracket ℱ C G F p := by
  rw [closedPoissonBracket_def, closedPoissonBracket_def, closedPairBracket_def,
    closedPairBracket_def, ← lie_skew, map_neg]

@[simp]
theorem closedPoissonBracket_linearObservable (ℱ : LieFiltration H)
    (C : ReducedDualPair ℱ → FiltrationDualSeq ℱ) (A B : ℱ.subspace 1 × ℱ.subspace 2)
    (p : ReducedDualPair ℱ) :
    closedPoissonBracket ℱ C (reducedLinearObservable ℱ A) (reducedLinearObservable ℱ B) p =
      closedPairBracket ℱ C A B p := by simp [closedPoissonBracket_def]

/-- **Failure of the Jacobi identity for ad-hoc factorized hierarchy closures**: an explicit
quadratic closure `C : P₂ → 𝔊*` on a qubit extending `(p₁, p₂)` produces a nonzero Jacobiator. -/
theorem exists_factorized_closure_violating_jacobi :
    let ℱ := (OperatorFiltration.constTop (EuclideanSpace ℂ (Fin 2))).toLieFiltration
    ∃ (C : ReducedDualPair ℱ → FiltrationDualSeq ℱ) (X Y Z : ℱ.subspace 1 × ℱ.subspace 2)
      (p : ReducedDualPair ℱ),
      (∀ q : ReducedDualPair ℱ, C q 1 = q.1 ∧ C q 2 = q.2) ∧
      p.1 ∈ restrictedPhaseSpace ℱ 1 ∧ p.2 ∈ restrictedPhaseSpace ℱ 2 ∧
      let L := reducedLinearObservable ℱ; let pb := closedPoissonBracket ℱ C
      pb (L X) (pb (L Y) (L Z)) p + pb (L Y) (pb (L Z) (L X)) p +
        pb (L Z) (pb (L X) (L Y)) p ≠ 0 := by
  intro ℱ
  let ρ_z : HermitianTraceClass QubitSpace := (1 / 2 : ℝ) •
    (HermitianTraceClass.rankOneSelf qubitE0 - HermitianTraceClass.rankOneSelf qubitE1)
  let ρ_x : HermitianTraceClass QubitSpace := (1 / 4 : ℝ) •
    (HermitianTraceClass.rankOneSelf (qubitE0 + qubitE1) -
      HermitianTraceClass.rankOneSelf (qubitE0 - qubitE1))
  let sx : ℱ.subspace 2 := ⟨pauliX, by simp [ℱ]⟩
  let sy : ℱ.subspace 2 := ⟨pauliY, by simp [ℱ]⟩
  let sz : ℱ.subspace 2 := ⟨pauliZ, by simp [ℱ]⟩
  let C : ReducedDualPair ℱ → FiltrationDualSeq ℱ := fun q i ↦
    if h1 : i = 1 then h1 ▸ q.1 else if h2 : i = 2 then h2 ▸ q.2 else if h3 : i = 3 then
      h3 ▸ ((q.2 sy) ^ 2 • levelDualMap ℱ 3 ρ_z + (q.2 sz) ^ 2 • levelDualMap ℱ 3 ρ_x)
    else 0
  have hC3 : ∀ q (A : ℱ.subspace 3),
      C q 3 A = (q.2 sy) ^ 2 * tracePairing ρ_z A.1 + (q.2 sz) ^ 2 * tracePairing ρ_x A.1 := by
    intro q A; simp [C, show (3 : ℕ+) ≠ 1 by decide, show (3 : ℕ+) ≠ 2 by decide]
  have hρz_x : tracePairing ρ_z pauliX = 0 := by
    simp [ρ_z, pauliX_e0, pauliX_e1, inner_qubitE0_qubitE1, inner_qubitE1_qubitE0]
  have hρz_y : tracePairing ρ_z pauliY = 0 := by
    simp [ρ_z, pauliY_e0, pauliY_e1, inner_qubitE0_qubitE1, inner_qubitE1_qubitE0]
  have hρz_z : tracePairing ρ_z pauliZ = 1 := by
    simp [ρ_z, pauliZ_e0, pauliZ_e1, qubitE0_norm, qubitE1_norm]; norm_num
  have hρx_x : tracePairing ρ_x pauliX = 1 := by
    simp [ρ_x, pauliX_e0, pauliX_e1, qubitE0_norm, qubitE1_norm,
      inner_qubitE0_qubitE1, inner_qubitE1_qubitE0]; norm_num
  have hρx_y : tracePairing ρ_x pauliY = 0 := by
    simp [ρ_x, pauliY_e0, pauliY_e1,
      qubitE0_norm, qubitE1_norm, inner_qubitE0_qubitE1, inner_qubitE1_qubitE0]
  have hρx_z : tracePairing ρ_x pauliZ = 0 := by
    simp [ρ_x, pauliZ_e0, pauliZ_e1,
      inner_qubitE0_qubitE1, inner_qubitE1_qubitE0]
  let u : QubitSpace := qubitE0 + (1 + Complex.I) • qubitE1
  let ρ_u : HermitianTraceClass QubitSpace := HermitianTraceClass.rankOneSelf u
  let p : ReducedDualPair ℱ := (levelDualMap ℱ 1 ρ_u, levelDualMap ℱ 2 ρ_u)
  let X : ℱ.subspace 1 × ℱ.subspace 2 := (0, sx)
  let Y : ℱ.subspace 1 × ℱ.subspace 2 := (0, sy)
  let Z : ℱ.subspace 1 × ℱ.subspace 2 := (0, sz)
  have hpb_22 : ∀ (q : ReducedDualPair ℱ) (A B : ℱ.subspace 2),
      closedPairBracket ℱ C (0, A) (0, B) q =
        C q (shiftIndex 2 2) ⟨⁅A.1, B.1⁆, by simp [ℱ]⟩ := fun q A B ↦ by
    simp only [closedPairBracket_def, map_zero, zero_add, FiltrationDirectSum.single_lie_single,
      hierarchyPairing_single]
  have hs22 : shiftIndex (2 : ℕ+) 2 = 3 := PNat.eq (by simp)
  have hXY : ∀ q, closedPoissonBracket ℱ C (reducedLinearObservable ℱ X)
      (reducedLinearObservable ℱ Y) q = 2 * (q.2 sy) ^ 2 := fun q ↦ by
    rw [closedPoissonBracket_linearObservable, hpb_22, hs22]
    have hbr : (⟨⁅pauliX, pauliY⁆, by simp [ℱ]⟩ : ℱ.subspace 3) =
        (2 : ℝ) • ⟨pauliZ, by simp [ℱ]⟩ := Subtype.ext pauliX_lie_pauliY
    rw [show sx.1 = pauliX from rfl, show sy.1 = pauliY from rfl, hbr, map_smul, smul_eq_mul,
      hC3, hρz_z, hρx_z]; ring
  have hYZ : ∀ q, closedPoissonBracket ℱ C (reducedLinearObservable ℱ Y)
      (reducedLinearObservable ℱ Z) q = 2 * (q.2 sz) ^ 2 := fun q ↦ by
    rw [closedPoissonBracket_linearObservable, hpb_22, hs22]
    have hbr : (⟨⁅pauliY, pauliZ⁆, by simp [ℱ]⟩ : ℱ.subspace 3) =
        (2 : ℝ) • ⟨pauliX, by simp [ℱ]⟩ := Subtype.ext pauliY_lie_pauliZ
    rw [show sy.1 = pauliY from rfl, show sz.1 = pauliZ from rfl, hbr, map_smul, smul_eq_mul,
      hC3, hρz_x, hρx_x]; ring
  have hZX : ∀ q, closedPoissonBracket ℱ C (reducedLinearObservable ℱ Z)
      (reducedLinearObservable ℱ X) q = 0 := fun q ↦ by
    rw [closedPoissonBracket_linearObservable, hpb_22, hs22]
    have hbr : (⟨⁅pauliZ, pauliX⁆, by simp [ℱ]⟩ : ℱ.subspace 3) =
        (2 : ℝ) • ⟨pauliY, by simp [ℱ]⟩ := Subtype.ext pauliZ_lie_pauliX
    rw [show sz.1 = pauliZ from rfl, show sx.1 = pauliX from rfl, hbr, map_smul, smul_eq_mul,
      hC3, hρz_y, hρx_y]; ring
  have hfun_sq : ∀ (A : ℱ.subspace 2) (q : ReducedDualPair ℱ),
      HasReducedFunctionalDerivAt ℱ (fun r ↦ 2 * (r.2 A) ^ 2) (0, (4 * q.2 A) • A) q := by
    intro A q; have hdA := hasReducedFunctionalDerivAt_linearObservable ℱ (0, A) q
    refine Eq.mp ?_ ((hdA.mul hdA).const_smul 2)
    congr 1
    · funext r; simp [reducedLinearObservable_apply, reducedPairPairing_def, sq]
    · ext1
      · simp
      · rw [Prod.smul_snd, Prod.snd_add, Prod.smul_snd, ← two_smul ℝ, smul_smul, smul_smul,
          reducedLinearObservable_apply, reducedPairPairing_def, map_zero, zero_add]
        congr 1; ring
  have hpy : p.2 sy = 2 := by
    simp [p, ρ_u, sy, u, pauliY_e0, pauliY_e1,
      qubitE0_norm, qubitE1_norm, inner_qubitE0_qubitE1,
      inner_qubitE1_qubitE0]; norm_num
  have hpz : p.2 sz = -1 := by
    simp [p, ρ_u, sz, u, pauliZ_e0, pauliZ_e1,
      qubitE0_norm, qubitE1_norm, inner_qubitE0_qubitE1,
      inner_qubitE1_qubitE0]
  refine ⟨C, X, Y, Z, p, fun q ↦ ⟨by simp [C], by simp [C]⟩,
    mem_restrictedPhaseSpace_iff.2 ⟨ρ_u, rankOneSelf_mem_phaseSpaceCone u, rfl⟩,
    mem_restrictedPhaseSpace_iff.2 ⟨ρ_u, rankOneSelf_mem_phaseSpaceCone u, rfl⟩, ?_⟩
  intro L pb
  have ht1 : pb (L X) (pb (L Y) (L Z)) p = 0 := by
    rw [show pb (L Y) (L Z) = fun r ↦ 2 * (r.2 sz) ^ 2 from funext hYZ]
    dsimp only [pb, L]
    rw [closedPoissonBracket_eq_of_hasReducedFunctionalDerivAt
        (hasReducedFunctionalDerivAt_linearObservable ℱ X p) (hfun_sq sz p), hpb_22, hs22]
    have hbr : (⟨⁅pauliX, (4 * p.2 sz) • pauliZ⁆, by simp [ℱ]⟩ : ℱ.subspace 3) =
        ((-8 * p.2 sz) : ℝ) • ⟨pauliY, by simp [ℱ]⟩ := by
      apply Subtype.ext
      change ⁅pauliX, (4 * p.2 sz) • pauliZ⁆ = ((-8 * p.2 sz) : ℝ) • pauliY
      rw [lie_smul, ← lie_skew pauliX pauliZ, pauliZ_lie_pauliX, smul_neg, smul_smul, ← neg_smul]
      congr 1; ring
    rw [show sx.1 = pauliX from rfl, show ((4 * p.2 sz) • sz).1 = (4 * p.2 sz) • pauliZ from rfl,
      hbr, map_smul, smul_eq_mul, hC3, hρz_y, hρx_y]; ring
  have ht2 : pb (L Y) (pb (L Z) (L X)) p = 0 := by
    rw [show pb (L Z) (L X) = fun _ ↦ (0 : ℝ) from funext hZX]
    dsimp only [pb, L]
    rw [closedPoissonBracket_eq_of_hasReducedFunctionalDerivAt
        (hasReducedFunctionalDerivAt_linearObservable ℱ Y p)
        (hasReducedFunctionalDerivAt_const ℱ 0 p)]
    simp [closedPairBracket_def]
  have ht3 : pb (L Z) (pb (L X) (L Y)) p = -16 := by
    rw [show pb (L X) (L Y) = fun r ↦ 2 * (r.2 sy) ^ 2 from funext hXY]
    dsimp only [pb, L]
    rw [closedPoissonBracket_eq_of_hasReducedFunctionalDerivAt
        (hasReducedFunctionalDerivAt_linearObservable ℱ Z p) (hfun_sq sy p), hpb_22, hs22]
    have hbr : (⟨⁅pauliZ, (4 * p.2 sy) • pauliY⁆, by simp [ℱ]⟩ : ℱ.subspace 3) =
        ((-8 * p.2 sy) : ℝ) • ⟨pauliX, by simp [ℱ]⟩ := by
      apply Subtype.ext
      change ⁅pauliZ, (4 * p.2 sy) • pauliY⁆ = ((-8 * p.2 sy) : ℝ) • pauliX
      rw [lie_smul, ← lie_skew pauliZ pauliY, pauliY_lie_pauliZ, smul_neg, smul_smul, ← neg_smul]
      congr 1; ring
    rw [show sz.1 = pauliZ from rfl, show ((4 * p.2 sy) • sy).1 = (4 * p.2 sy) • pauliY from rfl,
      hbr, map_smul, smul_eq_mul, hC3, hρz_x, hρx_x, hpy, hpz]; norm_num
  rw [ht1, ht2, ht3]; norm_num

end TruncationsAndClosures

/-! ### 2. Lie-Poisson Pushforward Flow Theorem -/

section LiePoissonPushforward

section AbstractLiePoisson

variable {𝔤_P : Type v} [LieRing 𝔤_P] [LieAlgebra ℝ 𝔤_P]

/-- Linear observable `ν ↦ ν Y` on `Module.Dual ℝ 𝔤_P`. -/
def lieLinearObservable (Y : 𝔤_P) : Module.Dual ℝ 𝔤_P → ℝ := fun ν ↦ ν Y

theorem lieLinearObservable_def (Y : 𝔤_P) (ν : Module.Dual ℝ 𝔤_P) :
    lieLinearObservable Y ν = ν Y := (rfl)

@[simp, grind =]
theorem lieLinearObservable_apply (Y : 𝔤_P) (ν : Module.Dual ℝ 𝔤_P) :
    lieLinearObservable Y ν = ν Y := (rfl)

/-- Directional functional derivative `δf / δν = df ∈ 𝔤_P` of `f : Module.Dual ℝ 𝔤_P → ℝ`. -/
def HasLieFunctionalDerivAt (f : Module.Dual ℝ 𝔤_P → ℝ) (df : 𝔤_P)
    (ν : Module.Dual ℝ 𝔤_P) : Prop :=
  ∀ δν : Module.Dual ℝ 𝔤_P, HasDerivAt (fun ε : ℝ ↦ f (ν + ε • δν)) (δν df) 0

theorem HasLieFunctionalDerivAt.unique {f : Module.Dual ℝ 𝔤_P → ℝ} {df₁ df₂ : 𝔤_P}
    {ν : Module.Dual ℝ 𝔤_P} (h₁ : HasLieFunctionalDerivAt f df₁ ν)
    (h₂ : HasLieFunctionalDerivAt f df₂ ν) : df₁ = df₂ := by
  rw [← sub_eq_zero, ← Module.eval_apply_eq_zero_iff (K := ℝ) (V := 𝔤_P)]
  ext δν; rw [Module.Dual.eval_apply, map_sub, LinearMap.zero_apply, sub_eq_zero]
  exact (h₁ δν).unique (h₂ δν)

theorem hasLieFunctionalDerivAt_linearObservable (Y : 𝔤_P) (ν : Module.Dual ℝ 𝔤_P) :
    HasLieFunctionalDerivAt (lieLinearObservable Y) Y ν := fun δν ↦ by
  rw [show (fun ε : ℝ ↦ lieLinearObservable Y (ν + ε • δν)) = fun ε : ℝ ↦ ν Y + ε * δν Y by
    funext ε; simp only [lieLinearObservable_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]]
  simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (δν Y)).const_add (ν Y)

theorem HasLieFunctionalDerivAt.add {f g : Module.Dual ℝ 𝔤_P → ℝ} {df dg : 𝔤_P}
    {ν : Module.Dual ℝ 𝔤_P} (hf : HasLieFunctionalDerivAt f df ν)
    (hg : HasLieFunctionalDerivAt g dg ν) :
    HasLieFunctionalDerivAt (fun η ↦ f η + g η) (df + dg) ν := fun δν ↦
  map_add δν df dg ▸ (hf δν).add (hg δν)

theorem HasLieFunctionalDerivAt.const_smul (c : ℝ) {f : Module.Dual ℝ 𝔤_P → ℝ} {df : 𝔤_P}
    {ν : Module.Dual ℝ 𝔤_P} (hf : HasLieFunctionalDerivAt f df ν) :
    HasLieFunctionalDerivAt (fun η ↦ c * f η) (c • df) ν := fun δν ↦ by
  rw [map_smul, smul_eq_mul]; exact (hf δν).const_mul c

theorem HasLieFunctionalDerivAt.mul {f g : Module.Dual ℝ 𝔤_P → ℝ} {df dg : 𝔤_P}
    {ν : Module.Dual ℝ 𝔤_P} (hf : HasLieFunctionalDerivAt f df ν)
    (hg : HasLieFunctionalDerivAt g dg ν) :
    HasLieFunctionalDerivAt (fun η ↦ f η * g η) (f ν • dg + g ν • df) ν := fun δν ↦ by
  have hm := (hf δν).mul (hg δν); simp only [zero_smul, add_zero] at hm
  refine hm.congr_deriv ?_; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Functional derivative `δf / δν ∈ 𝔤_P` on `Module.Dual ℝ 𝔤_P`. -/
def lieFunctionalDeriv (f : Module.Dual ℝ 𝔤_P → ℝ) (ν : Module.Dual ℝ 𝔤_P) : 𝔤_P := by
  classical exact if h : ∃ df, HasLieFunctionalDerivAt f df ν then h.choose else 0

theorem HasLieFunctionalDerivAt.lieFunctionalDeriv_eq {f : Module.Dual ℝ 𝔤_P → ℝ} {df : 𝔤_P}
    {ν : Module.Dual ℝ 𝔤_P} (h : HasLieFunctionalDerivAt f df ν) :
    lieFunctionalDeriv f ν = df := by
  classical change (if hex : ∃ Y, HasLieFunctionalDerivAt f Y ν then hex.choose else 0) = df
  split_ifs with hex; exacts [hex.choose_spec.unique h, False.elim (hex ⟨df, h⟩)]

@[simp]
theorem lieFunctionalDeriv_linearObservable (Y : 𝔤_P) (ν : Module.Dual ℝ 𝔤_P) :
    lieFunctionalDeriv (lieLinearObservable Y) ν = Y :=
  (hasLieFunctionalDerivAt_linearObservable Y ν).lieFunctionalDeriv_eq

/-- Canonical Lie-Poisson bracket `{f, g}_{P*}(ν) = ν ⁅δf/δν, δg/δν⁆` on `Module.Dual ℝ 𝔤_P`. -/
def liePoissonBracket (f g : Module.Dual ℝ 𝔤_P → ℝ) (ν : Module.Dual ℝ 𝔤_P) : ℝ :=
  ν ⁅lieFunctionalDeriv f ν, lieFunctionalDeriv g ν⁆

theorem liePoissonBracket_def (f g : Module.Dual ℝ 𝔤_P → ℝ) (ν : Module.Dual ℝ 𝔤_P) :
    liePoissonBracket f g ν = ν ⁅lieFunctionalDeriv f ν, lieFunctionalDeriv g ν⁆ := (rfl)

theorem liePoissonBracket_eq_of_hasLieFunctionalDerivAt {f g : Module.Dual ℝ 𝔤_P → ℝ}
    {df dg : 𝔤_P} {ν : Module.Dual ℝ 𝔤_P} (hf : HasLieFunctionalDerivAt f df ν)
    (hg : HasLieFunctionalDerivAt g dg ν) : liePoissonBracket f g ν = ν ⁅df, dg⁆ := by
  rw [liePoissonBracket_def, hf.lieFunctionalDeriv_eq, hg.lieFunctionalDeriv_eq]

theorem liePoissonBracket_skew (f g : Module.Dual ℝ 𝔤_P → ℝ) (ν : Module.Dual ℝ 𝔤_P) :
    liePoissonBracket f g ν = -liePoissonBracket g f ν := by
  rw [liePoissonBracket_def, liePoissonBracket_def, ← lie_skew, map_neg]

theorem liePoissonBracket_mul_left {f g k : Module.Dual ℝ 𝔤_P → ℝ} {df dg dk : 𝔤_P}
    {ν : Module.Dual ℝ 𝔤_P} (hf : HasLieFunctionalDerivAt f df ν)
    (hg : HasLieFunctionalDerivAt g dg ν) (hk : HasLieFunctionalDerivAt k dk ν) :
    liePoissonBracket (fun η ↦ f η * g η) k ν =
      f ν * liePoissonBracket g k ν + liePoissonBracket f k ν * g ν := by
  rw [liePoissonBracket_eq_of_hasLieFunctionalDerivAt (hf.mul hg) hk,
    liePoissonBracket_eq_of_hasLieFunctionalDerivAt hg hk,
    liePoissonBracket_eq_of_hasLieFunctionalDerivAt hf hk,
    add_lie, smul_lie, smul_lie, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_comm (g ν)]

@[simp]
theorem liePoissonBracket_linearObservable (X Y : 𝔤_P) :
    liePoissonBracket (lieLinearObservable X) (lieLinearObservable Y) =
      lieLinearObservable ⁅X, Y⁆ := by funext ν; simp [liePoissonBracket_def]

theorem liePoissonBracket_jacobi_linearObservable (X Y Z : 𝔤_P) (ν : Module.Dual ℝ 𝔤_P) :
    let L := lieLinearObservable (𝔤_P := 𝔤_P); let pb := liePoissonBracket (𝔤_P := 𝔤_P)
    pb (L X) (pb (L Y) (L Z)) ν + pb (L Y) (pb (L Z) (L X)) ν +
      pb (L Z) (pb (L X) (L Y)) ν = 0 := by
  simp only [liePoissonBracket_linearObservable, lieLinearObservable_apply, ← map_add,
    lie_jacobi, map_zero]

end AbstractLiePoisson

section Pushforward

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {𝔤_P : Type v} [LieRing 𝔤_P] [LieAlgebra ℝ 𝔤_P]

/-- Dual pushforward `π* : Module.Dual ℝ 𝔤_P →ₗ[ℝ] FiltrationDualSeq ℱ` associated with a Lie
algebra homomorphism `π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P`. -/
def filtrationLieDualPushforward (ℱ : LieFiltration H) (π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P) :
    Module.Dual ℝ 𝔤_P →ₗ[ℝ] FiltrationDualSeq ℱ :=
  (directSumDualEquivPi ℱ).toLinearMap.comp π.toLinearMap.dualMap

@[simp, grind =]
theorem filtrationLieDualPushforward_apply (ℱ : LieFiltration H)
    (π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P) (ν : Module.Dual ℝ 𝔤_P) (i : ℕ+)
    (A : ℱ.subspace i) :
    filtrationLieDualPushforward ℱ π ν i A = ν (π (FiltrationDirectSum.single ℱ i A)) := by
  rw [filtrationLieDualPushforward, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    directSumDualEquivPi_apply, LinearMap.dualMap_apply, LieHom.coe_toLinearMap]

@[simp, grind =]
theorem hierarchyPairing_filtrationLieDualPushforward (ℱ : LieFiltration H)
    (π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P) (ν : Module.Dual ℝ 𝔤_P)
    (X : FiltrationDirectSum ℱ) :
    hierarchyPairing ℱ (filtrationLieDualPushforward ℱ π ν) X = ν (π X) := by
  rw [hierarchyPairing_eq_sum_support]; simp_rw [filtrationLieDualPushforward_apply, ← map_sum]
  rw [FiltrationDirectSum.sum_support_single]

theorem hasLieFunctionalDerivAt_linearObservable_comp_pushforward (ℱ : LieFiltration H)
    (π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P) (X : FiltrationDirectSum ℱ) (ν : Module.Dual ℝ 𝔤_P) :
    HasLieFunctionalDerivAt (hierarchyLinearObservable ℱ X ∘ filtrationLieDualPushforward ℱ π)
      (π X) ν := by
  rw [show hierarchyLinearObservable ℱ X ∘ filtrationLieDualPushforward ℱ π =
    lieLinearObservable (π X) by funext η; simp]
  exact hasLieFunctionalDerivAt_linearObservable (π X) ν

/-- `filtrationLieDualPushforward ℱ π` is an exact Poisson map from `Module.Dual ℝ 𝔤_P` to
`FiltrationDualSeq ℱ`. -/
theorem filtrationLieDualPushforward_poissonBracket {ℱ : LieFiltration H}
    (π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P) {F G : FiltrationDualSeq ℱ → ℝ}
    {dF dG : FiltrationDirectSum ℱ} {ν : Module.Dual ℝ 𝔤_P}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF (filtrationLieDualPushforward ℱ π ν))
    (hG : HasHierarchyFunctionalDerivAt ℱ G dG (filtrationLieDualPushforward ℱ π ν))
    (hF_pull : HasLieFunctionalDerivAt (F ∘ filtrationLieDualPushforward ℱ π) (π dF) ν)
    (hG_pull : HasLieFunctionalDerivAt (G ∘ filtrationLieDualPushforward ℱ π) (π dG) ν) :
    liePoissonBracket (F ∘ filtrationLieDualPushforward ℱ π)
        (G ∘ filtrationLieDualPushforward ℱ π) ν =
      hierarchyPoissonBracket ℱ F G (filtrationLieDualPushforward ℱ π ν) := by
  rw [liePoissonBracket_eq_of_hasLieFunctionalDerivAt hF_pull hG_pull,
    hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt hF hG,
    hierarchyPairing_filtrationLieDualPushforward, LieHom.map_lie]

theorem filtrationLieDualPushforward_poissonBracket_linearObservable (ℱ : LieFiltration H)
    (π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P) (X Y : FiltrationDirectSum ℱ)
    (ν : Module.Dual ℝ 𝔤_P) :
    liePoissonBracket (hierarchyLinearObservable ℱ X ∘ filtrationLieDualPushforward ℱ π)
        (hierarchyLinearObservable ℱ Y ∘ filtrationLieDualPushforward ℱ π) ν =
      hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ X)
        (hierarchyLinearObservable ℱ Y) (filtrationLieDualPushforward ℱ π ν) :=
  filtrationLieDualPushforward_poissonBracket π
    (hasHierarchyFunctionalDerivAt_linearObservable ℱ X _)
    (hasHierarchyFunctionalDerivAt_linearObservable ℱ Y _)
    (hasLieFunctionalDerivAt_linearObservable_comp_pushforward ℱ π X ν)
    (hasLieFunctionalDerivAt_linearObservable_comp_pushforward ℱ π Y ν)

/-- **Lie-Poisson pushforward of Hamiltonian flows**: if `ν : ℝ → Module.Dual ℝ 𝔤_P` solves the
reduced Lie-Poisson Hamiltonian flow of `π H_seq` at `t`, then `μ(s) := π* (ν s)` solves the full
hierarchy Hamiltonian flow of `H_seq` on `FiltrationDualSeq ℱ` at `t`. -/
theorem liePoisson_pushforward_flow (ℱ : LieFiltration H) (π : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ 𝔤_P)
    (H_seq : FiltrationDirectSum ℱ) (ν : ℝ → Module.Dual ℝ 𝔤_P) (t : ℝ)
    (hflow : ∀ Y : 𝔤_P, HasDerivAt (fun s ↦ ν s Y) (ν t ⁅Y, π H_seq⁆) t) :
    let μ : ℝ → FiltrationDualSeq ℱ := fun s ↦ filtrationLieDualPushforward ℱ π (ν s)
    ∀ X : FiltrationDirectSum ℱ,
      HasDerivAt (fun s ↦ hierarchyLinearObservable ℱ X (μ s))
        (hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ X)
          (hierarchyLinearObservable ℱ H_seq) (μ t)) t := by
  intro μ X
  have hfun : (fun s ↦ hierarchyLinearObservable ℱ X (μ s)) = fun s ↦ ν s (π X) := by
    funext s; simp [μ]
  rw [hfun, hierarchyPoissonBracket_linearObservable, hierarchyLinearObservable_apply]
  have hrhs : hierarchyPairing ℱ (μ t) ⁅X, H_seq⁆ = ν t ⁅π X, π H_seq⁆ := by simp [μ]
  rw [hrhs]; exact hflow (π X)

end Pushforward

end LiePoissonPushforward

/-! ### 3. Lie-Ideal Quotient Hierarchy Reduction `P_ℐ ⊂ 𝔇` -/

section IdealQuotientReduction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every star-invariant left `Ideal (H →L[ℂ] H)` is automatically two-sided. -/
theorem isTwoSided_of_star_mem (J : Ideal (H →L[ℂ] H)) (hstar : ∀ T ∈ J, star T ∈ J) :
    J.IsTwoSided where
  mul_mem_of_left {a} b ha := by
    have heq : a * b = star (star b * star a) := by simp
    rw [heq]; exact hstar _ (J.mul_mem_left (star b) (hstar a ha))

omit [CompleteSpace H] in
private theorem smul_clm_mem_ideal (J : Ideal (H →L[ℂ] H)) (c : ℂ) {T : H →L[ℂ] H}
    (hT : T ∈ J) : c • T ∈ J := by
  rw [show c • T = (c • (1 : H →L[ℂ] H)) * T by ext x; simp]
  exact J.mul_mem_left _ hT

/-- Every star-invariant two-sided ideal `J : Ideal (H →L[ℂ] H)` induces a Lie ideal
`{ A : HermitianOp H | A.op ∈ J }` of `HermitianOp H`. -/
def lieIdealOfStarTwoSidedIdeal (J : Ideal (H →L[ℂ] H)) (hstar : ∀ T ∈ J, star T ∈ J) :
    LieIdeal ℝ (HermitianOp H) where
  carrier := { A : HermitianOp H | A.op ∈ J }
  zero_mem' := J.zero_mem
  add_mem' ha hb := J.add_mem ha hb
  smul_mem' r A hA := by
    change (r • A).op ∈ J
    rw [HermitianOp.op_smul, ← algebraMap_smul ℂ r A.op, Complex.coe_algebraMap]
    exact smul_clm_mem_ideal J (r : ℂ) hA
  lie_mem {B A} hA := by
    change ⁅B, A⁆.op ∈ J; rw [HermitianOp.op_lie]
    have h2 : A.op * B.op ∈ J := (isTwoSided_of_star_mem J hstar).mul_mem_of_left B.op hA
    exact smul_clm_mem_ideal J (-Complex.I) (J.sub_mem (J.mul_mem_left B.op hA) h2)

@[simp, grind =]
theorem mem_lieIdealOfStarTwoSidedIdeal (J : Ideal (H →L[ℂ] H)) (hstar : ∀ T ∈ J, star T ∈ J)
    {A : HermitianOp H} : A ∈ lieIdealOfStarTwoSidedIdeal J hstar ↔ A.op ∈ J := Iff.rfl

/-- Direct-sum Lie ideal `⨁_i (𝔤_i ∩ ℐ)` inside `FiltrationDirectSum ℱ`. -/
def directSumLieIdeal (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H)) :
    LieIdeal ℝ (FiltrationDirectSum ℱ) where
  carrier := { X : FiltrationDirectSum ℱ | ∀ i : ℕ+, (X.component i : HermitianOp H) ∈ ℐ }
  zero_mem' _ := by simp [ℐ.zero_mem]
  add_mem' hx hy i := by simp only [FiltrationDirectSum.component_add, Submodule.coe_add]
                         exact ℐ.add_mem (hx i) (hy i)
  smul_mem' r X hX i := by simp only [FiltrationDirectSum.component_smul, Submodule.coe_smul]
                           exact ℐ.smul_mem r (hX i)
  lie_mem {X Y} hY k := by
    rw [FiltrationDirectSum.coe_component_lie]
    refine ℐ.sum_mem fun n _ ↦ ℐ.sum_mem fun m _ ↦ ?_
    split_ifs; exacts [ℐ.lie_mem (hY m), ℐ.zero_mem]

@[simp, grind =]
theorem mem_directSumLieIdeal_iff (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    {X : FiltrationDirectSum ℱ} :
    X ∈ directSumLieIdeal ℱ ℐ ↔ ∀ i : ℕ+, (X.component i : HermitianOp H) ∈ ℐ := Iff.rfl

/-- Quotient filtration subspace `(ℱ.subspace i).map ℐ.mkQ.toLinearMap` in `HermitianOp H ⧸ ℐ`,
modeling `𝔤_i / (𝔤_i ∩ ℐ)`. -/
def quotientFiltrationSubspace (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H)) (i : ℕ+) :
    Submodule ℝ (HermitianOp H ⧸ ℐ) :=
  (ℱ.subspace i).map ℐ.mkQ.toLinearMap

theorem quotientFiltrationSubspace_def (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    (i : ℕ+) : quotientFiltrationSubspace ℱ ℐ i = (ℱ.subspace i).map ℐ.mkQ.toLinearMap := (rfl)

theorem quotientFiltrationSubspace_mono (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    {i j : ℕ+} (hij : i ≤ j) :
    quotientFiltrationSubspace ℱ ℐ i ≤ quotientFiltrationSubspace ℱ ℐ j :=
  Submodule.map_mono (ℱ.mono hij)

theorem quotientFiltrationSubspace_lie_mem (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    {n m : ℕ+} {qA qB : HermitianOp H ⧸ ℐ} (hqA : qA ∈ quotientFiltrationSubspace ℱ ℐ n)
    (hqB : qB ∈ quotientFiltrationSubspace ℱ ℐ m) :
    ⁅qA, qB⁆ ∈ quotientFiltrationSubspace ℱ ℐ (shiftIndex n m) := by
  rcases Submodule.mem_map.1 hqA with ⟨A, hA, rfl⟩
  rcases Submodule.mem_map.1 hqB with ⟨B, hB, rfl⟩
  change ⁅ℐ.mkQ A, ℐ.mkQ B⁆ ∈ _; rw [← LieHom.map_lie]
  exact Submodule.mem_map.2 ⟨⁅A, B⁆, ℱ.lie_mem hA hB, rfl⟩

/-- Canonical linear isomorphism `𝔤_i / (𝔤_i ∩ ℐ) ≃ₗ[ℝ] quotientFiltrationSubspace ℱ ℐ i`. -/
def quotientFiltrationLevelEquiv (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    (i : ℕ+) :
    (ℱ.subspace i ⧸ ℐ.toSubmodule.comap (ℱ.subspace i).subtype) ≃ₗ[ℝ]
      quotientFiltrationSubspace ℱ ℐ i :=
  let f : ℱ.subspace i →ₗ[ℝ] HermitianOp H ⧸ ℐ := ℐ.mkQ.toLinearMap.comp (ℱ.subspace i).subtype
  (Submodule.quotEquivOfEq _ _ (by ext A; simp [f])).symm.trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (by ext q; simp [f,
      quotientFiltrationSubspace_def])))

/-- Quotient Lie algebra homomorphism `(𝔊 ⧸ directSumLieIdeal ℱ ℐ) →ₗ⁅ℝ⁆ (𝔤 ⧸ ℐ)` compatible
with `filtrationSumHom ℱ`. -/
def quotientSumHom (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H)) :
    (FiltrationDirectSum ℱ ⧸ directSumLieIdeal ℱ ℐ) →ₗ⁅ℝ⁆ (HermitianOp H ⧸ ℐ) :=
  have hker : (directSumLieIdeal ℱ ℐ).toSubmodule ≤
      LinearMap.ker (ℐ.mkQ.comp (filtrationSumHom ℱ)).toLinearMap := by
    intro X hX; rw [LinearMap.mem_ker, LieHom.coe_toLinearMap, LieHom.comp_apply,
      LieIdeal.mkQ_eq_zero, filtrationSumHom_eq_sum_support]
    exact ℐ.sum_mem fun i _ ↦ (mem_directSumLieIdeal_iff ℱ ℐ).1 hX i
  { toLinearMap := (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ
        (ℐ.mkQ.comp (filtrationSumHom ℱ)).toLinearMap hker
    map_lie' := fun {x y} ↦ by
      induction x using Submodule.Quotient.induction_on with | _ X =>
      induction y using Submodule.Quotient.induction_on with | _ Y =>
      change (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ hker
          ⁅LieSubmodule.Quotient.mk X, LieSubmodule.Quotient.mk Y⁆ =
        ⁅(directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ hker (LieSubmodule.Quotient.mk X),
          (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ hker (LieSubmodule.Quotient.mk Y)⁆
      rw [← LieSubmodule.Quotient.mk_bracket]
      change (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ hker (Submodule.Quotient.mk ⁅X, Y⁆) =
        ⁅(directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ hker (Submodule.Quotient.mk X),
          (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ hker (Submodule.Quotient.mk Y)⁆
      simp only [Submodule.liftQ_apply, LieHom.coe_toLinearMap, LieHom.comp_apply, LieHom.map_lie] }

@[simp, grind =]
theorem quotientSumHom_mk (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    (X : FiltrationDirectSum ℱ) :
    quotientSumHom ℱ ℐ (Submodule.Quotient.mk X) = ℐ.mkQ (filtrationSumHom ℱ X) := by
  change (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ _ (Submodule.Quotient.mk X) = _
  rw [Submodule.liftQ_apply]; rfl

theorem quotientSumHom_mkQ (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    (X : FiltrationDirectSum ℱ) :
    quotientSumHom ℱ ℐ ((directSumLieIdeal ℱ ℐ).mkQ X) = ℐ.mkQ (filtrationSumHom ℱ X) := by
  rw [LieIdeal.mkQ_apply, quotientSumHom_mk]

/-- Annihilator subspace `{ μ : 𝔊* | ∀ i (A : 𝔤_i), A ∈ ℐ → μ i A = 0 }` of sequences annihilating
`𝔤_i ∩ ℐ` at every filtration level. -/
def idealAnnihilatorSubspace (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H)) :
    Submodule ℝ (FiltrationDualSeq ℱ) where
  carrier := { μ | ∀ (i : ℕ+) (A : ℱ.subspace i), A.1 ∈ ℐ → μ i A = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' hμ hν i A hA := by simp [hμ i A hA, hν i A hA]
  smul_mem' r μ hμ i A hA := by simp [hμ i A hA]

@[simp, grind =]
theorem mem_idealAnnihilatorSubspace_iff (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    {μ : FiltrationDualSeq ℱ} :
    μ ∈ idealAnnihilatorSubspace ℱ ℐ ↔ ∀ (i : ℕ+) (A : ℱ.subspace i), A.1 ∈ ℐ → μ i A = 0 :=
  Iff.rfl

/-- Ideal-annihilator reduced phase space `P_ℐ := 𝔇 ∩ idealAnnihilatorSubspace ℱ ℐ ⊂ 𝔇`. -/
def idealAnnihilatorPhaseSpace (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H)) :
    Set (FiltrationDualSeq ℱ) :=
  hierarchyPhaseSpace ℱ ∩ (idealAnnihilatorSubspace ℱ ℐ : Set (FiltrationDualSeq ℱ))

@[simp, grind =]
theorem mem_idealAnnihilatorPhaseSpace_iff (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    {μ : FiltrationDualSeq ℱ} :
    μ ∈ idealAnnihilatorPhaseSpace ℱ ℐ ↔
      μ ∈ hierarchyPhaseSpace ℱ ∧ μ ∈ idealAnnihilatorSubspace ℱ ℐ := Iff.rfl

theorem idealAnnihilatorPhaseSpace_subset_hierarchyPhaseSpace (ℱ : LieFiltration H)
    (ℐ : LieIdeal ℝ (HermitianOp H)) :
    idealAnnihilatorPhaseSpace ℱ ℐ ⊆ hierarchyPhaseSpace ℱ := Set.inter_subset_left

/-- Canonical `ℝ`-linear equivalence `(𝔊 ⧸ directSumLieIdeal ℱ ℐ)* ≃ₗ[ℝ]
idealAnnihilatorSubspace ℱ ℐ`. -/
def idealAnnihilatorEquivQuotientDual (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H)) :
    Module.Dual ℝ (FiltrationDirectSum ℱ ⧸ directSumLieIdeal ℱ ℐ) ≃ₗ[ℝ]
      idealAnnihilatorSubspace ℱ ℐ where
  toFun φ := ⟨filtrationLieDualPushforward ℱ (directSumLieIdeal ℱ ℐ).mkQ φ, fun i A hA ↦ by
    have hmem : FiltrationDirectSum.single ℱ i A ∈ directSumLieIdeal ℱ ℐ :=
      (mem_directSumLieIdeal_iff ℱ ℐ).2 fun j ↦ by
        rw [FiltrationDirectSum.coe_component_single]; split_ifs; exacts [hA, ℐ.zero_mem]
    rw [filtrationLieDualPushforward_apply,
      (LieIdeal.mkQ_eq_zero (directSumLieIdeal ℱ ℐ)).2 hmem, map_zero]⟩
  invFun μ := (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ (hierarchyPairing ℱ μ.1) fun X hX ↦ by
    rw [LinearMap.mem_ker, hierarchyPairing_eq_sum_support]
    exact Finset.sum_eq_zero fun i _ ↦ (mem_idealAnnihilatorSubspace_iff ℱ ℐ).1 μ.2 i
      (X.component i) ((mem_directSumLieIdeal_iff ℱ ℐ).1 hX i)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv φ := LinearMap.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ X =>
    change (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ _ _ (Submodule.Quotient.mk X) = _
    rw [Submodule.liftQ_apply]
    change hierarchyPairing ℱ (filtrationLieDualPushforward ℱ (directSumLieIdeal ℱ ℐ).mkQ φ) X = _
    rw [hierarchyPairing_filtrationLieDualPushforward]; rfl
  right_inv μ := Subtype.ext (funext fun i ↦ LinearMap.ext fun A ↦ by
    change filtrationLieDualPushforward ℱ (directSumLieIdeal ℱ ℐ).mkQ _ i A = _
    rw [filtrationLieDualPushforward_apply]
    change (directSumLieIdeal ℱ ℐ).toSubmodule.liftQ (hierarchyPairing ℱ μ.1) _
      (Submodule.Quotient.mk (FiltrationDirectSum.single ℱ i A)) = _
    rw [Submodule.liftQ_apply, hierarchyPairing_single])

@[simp, grind =]
theorem coe_idealAnnihilatorEquivQuotientDual (ℱ : LieFiltration H)
    (ℐ : LieIdeal ℝ (HermitianOp H))
    (φ : Module.Dual ℝ (FiltrationDirectSum ℱ ⧸ directSumLieIdeal ℱ ℐ)) :
    (idealAnnihilatorEquivQuotientDual ℱ ℐ φ : FiltrationDualSeq ℱ) =
      filtrationLieDualPushforward ℱ (directSumLieIdeal ℱ ℐ).mkQ φ := (rfl)

/-- **Ideal-quotient Poisson pushforward**: `idealAnnihilatorEquivQuotientDual ℱ ℐ` realizes
`idealAnnihilatorSubspace ℱ ℐ` as the exact Poisson image of `(𝔊 ⧸ directSumLieIdeal ℱ ℐ)*` and
pushes forward quotient Hamiltonian flows to full hierarchy flows inside `P_ℐ`. -/
theorem idealAnnihilator_poisson_pushforward (ℱ : LieFiltration H)
    (ℐ : LieIdeal ℝ (HermitianOp H)) (H_seq : FiltrationDirectSum ℱ)
    (ν : ℝ → Module.Dual ℝ (FiltrationDirectSum ℱ ⧸ directSumLieIdeal ℱ ℐ)) (t : ℝ)
    (hflow : ∀ Y : FiltrationDirectSum ℱ ⧸ directSumLieIdeal ℱ ℐ,
      HasDerivAt (fun s ↦ ν s Y) (ν t ⁅Y, (directSumLieIdeal ℱ ℐ).mkQ H_seq⁆) t) :
    let μ : ℝ → FiltrationDualSeq ℱ := fun s ↦ (idealAnnihilatorEquivQuotientDual ℱ ℐ (ν s) : _)
    (∀ s : ℝ, μ s ∈ idealAnnihilatorSubspace ℱ ℐ) ∧
    (∀ X : FiltrationDirectSum ℱ,
      HasDerivAt (fun s ↦ hierarchyLinearObservable ℱ X (μ s))
        (hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ X)
          (hierarchyLinearObservable ℱ H_seq) (μ t)) t) ∧
    (μ t ∈ hierarchyPhaseSpace ℱ → μ t ∈ idealAnnihilatorPhaseSpace ℱ ℐ) := by
  intro μ
  refine ⟨fun s ↦ (idealAnnihilatorEquivQuotientDual ℱ ℐ (ν s)).2, ?_, fun hmem ↦ ⟨hmem, ?_⟩⟩
  · simpa only [μ, coe_idealAnnihilatorEquivQuotientDual] using
      liePoisson_pushforward_flow ℱ (directSumLieIdeal ℱ ℐ).mkQ H_seq ν t hflow
  · exact (idealAnnihilatorEquivQuotientDual ℱ ℐ (ν t)).2

/-- Any dual functional on `HermitianOp H ⧸ ℐ` also pulls back to `idealAnnihilatorSubspace ℱ ℐ`
and pushes forward exact Hamiltonian flows via `ℐ.mkQ.comp (filtrationSumHom ℱ)`. -/
theorem quotientAlgebra_pushforward_flow (ℱ : LieFiltration H) (ℐ : LieIdeal ℝ (HermitianOp H))
    (H_seq : FiltrationDirectSum ℱ) (ν : ℝ → Module.Dual ℝ (HermitianOp H ⧸ ℐ)) (t : ℝ)
    (hflow : ∀ Y : HermitianOp H ⧸ ℐ,
      HasDerivAt (fun s ↦ ν s Y) (ν t ⁅Y, ℐ.mkQ (filtrationSumHom ℱ H_seq)⁆) t) :
    let π_alg := ℐ.mkQ.comp (filtrationSumHom ℱ)
    let μ : ℝ → FiltrationDualSeq ℱ := fun s ↦ filtrationLieDualPushforward ℱ π_alg (ν s)
    (∀ s : ℝ, μ s ∈ idealAnnihilatorSubspace ℱ ℐ) ∧
    (∀ X : FiltrationDirectSum ℱ,
      HasDerivAt (fun s ↦ hierarchyLinearObservable ℱ X (μ s))
        (hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ X)
          (hierarchyLinearObservable ℱ H_seq) (μ t)) t) := by
  intro π_alg μ
  refine ⟨fun s i A hA ↦ ?_, liePoisson_pushforward_flow ℱ π_alg H_seq ν t hflow⟩
  simp [μ, π_alg, (LieIdeal.mkQ_eq_zero ℐ).2 hA]

/-- Non-degenerate qubit witness for `idealAnnihilatorPhaseSpace`: the traceless ideal `𝔰𝔲(2)` is
a proper nonzero `LieIdeal ℝ (HermitianOp _)` and `(1/2) I₂` lies in `P_ℐ`. -/
theorem exists_qubit_idealAnnihilator_witness :
    let ℱ := (OperatorFiltration.constTop (EuclideanSpace ℂ (Fin 2))).toLieFiltration
    ∃ (ℐ : LieIdeal ℝ (HermitianOp (EuclideanSpace ℂ (Fin 2))))
      (ρ : HermitianTraceClass (EuclideanSpace ℂ (Fin 2))),
      ℐ ≠ ⊥ ∧ ℐ ≠ ⊤ ∧
      ρ ∈ phaseSpaceCone (EuclideanSpace ℂ (Fin 2)) ∧ IsDensityState ρ.toTraceClassEnd ∧
      dualRestriction ℱ ρ ∈ idealAnnihilatorPhaseSpace ℱ ℐ := by
  intro ℱ
  let idTC : HermitianTraceClass QubitSpace :=
    HermitianTraceClass.rankOneSelf qubitE0 + HermitianTraceClass.rankOneSelf qubitE1
  have hid_op : idTC.toTraceClassEnd.toContinuousLinearMap = 1 := by
    ext v; nth_rw 2 [qubit_decomp v]
    simp [idTC, rankOne_apply, qubitE0, qubitE1, PiLp.inner_apply]
  have hid_comm : ∀ A B : HermitianOp QubitSpace, tracePairing idTC ⁅A, B⁆ = 0 := fun A B ↦ by
    rw [tracePairing_commutator_eq_liouvilleVectorField]
    have hl0 : liouvilleVectorField B idTC = 0 := by
      apply HermitianTraceClass.ext; apply OperatorGauge.Carrier.ext
      rw [toTraceClassEnd_liouvilleVectorField_eq_commutator,
        OperatorGauge.Carrier.toContinuousLinearMap_smul,
        OperatorGauge.Carrier.toContinuousLinearMap_sub, toContinuousLinearMap_mulRightCLM,
        toContinuousLinearMap_mulLeftCLM, hid_op, HermitianTraceClass.toTraceClassEnd_zero]
      ext x; simp
    rw [hl0, map_zero, LinearMap.zero_apply]
  let ℐ : LieIdeal ℝ (HermitianOp QubitSpace) :=
    { toSubmodule := LinearMap.ker (tracePairing idTC)
      lie_mem := fun {A B} _ ↦ hid_comm A B }
  let ρ : HermitianTraceClass QubitSpace := (1 / 2 : ℝ) • idTC
  have htr_id : HermitianTraceClass.trace idTC = 2 := by
    rw [← tracePairing_one]; simp [idTC, qubitE0_norm, qubitE1_norm]; norm_num
  have hρ_cone : ρ ∈ phaseSpaceCone QubitSpace :=
    smul_mem_phaseSpaceCone (add_mem_phaseSpaceCone (rankOneSelf_mem_phaseSpaceCone qubitE0)
      (rankOneSelf_mem_phaseSpaceCone qubitE1)) (by norm_num)
  have hρ_dens : IsDensityState ρ.toTraceClassEnd := by
    refine isDensityState_iff.2 ⟨(mem_phaseSpaceCone_iff).1 hρ_cone, ?_⟩
    rw [← HermitianTraceClass.ofReal_trace, map_smul, smul_eq_mul, htr_id]; norm_num
  refine ⟨ℐ, ρ, ?_, ?_, hρ_cone, hρ_dens,
    (mem_idealAnnihilatorPhaseSpace_iff ℱ ℐ).2
      ⟨dualRestriction_mem_hierarchyPhaseSpace ℱ hρ_cone, fun i A hA ↦ ?_⟩⟩
  · intro hbot
    have hz_in : pauliZ ∈ ℐ := by
      change tracePairing idTC pauliZ = 0
      simp [idTC, pauliZ_e0, pauliZ_e1, qubitE0_norm, qubitE1_norm]
    rw [hbot, LieSubmodule.mem_bot] at hz_in
    have h0 := congrArg (fun X : HermitianOp QubitSpace ↦ X.op qubitE0) hz_in
    rw [pauliZ_e0, HermitianOp.op_zero, zero_apply] at h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [qubitE0_norm] using congrArg norm h0)
  · intro htop
    have h1_in : (1 : HermitianOp QubitSpace) ∈ ℐ := htop.symm ▸ Submodule.mem_top
    change tracePairing idTC 1 = 0 at h1_in; rw [tracePairing_one, htr_id] at h1_in
    norm_num at h1_in
  · have hA' : tracePairing idTC A.1 = 0 := hA; simp [ρ, map_smul, hA']

end IdealQuotientReduction

/-! ### 4. Finite-`N` State-Space Projection `∏_{i=1}^N 𝔡_i` -/

section FiniteProjection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite product dual space `∏_{i=1}^N 𝔤_i*`. -/
abbrev FiniteFiltrationDual (ℱ : LieFiltration H) (N : ℕ) :=
  ∀ k : Fin N, Module.Dual ℝ (ℱ.subspace ⟨k.1 + 1, Nat.succ_pos _⟩)

/-- Finite-`N` hierarchy phase space `∏_{i=1}^N 𝔡_i ⊆ ∏_{i=1}^N 𝔤_i*`. -/
def finiteHierarchyPhaseSpace (ℱ : LieFiltration H) (N : ℕ) :
    Set (FiniteFiltrationDual ℱ N) :=
  { ν | ∀ k : Fin N, ν k ∈ restrictedPhaseSpace ℱ ⟨k.1 + 1, Nat.succ_pos _⟩ }

@[simp, grind =]
theorem mem_finiteHierarchyPhaseSpace_iff (ℱ : LieFiltration H) (N : ℕ)
    {ν : FiniteFiltrationDual ℱ N} :
    ν ∈ finiteHierarchyPhaseSpace ℱ N ↔
      ∀ k : Fin N, ν k ∈ restrictedPhaseSpace ℱ ⟨k.1 + 1, Nat.succ_pos _⟩ := Iff.rfl

/-- Canonical `ℝ`-linear projection `FiltrationDualSeq ℱ →ₗ[ℝ] FiniteFiltrationDual ℱ N`. -/
def truncateFiltrationDual (ℱ : LieFiltration H) (N : ℕ) :
    FiltrationDualSeq ℱ →ₗ[ℝ] FiniteFiltrationDual ℱ N where
  toFun μ k := μ ⟨k.1 + 1, Nat.succ_pos _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem truncateFiltrationDual_apply (ℱ : LieFiltration H) (N : ℕ) (μ : FiltrationDualSeq ℱ)
    (k : Fin N) : truncateFiltrationDual ℱ N μ k = μ ⟨k.1 + 1, Nat.succ_pos _⟩ := (rfl)

private def extendFiniteFiltrationDual (ℱ : LieFiltration H) (N : ℕ)
    (ν : FiniteFiltrationDual ℱ N) : FiltrationDualSeq ℱ := fun i ↦
  if h : (i : ℕ) ≤ N then
    have hi_pos : 0 < (i : ℕ) := i.pos
    have hk : (⟨((i : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = i := PNat.eq (by simp; omega)
    hk ▸ ν ⟨(i : ℕ) - 1, by omega⟩
  else 0

private theorem extendFiniteFiltrationDual_of_le (ℱ : LieFiltration H) (N : ℕ)
    (ν : FiniteFiltrationDual ℱ N) {i : ℕ+} (h : (i : ℕ) ≤ N) :
    extendFiniteFiltrationDual ℱ N ν i =
      (PNat.eq (by have := i.pos; simp; omega) :
        (⟨((i : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = i) ▸
        ν ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ := by
  dsimp only [extendFiniteFiltrationDual]; split_ifs; rfl

private theorem extendFiniteFiltrationDual_of_gt (ℱ : LieFiltration H) (N : ℕ)
    (ν : FiniteFiltrationDual ℱ N) {i : ℕ+} (h : ¬ (i : ℕ) ≤ N) :
    extendFiniteFiltrationDual ℱ N ν i = 0 := by
  dsimp only [extendFiniteFiltrationDual]; split_ifs; rfl

private theorem eq_rec_heq_self {ℱ : LieFiltration H} {i j : ℕ+} (h : j = i)
    (φ : Module.Dual ℝ (ℱ.subspace j)) :
    HEq ((h ▸ φ) : Module.Dual ℝ (ℱ.subspace i)) φ := by
  subst h; rfl

private theorem extendFiniteFiltrationDual_heq_of_le (ℱ : LieFiltration H) (N : ℕ)
    (ν : FiniteFiltrationDual ℱ N) {i : ℕ+} (h : (i : ℕ) ≤ N) :
    HEq (extendFiniteFiltrationDual ℱ N ν i)
      (ν ⟨(i : ℕ) - 1, by have := i.pos; omega⟩) := by
  rw [extendFiniteFiltrationDual_of_le ℱ N ν h]
  exact eq_rec_heq_self _ (ν ⟨(i : ℕ) - 1, by have := i.pos; omega⟩)

private theorem dual_heq_of_eq {ℱ : LieFiltration H} {N : ℕ} (ν : FiniteFiltrationDual ℱ N)
    {k' k : Fin N} (h : k' = k) : HEq (ν k') (ν k) := by
  subst h; rfl

private theorem eq_rec_mem_restrictedPhaseSpace {ℱ : LieFiltration H} {i j : ℕ+} (h : j = i)
    {φ : Module.Dual ℝ (ℱ.subspace j)} (hφ : φ ∈ restrictedPhaseSpace ℱ j) :
    (h ▸ φ) ∈ restrictedPhaseSpace ℱ i := by subst h; exact hφ

private theorem truncate_extendFiniteFiltrationDual (ℱ : LieFiltration H) (N : ℕ)
    (ν : FiniteFiltrationDual ℱ N) :
    truncateFiltrationDual ℱ N (extendFiniteFiltrationDual ℱ N ν) = ν := by
  funext k
  rw [truncateFiltrationDual_apply]
  exact eq_of_heq
    ((extendFiniteFiltrationDual_heq_of_le ℱ N ν (i := ⟨k.1 + 1, Nat.succ_pos _⟩) k.isLt).trans
      (dual_heq_of_eq ν (Fin.ext (by simp))))

theorem truncateFiltrationDual_surjective (ℱ : LieFiltration H) (N : ℕ) :
    Function.Surjective (truncateFiltrationDual ℱ N) := fun ν ↦
  ⟨extendFiniteFiltrationDual ℱ N ν, truncate_extendFiniteFiltrationDual ℱ N ν⟩

/-- Exact image identity `truncateFiltrationDual ℱ N '' hierarchyPhaseSpace ℱ = ∏_{i=1}^N 𝔡_i`. -/
theorem image_truncateFiltrationDual_hierarchyPhaseSpace (ℱ : LieFiltration H) (N : ℕ) :
    Set.image (truncateFiltrationDual ℱ N) (hierarchyPhaseSpace ℱ) =
      finiteHierarchyPhaseSpace ℱ N := by
  ext ν; constructor
  · rintro ⟨μ, hμ, rfl⟩ k; exact (mem_hierarchyPhaseSpace_iff.1 hμ) ⟨k.1 + 1, Nat.succ_pos _⟩
  · intro hν
    refine ⟨extendFiniteFiltrationDual ℱ N ν, mem_hierarchyPhaseSpace_iff.2 fun i ↦ ?_,
      truncate_extendFiniteFiltrationDual ℱ N ν⟩
    by_cases hi : (i : ℕ) ≤ N
    · rw [extendFiniteFiltrationDual_of_le ℱ N ν hi]
      exact eq_rec_mem_restrictedPhaseSpace _ (hν ⟨(i : ℕ) - 1, by have := i.pos; omega⟩)
    · rw [extendFiniteFiltrationDual_of_gt ℱ N ν hi]
      exact zero_mem_restrictedPhaseSpace ℱ i

/-- Canonical identification `FiniteFiltrationDual ℱ 2 ≃ₗ[ℝ] ReducedDualPair ℱ`. -/
def finiteFiltrationDualTwoEquiv (ℱ : LieFiltration H) :
    FiniteFiltrationDual ℱ 2 ≃ₗ[ℝ] ReducedDualPair ℱ where
  toFun ν := (ν 0, ν 1)
  invFun p k := match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ν := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

end FiniteProjection

end Papers.arxiv_2310_10940
