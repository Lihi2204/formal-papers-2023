module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Hong, Baohui Hou, Liying Sun,
   Xiaojing Zhang, "Novel structure-preserving schemes for stochastic
   Klein--Gordon--Schr\"odinger equations with additive noise", arXiv:2305.05117,
   https://arxiv.org/abs/2305.05117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Integration

/-!
# Abstract Discrete Charge & Energy Evolution Engine for Stochastic KGS Discretizations

Formalization of Section 3 (central difference semi-discrete and fully-discrete schemes,
Theorems 3.1--3.4, and Remark 3.5) of Hong, Hou, Sun, and Zhang, *Novel structure-preserving
schemes for stochastic Klein--Gordon--Schr\"odinger equations with additive noise*
(`arXiv:2305.05117v1`, lines 364--634):

1. **Reusable Abstract Discrete Charge & Energy Structure-Preserving Engine**:
   On an arbitrary real inner product space `(E, ⟪·, ·⟫)` equipped with a symmetric operator
   `A` and a commutative bilinear product `star` satisfying `⟪x, star y z⟫ = ⟪star x y, z⟫`
   (covering central differences, sine pseudo-spectral `CEFD-SPS`, and piecewise-linear finite
   elements `CEFD-FEM`):
   * `discCharge` and `discEnergy`;
   * Two-stage splitting equivalence `cefdFullStep_iff_split` between the single-step `CEFD`
     equations and the composition of the stochastic half-step `IsCEFDStochHalfStep` with the
     deterministic Crank--Nicolson / symplectic-midpoint step `IsCEFDDetStep`;
   * Pathwise charge and energy invariance `cefdDetStep_charge_eq` and `cefdDetStep_energy_eq`
     on the deterministic stage, exact one-step expectation increments
     `cefdStep_charge_expectation` and `cefdStep_energy_integrable_and_expectation`, and
     `n`-step induction `cefd_avg_charge_general` and `cefd_avg_energy_general`;
   * Sharpness witness `not_cefdLiteralStep_avg_energy_evolution` showing that replacing the
     quadratic Brownian increment `½((ΔB₀)² + (ΔB₁)²)` in the velocity update by its
     expectation `Δt` breaks exact averaged energy preservation.
2. **Concrete Central Difference Discretization on `Fin m → ℝ` (`m = M - 1`)**:
   * Discrete `l²_h` inner product `l2hInner`, Hadamard product `hadamardMul`, and scaled
     Dirichlet Laplacian `centralDiffMatrix m h = (-(1 / h ^ 2)) • Matrix.poissonTridiag m`;
   * **Theorem 3.1**: `semiDiscreteCD_avg_charge_evolution` via
     `ProbabilityTheory.IsMultiItoProcess.integral_mul_sub_eq`;
   * **Theorem 3.2**: `semiDiscreteCD_avg_energy_evolution` (and its
     Fubini form `semiDiscreteCD_avg_energy_evolution_omega_time`);
   * **Theorem 3.3**: `cefd_avg_charge_evolution`;
   * **Theorem 3.4**: `cefd_avg_energy_evolution`;
   * **Remark 3.5**: `mspRaw_avg_charge_evolution`, concrete rational
     counterexample `not_mspRaw_avg_energy_evolution` for raw `MSP` on `centralDiffMatrix 1 1`,
     and exact averaged charge and energy preservation `mspCorrected_avg_charge_evolution` and
     `mspCorrected_avg_energy_evolution` for the midpoint-corrected scheme `IsMSPCorrectedStep`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2305_05117

/-! ### 1. General Discrete Charge and Energy Algebraic & Expectation Engine -/

section AbstractEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convert a continuous bilinear map `F →L[ℝ] F →L[ℝ] F` into `F →ₗ[ℝ] F →ₗ[ℝ] F`. -/
@[expose] def toBilinLinearMap (star : E →L[ℝ] E →L[ℝ] E) : E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun x := (star x).toLinearMap
  map_add' x y := by ext z; simp
  map_smul' r x := by ext z; simp

@[simp] theorem toBilinLinearMap_apply (star : E →L[ℝ] E →L[ℝ] E) (x y : E) :
    toBilinLinearMap star x y = star x y := rfl

/-- Discrete charge functional `𝒩(P, Q) = ⟪P, P⟫ + ⟪Q, Q⟫` on a real inner product space. -/
@[expose] def discCharge (P Q : E) : ℝ := ⟪P, P⟫ + ⟪Q, Q⟫

/-- Definitional unfolding of `discCharge`. -/
theorem discCharge_def (P Q : E) : discCharge P Q = ⟪P, P⟫ + ⟪Q, Q⟫ := rfl

/-- Discrete Hamiltonian energy functional
`ℋ(P, Q, U, V) = 2⟪U, P ⋆ P + Q ⋆ Q⟫ - ⟪U, U⟫ - 4⟪V, V⟫ + ⟪U, A U⟫ + 2⟪P, A P⟫ + 2⟪Q, A Q⟫`. -/
@[expose] def discEnergy (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E) (P Q U V : E) : ℝ :=
  2 * ⟪U, star P P + star Q Q⟫ - ⟪U, U⟫ - 4 * ⟪V, V⟫ + ⟪U, A U⟫ + 2 * ⟪P, A P⟫ + 2 * ⟪Q, A Q⟫

/-- Definitional unfolding of `discEnergy`. -/
theorem discEnergy_def (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E) (P Q U V : E) :
    discEnergy A star P Q U V =
      2 * ⟪U, star P P + star Q Q⟫ - ⟪U, U⟫ - 4 * ⟪V, V⟫ +
        ⟪U, A U⟫ + 2 * ⟪P, A P⟫ + 2 * ⟪Q, A Q⟫ := rfl

/-- Stochastic half-step `(P₀, Q₀, U₀, V₀) ↦ (Pbar, Qbar, Ubar, Vbar)` in the `CEFD` splitting. -/
@[expose] def IsCEFDStochHalfStep (C₁ C₂ ΔB₀ ΔB₁ ΔB₂ : ℝ)
    (η₁ η₂ P₀ Q₀ U₀ V₀ Pbar Qbar Ubar Vbar : E) : Prop :=
  Pbar = P₀ + (C₁ * ΔB₁) • η₁ ∧ Qbar = Q₀ - (C₁ * ΔB₀) • η₁ ∧
    Vbar = V₀ + ((1 / 2 : ℝ) * C₂ * ΔB₂) • η₂ ∧ Ubar = U₀

/-- Deterministic Crank--Nicolson / symplectic-midpoint step
`(Pbar, Qbar, Ubar, Vbar) ↦ (P₁, Q₁, U₁, V₁)` in the `CEFD` splitting. -/
@[expose] def IsCEFDDetStep (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E) (Δt : ℝ)
    (Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ : E) : Prop :=
  P₁ = Pbar - Δt • (A ((1 / 2 : ℝ) • (Q₁ + Qbar)) + (1 / 2 : ℝ) • star U₁ (Q₁ + Qbar)) ∧
    Q₁ = Qbar + Δt • (A ((1 / 2 : ℝ) • (P₁ + Pbar)) + (1 / 2 : ℝ) • star U₁ (P₁ + Pbar)) ∧
    V₁ = Vbar + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + Ubar)) - (1 / 2 : ℝ) • (U₁ + Ubar) +
        star Pbar Pbar + star Qbar Qbar) ∧
    U₁ = Ubar + Δt • (V₁ + Vbar)

/-- Single-step expanded `CEFD` scheme obtained by eliminating `(Pbar, Qbar, Ubar, Vbar)` from
`IsCEFDStochHalfStep` and `IsCEFDDetStep`. -/
@[expose] def IsCEFDFullStep (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (C₁ C₂ Δt ΔB₀ ΔB₁ ΔB₂ : ℝ) (η₁ η₂ P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ : E) : Prop :=
  P₁ = P₀ - Δt • (A ((1 / 2 : ℝ) • (Q₁ + Q₀)) + (1 / 2 : ℝ) • star U₁ (Q₁ + Q₀)) +
      (C₁ * ΔB₁) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₀) • (A η₁ + star U₁ η₁) ∧
    Q₁ = Q₀ + Δt • (A ((1 / 2 : ℝ) • (P₁ + P₀)) + (1 / 2 : ℝ) • star U₁ (P₁ + P₀)) -
      (C₁ * ΔB₀) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₁) • (A η₁ + star U₁ η₁) ∧
    V₁ = V₀ + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + U₀)) - (1 / 2 : ℝ) • (U₁ + U₀) + star P₀ P₀ + star Q₀ Q₀) +
      ((1 / 2 : ℝ) * C₂ * ΔB₂) • η₂ +
      Δt • ((C₁ * ΔB₁) • star P₀ η₁ - (C₁ * ΔB₀) • star Q₀ η₁ +
        ((1 / 2 : ℝ) * (ΔB₀ ^ 2 + ΔB₁ ^ 2) * C₁ ^ 2) • star η₁ η₁) ∧
    U₁ = U₀ + Δt • (V₁ + V₀) + ((1 / 2 : ℝ) * Δt * C₂ * ΔB₂) • η₂

/-- Literal Eq. (3.11) from the paper where `½((ΔB₀)² + (ΔB₁)²)` in `V₁` is replaced by `Δt`. -/
@[expose] def IsCEFDLiteralStep (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (C₁ C₂ Δt ΔB₀ ΔB₁ ΔB₂ : ℝ) (η₁ η₂ P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ : E) : Prop :=
  P₁ = P₀ - Δt • (A ((1 / 2 : ℝ) • (Q₁ + Q₀)) + (1 / 2 : ℝ) • star U₁ (Q₁ + Q₀)) +
      (C₁ * ΔB₁) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₀) • (A η₁ + star U₁ η₁) ∧
    Q₁ = Q₀ + Δt • (A ((1 / 2 : ℝ) • (P₁ + P₀)) + (1 / 2 : ℝ) • star U₁ (P₁ + P₀)) -
      (C₁ * ΔB₀) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₁) • (A η₁ + star U₁ η₁) ∧
    V₁ = V₀ + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + U₀)) - (1 / 2 : ℝ) • (U₁ + U₀) + star P₀ P₀ + star Q₀ Q₀) +
      ((1 / 2 : ℝ) * C₂ * ΔB₂) • η₂ +
      Δt • ((C₁ * ΔB₁) • star P₀ η₁ - (C₁ * ΔB₀) • star Q₀ η₁ +
        (Δt * C₁ ^ 2) • star η₁ η₁) ∧
    U₁ = U₀ + Δt • (V₁ + V₀) + ((1 / 2 : ℝ) * Δt * C₂ * ΔB₂) • η₂

/-- **Two-stage splitting equivalence**: `IsCEFDFullStep` holds if and only if `(P₁, Q₁, U₁, V₁)`
is the composition of `IsCEFDStochHalfStep` and `IsCEFDDetStep`. -/
theorem cefdFullStep_iff_split (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hstar_comm : ∀ x y : E, star x y = star y x)
    (C₁ C₂ Δt ΔB₀ ΔB₁ ΔB₂ : ℝ) (η₁ η₂ P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ : E) :
    IsCEFDFullStep A star C₁ C₂ Δt ΔB₀ ΔB₁ ΔB₂ η₁ η₂ P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ ↔
      ∃ Pbar Qbar Ubar Vbar : E,
        IsCEFDStochHalfStep C₁ C₂ ΔB₀ ΔB₁ ΔB₂ η₁ η₂ P₀ Q₀ U₀ V₀ Pbar Qbar Ubar Vbar ∧
        IsCEFDDetStep A star Δt Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ := by
  suffices h : IsCEFDFullStep A star C₁ C₂ Δt ΔB₀ ΔB₁ ΔB₂ η₁ η₂ P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ ↔
      IsCEFDDetStep A star Δt (P₀ + (C₁ * ΔB₁) • η₁) (Q₀ - (C₁ * ΔB₀) • η₁) U₀
        (V₀ + ((1 / 2 : ℝ) * C₂ * ΔB₂) • η₂) P₁ Q₁ U₁ V₁ by
    rw [h]
    exact ⟨fun hd ↦ ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hd⟩,
      by rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hd⟩; exact hd⟩
  simp only [IsCEFDFullStep, IsCEFDDetStep, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_add, smul_sub, smul_smul]
  rw [hstar_comm η₁ P₀, hstar_comm η₁ Q₀]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | (rw [h1]; module) | (rw [h2]; module) | (rw [h3]; module) | (rw [h4]; module)

private lemma inner_sub_self_eq (x y : E) : ⟪x, x⟫ - ⟪y, y⟫ = ⟪x - y, x + y⟫ := by
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm y x]; ring

private lemma inner_symm_op_sub_self (A : E →ₗ[ℝ] E) (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫)
    (x y : E) : ⟪x, A x⟫ - ⟪y, A y⟫ = ⟪x - y, A (x + y)⟫ := by
  rw [map_add, inner_sub_left, inner_add_right, inner_add_right, hA y x,
    real_inner_comm (A y) x]; ring

theorem detPQStep_charge_eq (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : E, star x y = star y x)
    (hstar_adj : ∀ x y z : E, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    (Δt : ℝ) (W Pbar Qbar P₁ Q₁ : E)
    (hP : P₁ = Pbar - Δt • (A ((1 / 2 : ℝ) • (Q₁ + Qbar)) + (1 / 2 : ℝ) • star W (Q₁ + Qbar)))
    (hQ : Q₁ = Qbar + Δt • (A ((1 / 2 : ℝ) • (P₁ + Pbar)) + (1 / 2 : ℝ) • star W (P₁ + Pbar))) :
    discCharge P₁ Q₁ = discCharge Pbar Qbar := by
  have hP_sub : P₁ - Pbar = (-Δt) • (A ((1 / 2 : ℝ) • (Q₁ + Qbar)) +
      (1 / 2 : ℝ) • star W (Q₁ + Qbar)) := by rw [hP]; module
  have hQ_sub : Q₁ - Qbar = Δt • (A ((1 / 2 : ℝ) • (P₁ + Pbar)) +
      (1 / 2 : ℝ) • star W (P₁ + Pbar)) := by rw [hQ]; module
  have hsymA : ⟪A ((1 / 2 : ℝ) • (Q₁ + Qbar)), P₁ + Pbar⟫ =
      ⟪A ((1 / 2 : ℝ) • (P₁ + Pbar)), Q₁ + Qbar⟫ := by
    rw [map_smul, map_smul, inner_smul_left, inner_smul_left,
      ← hA (Q₁ + Qbar) (P₁ + Pbar), real_inner_comm]
  have hsymS : ⟪star W (Q₁ + Qbar), P₁ + Pbar⟫ = ⟪star W (P₁ + Pbar), Q₁ + Qbar⟫ := by
    rw [hstar_comm W (Q₁ + Qbar), ← hstar_adj (Q₁ + Qbar) W (P₁ + Pbar), real_inner_comm]
  have hsum0 : (⟪P₁, P₁⟫ - ⟪Pbar, Pbar⟫) + (⟪Q₁, Q₁⟫ - ⟪Qbar, Qbar⟫) = 0 := by
    rw [inner_sub_self_eq, inner_sub_self_eq, hP_sub, hQ_sub]
    simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real, hsymA, hsymS]; ring
  rw [discCharge_def, discCharge_def]; linarith

theorem detStep_energy_eq_of_src (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : E, star x y = star y x)
    (hstar_adj : ∀ x y z : E, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {Δt : ℝ} {W src Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ : E}
    (hP : P₁ = Pbar - Δt • (A ((1 / 2 : ℝ) • (Q₁ + Qbar)) + (1 / 2 : ℝ) • star W (Q₁ + Qbar)))
    (hQ : Q₁ = Qbar + Δt • (A ((1 / 2 : ℝ) • (P₁ + Pbar)) + (1 / 2 : ℝ) • star W (P₁ + Pbar)))
    (hV : V₁ = Vbar + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + Ubar)) - (1 / 2 : ℝ) • (U₁ + Ubar) + src))
    (hU : U₁ = Ubar + Δt • (V₁ + Vbar))
    (hsrc_bal :
      2 * (⟪U₁, star P₁ P₁ + star Q₁ Q₁⟫ - ⟪Ubar, star Pbar Pbar + star Qbar Qbar⟫) -
        4 * Δt * ⟪src, (1 / 2 : ℝ) • (V₁ + Vbar)⟫ =
      2 * ⟪W, (star P₁ P₁ + star Q₁ Q₁) - (star Pbar Pbar + star Qbar Qbar)⟫) :
    discEnergy A star P₁ Q₁ U₁ V₁ = discEnergy A star Pbar Qbar Ubar Vbar := by
  set Pm : E := (1 / 2 : ℝ) • (P₁ + Pbar); set Qm : E := (1 / 2 : ℝ) • (Q₁ + Qbar)
  set Um : E := (1 / 2 : ℝ) • (U₁ + Ubar); set Vm : E := (1 / 2 : ℝ) • (V₁ + Vbar)
  have hP_sub : P₁ - Pbar = (-Δt) • (A Qm + star W Qm) := by
    rw [hP]; simp only [Qm, map_smul]; module
  have hQ_sub : Q₁ - Qbar = Δt • (A Pm + star W Pm) := by
    rw [hQ]; simp only [Pm, map_smul]; module
  have hV_sub : V₁ - Vbar = ((1 / 2 : ℝ) * Δt) • (A Um - Um + src) := by
    dsimp only [Um]; rw [hV]; module
  have hU_sub : U₁ - Ubar = (2 * Δt) • Vm := by dsimp only [Vm]; rw [hU]; module
  have hP_add : P₁ + Pbar = (2 : ℝ) • Pm := by dsimp only [Pm]; module
  have hQ_add : Q₁ + Qbar = (2 : ℝ) • Qm := by dsimp only [Qm]; module
  have hU_add : U₁ + Ubar = (2 : ℝ) • Um := by dsimp only [Um]; module
  have hV_add : V₁ + Vbar = (2 : ℝ) • Vm := by dsimp only [Vm]; module
  have h_UU : ⟪U₁, U₁⟫ - ⟪Ubar, Ubar⟫ = 4 * Δt * ⟪Vm, Um⟫ := by
    rw [inner_sub_self_eq, hU_sub, hU_add, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]; ring
  have h_UAU : ⟪U₁, A U₁⟫ - ⟪Ubar, A Ubar⟫ = 4 * Δt * ⟪Vm, A Um⟫ := by
    rw [inner_symm_op_sub_self A hA, hU_sub, hU_add, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]; ring
  have h_VV : 4 * (⟪V₁, V₁⟫ - ⟪Vbar, Vbar⟫) = 4 * Δt * (⟪Vm, A Um⟫ - ⟪Vm, Um⟫ + ⟪src, Vm⟫) := by
    rw [inner_sub_self_eq, hV_sub, hV_add, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_add_left, inner_sub_left, real_inner_comm (A Um) Vm, real_inner_comm Um Vm]; ring
  have h_PAP : 2 * (⟪P₁, A P₁⟫ - ⟪Pbar, A Pbar⟫) =
      -4 * Δt * (⟪A Qm, A Pm⟫ + ⟪star W Qm, A Pm⟫) := by
    rw [inner_symm_op_sub_self A hA, hP_sub, hP_add]
    simp only [map_smul, inner_smul_left, inner_smul_right, inner_add_left, RCLike.conj_to_real]
    ring
  have h_QAQ : 2 * (⟪Q₁, A Q₁⟫ - ⟪Qbar, A Qbar⟫) =
      4 * Δt * (⟪A Qm, A Pm⟫ + ⟪star W Pm, A Qm⟫) := by
    rw [inner_symm_op_sub_self A hA, hQ_sub, hQ_add]
    simp only [map_smul, inner_smul_left, inner_smul_right, inner_add_left, RCLike.conj_to_real]
    rw [real_inner_comm (A Pm) (A Qm)]; ring
  have h_Sdiff : (star P₁ P₁ + star Q₁ Q₁) - (star Pbar Pbar + star Qbar Qbar) =
      (-2 * Δt) • (star (A Qm + star W Qm) Pm) + (2 * Δt) • (star (A Pm + star W Pm) Qm) := by
    have h2 (x y : E) : star x x - star y y = star (x - y) (x + y) := by
      simp only [map_sub, map_add, LinearMap.sub_apply]; rw [hstar_comm y x]; abel
    rw [show (star P₁ P₁ + star Q₁ Q₁) - (star Pbar Pbar + star Qbar Qbar) =
        (star P₁ P₁ - star Pbar Pbar) + (star Q₁ Q₁ - star Qbar Qbar) by abel,
      h2, h2, hP_sub, hQ_sub, hP_add, hQ_add]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]; module
  have h_WS : 2 * ⟪W, (star P₁ P₁ + star Q₁ Q₁) - (star Pbar Pbar + star Qbar Qbar)⟫ =
      -4 * Δt * ⟪star W Pm, A Qm⟫ + 4 * Δt * ⟪star W Qm, A Pm⟫ := by
    rw [h_Sdiff]; simp only [inner_add_right, inner_smul_right, map_add, LinearMap.add_apply]
    rw [hstar_comm (A Qm) Pm, hstar_adj W Pm (A Qm), hstar_comm (star W Qm) Pm,
      hstar_adj W Pm (star W Qm), hstar_comm (A Pm) Qm, hstar_adj W Qm (A Pm),
      hstar_comm (star W Pm) Qm, hstar_adj W Qm (star W Pm),
      real_inner_comm (star W Qm) (star W Pm)]; ring
  rw [discEnergy_def, discEnergy_def]; linarith [h_UU, h_UAU, h_VV, h_PAP, h_QAQ, h_WS, hsrc_bal]

/-- **Pathwise discrete charge invariance** on the deterministic `CEFD` step. -/
theorem cefdDetStep_charge_eq (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : E, star x y = star y x)
    (hstar_adj : ∀ x y z : E, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {Δt : ℝ} {Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ : E}
    (hstep : IsCEFDDetStep A star Δt Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁) :
    discCharge P₁ Q₁ = discCharge Pbar Qbar :=
  detPQStep_charge_eq A star hA hstar_comm hstar_adj Δt U₁ Pbar Qbar P₁ Q₁ hstep.1 hstep.2.1

/-- **Pathwise discrete energy invariance** on the deterministic `CEFD` step. -/
theorem cefdDetStep_energy_eq (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : E, star x y = star y x)
    (hstar_adj : ∀ x y z : E, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {Δt : ℝ} {Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ : E}
    (hstep : IsCEFDDetStep A star Δt Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁) :
    discEnergy A star P₁ Q₁ U₁ V₁ = discEnergy A star Pbar Qbar Ubar Vbar := by
  have hV' : V₁ = Vbar + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + Ubar)) - (1 / 2 : ℝ) • (U₁ + Ubar) +
        (star Pbar Pbar + star Qbar Qbar)) := by rw [hstep.2.2.1, add_assoc]
  refine detStep_energy_eq_of_src A star hA hstar_comm hstar_adj
    hstep.1 hstep.2.1 hV' hstep.2.2.2 ?_
  have hU_sub : U₁ - Ubar = (2 * Δt) • ((1 / 2 : ℝ) • (V₁ + Vbar)) := by
    rw [hstep.2.2.2]; module
  have hrewrite :
      ⟪U₁, star P₁ P₁ + star Q₁ Q₁⟫ - ⟪Ubar, star Pbar Pbar + star Qbar Qbar⟫ =
        ⟪U₁ - Ubar, star Pbar Pbar + star Qbar Qbar⟫ +
          ⟪U₁, (star P₁ P₁ + star Q₁ Q₁) - (star Pbar Pbar + star Qbar Qbar)⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hrewrite, hU_sub, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm ((1 / 2 : ℝ) • (V₁ + Vbar))]; ring

/-- Pathwise charge increment identity for the stochastic half-step `IsCEFDStochHalfStep`. -/
theorem cefdStochHalfStep_charge_pathwise {C₁ C₂ ΔB₀ ΔB₁ ΔB₂ : ℝ}
    {η₁ η₂ P₀ Q₀ U₀ V₀ Pbar Qbar Ubar Vbar : E}
    (hstep : IsCEFDStochHalfStep C₁ C₂ ΔB₀ ΔB₁ ΔB₂ η₁ η₂ P₀ Q₀ U₀ V₀ Pbar Qbar Ubar Vbar) :
    discCharge Pbar Qbar - discCharge P₀ Q₀ =
      2 * C₁ * ΔB₁ * ⟪P₀, η₁⟫ - 2 * C₁ * ΔB₀ * ⟪Q₀, η₁⟫ +
        C₁ ^ 2 * (ΔB₀ ^ 2 + ΔB₁ ^ 2) * ⟪η₁, η₁⟫ := by
  obtain ⟨hP, hQ, _, _⟩ := hstep; subst hP hQ
  simp only [discCharge_def, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm η₁ P₀, real_inner_comm η₁ Q₀]; ring

/-- Pathwise energy increment identity for the stochastic half-step `IsCEFDStochHalfStep`. -/
theorem cefdStochHalfStep_energy_pathwise (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : E, star x y = star y x)
    {C₁ C₂ ΔB₀ ΔB₁ ΔB₂ : ℝ} {η₁ η₂ P₀ Q₀ U₀ V₀ Pbar Qbar Ubar Vbar : E}
    (hstep : IsCEFDStochHalfStep C₁ C₂ ΔB₀ ΔB₁ ΔB₂ η₁ η₂ P₀ Q₀ U₀ V₀ Pbar Qbar Ubar Vbar) :
    discEnergy A star Pbar Qbar Ubar Vbar - discEnergy A star P₀ Q₀ U₀ V₀ =
      -4 * C₂ * ΔB₂ * ⟪V₀, η₂⟫ - C₂ ^ 2 * ΔB₂ ^ 2 * ⟪η₂, η₂⟫ +
        4 * C₁ * ΔB₁ * ⟪A P₀, η₁⟫ - 4 * C₁ * ΔB₀ * ⟪A Q₀, η₁⟫ +
        2 * C₁ ^ 2 * (ΔB₀ ^ 2 + ΔB₁ ^ 2) * ⟪η₁, A η₁⟫ +
        4 * C₁ * ΔB₁ * ⟪U₀, star P₀ η₁⟫ - 4 * C₁ * ΔB₀ * ⟪U₀, star Q₀ η₁⟫ +
        2 * C₁ ^ 2 * (ΔB₀ ^ 2 + ΔB₁ ^ 2) * ⟪U₀, star η₁ η₁⟫ := by
  obtain ⟨hP, hQ, hV, hU⟩ := hstep; subst hP hQ hV; rw [hU, discEnergy_def, discEnergy_def]
  have hV_exp : ⟪V₀ + ((1 / 2 : ℝ) * C₂ * ΔB₂) • η₂, V₀ + ((1 / 2 : ℝ) * C₂ * ΔB₂) • η₂⟫ =
      ⟪V₀, V₀⟫ + C₂ * ΔB₂ * ⟪V₀, η₂⟫ + (1 / 4 : ℝ) * C₂ ^ 2 * ΔB₂ ^ 2 * ⟪η₂, η₂⟫ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm η₂ V₀]; ring
  have hAP (x : E) (c : ℝ) : ⟪x + c • η₁, A (x + c • η₁)⟫ =
      ⟪x, A x⟫ + 2 * c * ⟪A x, η₁⟫ + c ^ 2 * ⟪η₁, A η₁⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hA x η₁, real_inner_comm η₁ (A x)]; ring
  have hsq_star (x : E) (c : ℝ) :
      star (x + c • η₁) (x + c • η₁) = star x x + (2 * c) • star x η₁ + c ^ 2 • star η₁ η₁ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hstar_comm η₁ x]; module
  have hU_star :
      ⟪U₀, star (P₀ + (C₁ * ΔB₁) • η₁) (P₀ + (C₁ * ΔB₁) • η₁) +
        star (Q₀ - (C₁ * ΔB₀) • η₁) (Q₀ - (C₁ * ΔB₀) • η₁)⟫ =
      ⟪U₀, star P₀ P₀ + star Q₀ Q₀⟫ + 2 * C₁ * ΔB₁ * ⟪U₀, star P₀ η₁⟫ -
        2 * C₁ * ΔB₀ * ⟪U₀, star Q₀ η₁⟫ + C₁ ^ 2 * (ΔB₀ ^ 2 + ΔB₁ ^ 2) * ⟪U₀, star η₁ η₁⟫ := by
    rw [sub_eq_add_neg, ← neg_smul, hsq_star P₀, hsq_star Q₀]
    simp only [inner_add_right, inner_smul_right]; ring
  have hQAQ : ⟪Q₀ - (C₁ * ΔB₀) • η₁, A (Q₀ - (C₁ * ΔB₀) • η₁)⟫ =
      ⟪Q₀, A Q₀⟫ - 2 * C₁ * ΔB₀ * ⟪A Q₀, η₁⟫ + C₁ ^ 2 * ΔB₀ ^ 2 * ⟪η₁, A η₁⟫ := by
    rw [sub_eq_add_neg, ← neg_smul, hAP Q₀]; ring
  linarith [hV_exp, hAP P₀ (C₁ * ΔB₁), hQAQ, hU_star]

/-- Zero-mean Brownian increment triple `(ΔB₀, ΔB₁, ΔB₂)` of variance `Δt`. -/
structure IsStepNoiseIncrements {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (Δt : ℝ) (ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ) : Prop where
  memLp_zero : MemLp ΔB₀ 2 P
  memLp_one : MemLp ΔB₁ 2 P
  memLp_two : MemLp ΔB₂ 2 P
  integral_zero : ∫ ω, ΔB₀ ω ∂P = 0
  integral_one : ∫ ω, ΔB₁ ω ∂P = 0
  integral_two : ∫ ω, ΔB₂ ω ∂P = 0
  integral_sq_zero : ∫ ω, ΔB₀ ω ^ 2 ∂P = Δt
  integral_sq_one : ∫ ω, ΔB₁ ω ^ 2 ∂P = Δt
  integral_sq_two : ∫ ω, ΔB₂ ω ^ 2 ∂P = Δt

/-- Independence and `L²(P)` integrability of the current discrete state `(P₀, Q₀, U₀, V₀)`
relative to the step noise increments `(ΔB₀, ΔB₁, ΔB₂)`. -/
structure IsStepStateIndep {Ω F : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (P₀ Q₀ U₀ V₀ : Ω → F) (ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ) : Prop where
  memLp_P : MemLp P₀ 2 P
  memLp_Q : MemLp Q₀ 2 P
  memLp_U : MemLp U₀ 2 P
  memLp_V : MemLp V₀ 2 P
  indep : IndepFun (fun ω ↦ (P₀ ω, Q₀ ω, U₀ ω, V₀ ω)) (fun ω ↦ (ΔB₀ ω, ΔB₁ ω, ΔB₂ ω)) P

private lemma integrable_inner_const {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Ω → F} (hX : MemLp X 2 P) (v : F) : Integrable (fun ω ↦ ⟪X ω, v⟫) P :=
  ((hX.integrable one_le_two).norm.mul_const ‖v‖).mono'
    ((Continuous.inner continuous_id continuous_const).comp_aestronglyMeasurable
      hX.aestronglyMeasurable)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (X ω) v)

private lemma integrable_inner_bilin_const {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (star : F →L[ℝ] F →L[ℝ] F)
    {U X : Ω → F} (hU : MemLp U 2 P) (hX : MemLp X 2 P) (v : F) :
    Integrable (fun ω ↦ ⟪U ω, star (X ω) v⟫) P := by
  have hint_norm : Integrable (fun ω ↦ ‖U ω‖ * (‖star‖ * ‖X ω‖ * ‖v‖)) P := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hU.norm.integrable_mul hX.norm).const_mul (‖star‖ * ‖v‖)
  refine hint_norm.mono' ((Continuous.inner continuous_fst
    (star.continuous₂.comp (continuous_snd.prodMk continuous_const))).comp_aestronglyMeasurable
    (hU.aestronglyMeasurable.prodMk hX.aestronglyMeasurable)) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪U ω, star (X ω) v⟫| ≤ ‖U ω‖ * ‖star (X ω) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖U ω‖ * (‖star‖ * ‖X ω‖ * ‖v‖) := by gcongr; exact star.le_opNorm₂ (X ω) v

private lemma integral_state_mul_noise {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Δt : ℝ} {P₀ Q₀ U₀ V₀ : Ω → F} {ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ}
    (hNoise : IsStepNoiseIncrements P Δt ΔB₀ ΔB₁ ΔB₂)
    (hState : IsStepStateIndep P P₀ Q₀ U₀ V₀ ΔB₀ ΔB₁ ΔB₂)
    {f : F × F × F × F → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (P₀ ω, Q₀ ω, U₀ ω, V₀ ω)) P)
    {g : ℝ × ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (ΔB₀ ω, ΔB₁ ω, ΔB₂ ω)) P) :
    Integrable (fun ω ↦ f (P₀ ω, Q₀ ω, U₀ ω, V₀ ω) * g (ΔB₀ ω, ΔB₁ ω, ΔB₂ ω)) P ∧
      ∫ ω, f (P₀ ω, Q₀ ω, U₀ ω, V₀ ω) * g (ΔB₀ ω, ΔB₁ ω, ΔB₂ ω) ∂P =
        (∫ ω, f (P₀ ω, Q₀ ω, U₀ ω, V₀ ω) ∂P) * ∫ ω, g (ΔB₀ ω, ΔB₁ ω, ΔB₂ ω) ∂P :=
  ⟨(hState.indep.comp hf_meas hg_meas).integrable_mul hf_int hg_int,
    hState.indep.integral_fun_comp_mul_comp
      (hState.memLp_P.aemeasurable.prodMk (hState.memLp_Q.aemeasurable.prodMk
        (hState.memLp_U.aemeasurable.prodMk hState.memLp_V.aemeasurable)))
      (hNoise.memLp_zero.aemeasurable.prodMk
        (hNoise.memLp_one.aemeasurable.prodMk hNoise.memLp_two.aemeasurable))
      hf_meas.aestronglyMeasurable hg_meas.aestronglyMeasurable⟩

/-- **One-step averaged charge increment** for any `(P₁, Q₁)` satisfying the Crank--Nicolson
charge step after the stochastic half-step. -/
theorem cefdStep_charge_expectation {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {C₁ Δt : ℝ} {η₁ : F} {P₀ Q₀ U₀ V₀ P₁ Q₁ : Ω → F} {ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ}
    (hNoise : IsStepNoiseIncrements P Δt ΔB₀ ΔB₁ ΔB₂)
    (hState : IsStepStateIndep P P₀ Q₀ U₀ V₀ ΔB₀ ΔB₁ ΔB₂)
    (hcharge_det : ∀ ω : Ω,
      discCharge (P₁ ω) (Q₁ ω) =
        discCharge (P₀ ω + (C₁ * ΔB₁ ω) • η₁) (Q₀ ω - (C₁ * ΔB₀ ω) • η₁)) :
    ∫ ω, discCharge (P₁ ω) (Q₁ ω) ∂P =
      ∫ ω, discCharge (P₀ ω) (Q₀ ω) ∂P + 2 * C₁ ^ 2 * ⟪η₁, η₁⟫ * Δt := by
  have hpw (ω : Ω) : discCharge (P₁ ω) (Q₁ ω) = discCharge (P₀ ω) (Q₀ ω) +
      ((2 * C₁) * (⟪P₀ ω, η₁⟫ * ΔB₁ ω) - (2 * C₁) * (⟪Q₀ ω, η₁⟫ * ΔB₀ ω) +
        C₁ ^ 2 * ⟪η₁, η₁⟫ * (ΔB₀ ω ^ 2 + ΔB₁ ω ^ 2)) := by
    have hs := cefdStochHalfStep_charge_pathwise (C₁ := C₁) (C₂ := 0) (ΔB₀ := ΔB₀ ω)
      (ΔB₁ := ΔB₁ ω) (ΔB₂ := 0) (η₁ := η₁) (η₂ := 0) (P₀ := P₀ ω) (Q₀ := Q₀ ω)
      (U₀ := U₀ ω) (V₀ := V₀ ω) (Pbar := P₀ ω + (C₁ * ΔB₁ ω) • η₁)
      (Qbar := Q₀ ω - (C₁ * ΔB₀ ω) • η₁) (Ubar := U₀ ω) (Vbar := V₀ ω) ⟨rfl, rfl, by simp, rfl⟩
    linarith [hcharge_det ω]
  have hsq (X : Ω → F) (hX : MemLp X 2 P) : Integrable (fun ω ↦ ⟪X ω, X ω⟫) P := by
    simpa only [real_inner_self_eq_norm_sq, sq] using hX.norm.integrable_sq
  have ht1 := integral_state_mul_noise hNoise hState (f := fun z : F × F × F × F ↦ ⟪z.1, η₁⟫)
    (by fun_prop) (integrable_inner_const hState.memLp_P η₁)
    (g := fun b : ℝ × ℝ × ℝ ↦ b.2.1) (by fun_prop) (hNoise.memLp_one.integrable one_le_two)
  have ht2 := integral_state_mul_noise hNoise hState (f := fun z : F × F × F × F ↦ ⟪z.2.1, η₁⟫)
    (by fun_prop) (integrable_inner_const hState.memLp_Q η₁)
    (g := fun b : ℝ × ℝ × ℝ ↦ b.1) (by fun_prop) (hNoise.memLp_zero.integrable one_le_two)
  have hb0 := hNoise.memLp_zero.integrable_sq; have hb1 := hNoise.memLp_one.integrable_sq
  have hN0 := (hsq P₀ hState.memLp_P).add (hsq Q₀ hState.memLp_Q)
  have ht3 := (hb0.add hb1).const_mul (C₁ ^ 2 * ⟪η₁, η₁⟫)
  have hs1 := ht1.1.const_mul (2 * C₁); have hs2 := ht2.1.const_mul (2 * C₁)
  simp_rw [hpw]
  rw [integral_add (by exact hN0) (by exact (hs1.sub hs2).add ht3),
    integral_add (by exact hs1.sub hs2) (by exact ht3),
    integral_sub (by exact hs1) (by exact hs2),
    integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp only at ht1 ht2
  rw [ht1.2, ht2.2, hNoise.integral_one, hNoise.integral_zero,
    integral_add (by exact hb0) (by exact hb1), hNoise.integral_sq_zero,
    hNoise.integral_sq_one]; ring

/-- **One-step averaged energy increment** (and propagation of energy integrability) for any
`(P₁, Q₁, U₁, V₁)` preserving `discEnergy` across the deterministic stage after the stochastic
half-step. -/
theorem cefdStep_energy_integrable_and_expectation {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (A : F →L[ℝ] F) (star : F →L[ℝ] F →L[ℝ] F)
    (hA : ∀ x y : F, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : F, star x y = star y x)
    {C₁ C₂ Δt : ℝ} {η₁ η₂ : F} {P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ : Ω → F} {ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ}
    (hNoise : IsStepNoiseIncrements P Δt ΔB₀ ΔB₁ ΔB₂)
    (hState : IsStepStateIndep P P₀ Q₀ U₀ V₀ ΔB₀ ΔB₁ ΔB₂)
    (hH0_int : Integrable (fun ω ↦
      discEnergy A.toLinearMap (toBilinLinearMap star) (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω)) P)
    (henergy_det : ∀ ω : Ω,
      discEnergy A.toLinearMap (toBilinLinearMap star) (P₁ ω) (Q₁ ω) (U₁ ω) (V₁ ω) =
        discEnergy A.toLinearMap (toBilinLinearMap star)
          (P₀ ω + (C₁ * ΔB₁ ω) • η₁) (Q₀ ω - (C₁ * ΔB₀ ω) • η₁)
          (U₀ ω) (V₀ ω + ((1 / 2 : ℝ) * C₂ * ΔB₂ ω) • η₂)) :
    Integrable (fun ω ↦
      discEnergy A.toLinearMap (toBilinLinearMap star) (P₁ ω) (Q₁ ω) (U₁ ω) (V₁ ω)) P ∧
    ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star) (P₁ ω) (Q₁ ω) (U₁ ω) (V₁ ω) ∂P =
      ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star) (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) ∂P -
        C₂ ^ 2 * ⟪η₂, η₂⟫ * Δt + 4 * C₁ ^ 2 * ⟪η₁, A η₁⟫ * Δt +
        4 * C₁ ^ 2 * (∫ ω, ⟪U₀ ω, star η₁ η₁⟫ ∂P) * Δt := by
  have hpw (ω : Ω) :
      discEnergy A.toLinearMap (toBilinLinearMap star) (P₁ ω) (Q₁ ω) (U₁ ω) (V₁ ω) =
        discEnergy A.toLinearMap (toBilinLinearMap star) (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) +
          ((-4 * C₂) * (⟪V₀ ω, η₂⟫ * ΔB₂ ω) - C₂ ^ 2 * ⟪η₂, η₂⟫ * ΔB₂ ω ^ 2 +
            (4 * C₁) * (⟪(A : F → F) (P₀ ω), η₁⟫ * ΔB₁ ω) -
            (4 * C₁) * (⟪(A : F → F) (Q₀ ω), η₁⟫ * ΔB₀ ω) +
            2 * C₁ ^ 2 * ⟪η₁, (A : F → F) η₁⟫ * (ΔB₀ ω ^ 2 + ΔB₁ ω ^ 2) +
            (4 * C₁) * (⟪U₀ ω, star (P₀ ω) η₁⟫ * ΔB₁ ω) -
            (4 * C₁) * (⟪U₀ ω, star (Q₀ ω) η₁⟫ * ΔB₀ ω) +
            (2 * C₁ ^ 2) * (⟪U₀ ω, star η₁ η₁⟫ * (ΔB₀ ω ^ 2 + ΔB₁ ω ^ 2))) := by
    have hs := cefdStochHalfStep_energy_pathwise A.toLinearMap (toBilinLinearMap star)
      hA hstar_comm (C₁ := C₁) (C₂ := C₂) (ΔB₀ := ΔB₀ ω) (ΔB₁ := ΔB₁ ω) (ΔB₂ := ΔB₂ ω)
      (η₁ := η₁) (η₂ := η₂) (P₀ := P₀ ω) (Q₀ := Q₀ ω) (U₀ := U₀ ω) (V₀ := V₀ ω)
      (Pbar := P₀ ω + (C₁ * ΔB₁ ω) • η₁) (Qbar := Q₀ ω - (C₁ * ΔB₀ ω) • η₁)
      (Ubar := U₀ ω) (Vbar := V₀ ω + ((1 / 2 : ℝ) * C₂ * ΔB₂ ω) • η₂) ⟨rfl, rfl, rfl, rfl⟩
    simp only [toBilinLinearMap_apply, ContinuousLinearMap.coe_coe] at hs
    rw [henergy_det ω, eq_add_of_sub_eq hs]; ring
  have hb0 := hNoise.memLp_zero.integrable_sq; have hb1 := hNoise.memLp_one.integrable_sq
  have hAP0 : Integrable (fun ω ↦ ⟪(A : F → F) (P₀ ω), η₁⟫) P := by
    simpa only [hA (P₀ _) η₁] using integrable_inner_const hState.memLp_P (A η₁)
  have hAQ0 : Integrable (fun ω ↦ ⟪(A : F → F) (Q₀ ω), η₁⟫) P := by
    simpa only [hA (Q₀ _) η₁] using integrable_inner_const hState.memLp_Q (A η₁)
  have ht1 := integral_state_mul_noise hNoise hState (f := fun z : F × F × F × F ↦ ⟪z.2.2.2, η₂⟫)
    (by fun_prop) (integrable_inner_const hState.memLp_V η₂)
    (g := fun b : ℝ × ℝ × ℝ ↦ b.2.2) (by fun_prop) (hNoise.memLp_two.integrable one_le_two)
  have ht3 := integral_state_mul_noise hNoise hState
    (f := fun z : F × F × F × F ↦ ⟪(A : F → F) z.1, η₁⟫) (by fun_prop) hAP0
    (g := fun b : ℝ × ℝ × ℝ ↦ b.2.1) (by fun_prop) (hNoise.memLp_one.integrable one_le_two)
  have ht4 := integral_state_mul_noise hNoise hState
    (f := fun z : F × F × F × F ↦ ⟪(A : F → F) z.2.1, η₁⟫) (by fun_prop) hAQ0
    (g := fun b : ℝ × ℝ × ℝ ↦ b.1) (by fun_prop) (hNoise.memLp_zero.integrable one_le_two)
  have ht6 := integral_state_mul_noise hNoise hState
    (f := fun z : F × F × F × F ↦ ⟪z.2.2.1, star z.1 η₁⟫) (by fun_prop)
    (integrable_inner_bilin_const star hState.memLp_U hState.memLp_P η₁)
    (g := fun b : ℝ × ℝ × ℝ ↦ b.2.1) (by fun_prop) (hNoise.memLp_one.integrable one_le_two)
  have ht7 := integral_state_mul_noise hNoise hState
    (f := fun z : F × F × F × F ↦ ⟪z.2.2.1, star z.2.1 η₁⟫) (by fun_prop)
    (integrable_inner_bilin_const star hState.memLp_U hState.memLp_Q η₁)
    (g := fun b : ℝ × ℝ × ℝ ↦ b.1) (by fun_prop) (hNoise.memLp_zero.integrable one_le_two)
  have ht8 := integral_state_mul_noise hNoise hState
    (f := fun z : F × F × F × F ↦ ⟪z.2.2.1, star η₁ η₁⟫) (by fun_prop)
    (integrable_inner_const hState.memLp_U (star η₁ η₁))
    (g := fun b : ℝ × ℝ × ℝ ↦ b.1 ^ 2 + b.2.1 ^ 2) (by fun_prop) (hb0.add hb1)
  dsimp only at ht1 ht3 ht4 ht6 ht7 ht8
  have hf1 := ht1.1.const_mul (-4 * C₂)
  have hf2 := hNoise.memLp_two.integrable_sq.const_mul (C₂ ^ 2 * ⟪η₂, η₂⟫)
  have hf3 := ht3.1.const_mul (4 * C₁); have hf4 := ht4.1.const_mul (4 * C₁)
  have hf5 := (hb0.add hb1).const_mul (2 * C₁ ^ 2 * ⟪η₁, (A : F → F) η₁⟫)
  have hf6 := ht6.1.const_mul (4 * C₁); have hf7 := ht7.1.const_mul (4 * C₁)
  have hf8 := ht8.1.const_mul (2 * C₁ ^ 2)
  have hi2 := hf1.sub hf2; have hi3 := hi2.add hf3; have hi4 := hi3.sub hf4
  have hi5 := hi4.add hf5; have hi6 := hi5.add hf6; have hi7 := hi6.sub hf7
  have heq : (fun ω ↦ discEnergy (↑A) (toBilinLinearMap star) (P₁ ω) (Q₁ ω) (U₁ ω) (V₁ ω)) =
      (fun ω ↦ discEnergy (↑A) (toBilinLinearMap star) (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω)) +
        ((((((((fun x ↦ -4 * C₂ * (⟪V₀ x, η₂⟫ * ΔB₂ x)) -
                fun x ↦ C₂ ^ 2 * ⟪η₂, η₂⟫ * ΔB₂ x ^ 2) +
              fun x ↦ 4 * C₁ * (⟪A (P₀ x), η₁⟫ * ΔB₁ x)) -
            fun x ↦ 4 * C₁ * (⟪A (Q₀ x), η₁⟫ * ΔB₀ x)) +
          fun x ↦ 2 * C₁ ^ 2 * ⟪η₁, A η₁⟫ * ((fun x ↦ ΔB₀ x ^ 2) + fun x ↦ ΔB₁ x ^ 2) x) +
        fun x ↦ 4 * C₁ * (⟪U₀ x, (star (P₀ x)) η₁⟫ * ΔB₁ x)) -
      fun x ↦ 4 * C₁ * (⟪U₀ x, (star (Q₀ x)) η₁⟫ * ΔB₀ x)) +
    fun x ↦ 2 * C₁ ^ 2 * (⟪U₀ x, (star η₁) η₁⟫ * (ΔB₀ x ^ 2 + ΔB₁ x ^ 2))) := funext hpw
  refine ⟨by rw [heq]; exact hH0_int.add (hi7.add hf8), ?_⟩
  have e0 := integral_add hH0_int (hi7.add hf8)
  have e1 := integral_add hi7 hf8; have e2 := integral_sub hi6 hf7
  have e3 := integral_add hi5 hf6; have e4 := integral_add hi4 hf5
  have e5 := integral_sub hi3 hf4; have e6 := integral_add hi2 hf3
  have e7 := integral_sub hf1 hf2
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, ht1.2, ht3.2, ht4.2, ht6.2,
    ht7.2, ht8.2, hNoise.integral_zero, hNoise.integral_one, hNoise.integral_two,
    integral_add hb0 hb1, hNoise.integral_sq_zero, hNoise.integral_sq_one,
    hNoise.integral_sq_two] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [integral_congr_ae (.of_forall hpw)]; linarith

/-- **Multi-step averaged charge evolution** on any real inner product space `(F, ⟪·, ·⟫)`. -/
theorem cefd_avg_charge_general {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {C₁ Δt : ℝ} {η₁ : F} {P_d Q_d U_d V_d : ℕ → Ω → F} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hState : ∀ k < n, IsStepStateIndep P (P_d k) (Q_d k) (U_d k) (V_d k)
      (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hcharge_det : ∀ k < n, ∀ ω : Ω,
      discCharge (P_d (k + 1) ω) (Q_d (k + 1) ω) =
        discCharge (P_d k ω + (C₁ * ΔB₁ k ω) • η₁) (Q_d k ω - (C₁ * ΔB₀ k ω) • η₁)) :
    ∫ ω, discCharge (P_d n ω) (Q_d n ω) ∂P =
      ∫ ω, discCharge (P_d 0 ω) (Q_d 0 ω) ∂P + 2 * C₁ ^ 2 * ⟪η₁, η₁⟫ * ((n : ℝ) * Δt) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := cefdStep_charge_expectation (hNoise k (Nat.lt_succ_self k))
      (hState k (Nat.lt_succ_self k)) (hcharge_det k (Nat.lt_succ_self k))
    have hprev := ih (fun j hj ↦ hNoise j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hState j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hcharge_det j (Nat.lt_succ_of_lt hj))
    push_cast; linarith

/-- **Multi-step averaged energy evolution** on any real inner product space `(F, ⟪·, ·⟫)`. -/
theorem cefd_avg_energy_general {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (A : F →L[ℝ] F) (star : F →L[ℝ] F →L[ℝ] F)
    (hA : ∀ x y : F, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : F, star x y = star y x)
    {C₁ C₂ Δt : ℝ} {η₁ η₂ : F} {P_d Q_d U_d V_d : ℕ → Ω → F} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hH0_int : Integrable (fun ω ↦
      discEnergy A.toLinearMap (toBilinLinearMap star) (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω)) P)
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hState : ∀ k < n, IsStepStateIndep P (P_d k) (Q_d k) (U_d k) (V_d k)
      (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (henergy_det : ∀ k < n, ∀ ω : Ω,
      discEnergy A.toLinearMap (toBilinLinearMap star)
        (P_d (k + 1) ω) (Q_d (k + 1) ω) (U_d (k + 1) ω) (V_d (k + 1) ω) =
      discEnergy A.toLinearMap (toBilinLinearMap star)
        (P_d k ω + (C₁ * ΔB₁ k ω) • η₁) (Q_d k ω - (C₁ * ΔB₀ k ω) • η₁)
        (U_d k ω) (V_d k ω + ((1 / 2 : ℝ) * C₂ * ΔB₂ k ω) • η₂)) :
    ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star)
        (P_d n ω) (Q_d n ω) (U_d n ω) (V_d n ω) ∂P =
      ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star)
          (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω) ∂P -
        C₂ ^ 2 * ⟪η₂, η₂⟫ * ((n : ℝ) * Δt) + 4 * C₁ ^ 2 * ⟪η₁, A η₁⟫ * ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 * ∑ k ∈ Finset.range n, (∫ ω, ⟪U_d k ω, star η₁ η₁⟫ ∂P) * Δt := by
  have hmain : ∀ m : ℕ, m ≤ n →
      Integrable (fun ω ↦ discEnergy A.toLinearMap (toBilinLinearMap star)
        (P_d m ω) (Q_d m ω) (U_d m ω) (V_d m ω)) P ∧
      ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star)
          (P_d m ω) (Q_d m ω) (U_d m ω) (V_d m ω) ∂P =
        ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star)
            (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω) ∂P -
          C₂ ^ 2 * ⟪η₂, η₂⟫ * ((m : ℝ) * Δt) + 4 * C₁ ^ 2 * ⟪η₁, A η₁⟫ * ((m : ℝ) * Δt) +
          4 * C₁ ^ 2 * ∑ k ∈ Finset.range m, (∫ ω, ⟪U_d k ω, star η₁ η₁⟫ ∂P) * Δt := by
    intro m; induction m with
    | zero => intro _; refine ⟨hH0_int, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hHk_int, heq_k⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hHk1_int, heq_step⟩ := cefdStep_energy_integrable_and_expectation A star
        hA hstar_comm (hNoise k hk) (hState k hk) hHk_int (henergy_det k hk)
      refine ⟨hHk1_int, ?_⟩; rw [Finset.sum_range_succ]; push_cast; linarith
  exact (hmain n le_rfl).2

/-- **Sharpness witness for literal Eq. (3.11c)**: replacing `½((ΔB₀)² + (ΔB₁)²)` in `V₁` by
its expectation `Δt` breaks exact averaged energy preservation (`A = 0`, `star x y = x * y`,
`C₁ = 1, C₂ = 0`, `Δt = 1`, `ΔB₀ = 2`, `ΔB₁ = 0`). -/
theorem not_cefdLiteralStep_avg_energy_evolution :
    ∃ (P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ : ℝ),
      IsCEFDLiteralStep (0 : ℝ →ₗ[ℝ] ℝ) (LinearMap.mul ℝ ℝ)
        1 0 1 2 0 0 1 0 P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ ∧
      discEnergy (0 : ℝ →ₗ[ℝ] ℝ) (LinearMap.mul ℝ ℝ) P₁ Q₁ U₁ V₁ ≠
        discEnergy (0 : ℝ →ₗ[ℝ] ℝ) (LinearMap.mul ℝ ℝ)
          (P₀ + (1 * 0) • (1 : ℝ)) (Q₀ - (1 * 2) • (1 : ℝ)) U₀
          (V₀ + ((1 / 2 : ℝ) * 0 * 0) • (0 : ℝ)) := by
  refine ⟨0, 0, 0, 0, 40 / 29, -42 / 29, 4 / 5, 4 / 5, ?_, ?_⟩
  · simp [IsCEFDLiteralStep, smul_eq_mul]; norm_num
  · simp only [discEnergy_def, LinearMap.zero_apply, LinearMap.mul_apply', RCLike.inner_apply,
      conj_trivial, mul_zero, zero_add, add_zero, sub_zero]; norm_num

end AbstractEngine

/-! ### 5. Remark 3.5: Midpoint Scheme Charge, Counterexample & Repair -/

section RemarkMSP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Raw midpoint scheme step (Eq. (3.15) of `SKGSAdd.tex`), which carries an extra factor of `½`
in front of `P₀ ⋆ P₀ + Q₀ ⋆ Q₀` in the `V`-update. -/
@[expose] def IsMSPRawStep (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (C₁ C₂ Δt ΔB₀ ΔB₁ ΔB₂ : ℝ) (η₁ η₂ P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ : E) : Prop :=
  P₁ = P₀ - Δt • (A ((1 / 2 : ℝ) • (Q₁ + Q₀)) + (1 / 4 : ℝ) • star (U₁ + U₀) (Q₁ + Q₀)) +
      (C₁ * ΔB₁) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₀) •
        (A η₁ + star ((1 / 2 : ℝ) • (U₁ + U₀)) η₁) ∧
    Q₁ = Q₀ + Δt • (A ((1 / 2 : ℝ) • (P₁ + P₀)) + (1 / 4 : ℝ) • star (U₁ + U₀) (P₁ + P₀)) -
      (C₁ * ΔB₀) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₁) •
        (A η₁ + star ((1 / 2 : ℝ) • (U₁ + U₀)) η₁) ∧
    V₁ = V₀ + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + U₀)) - (1 / 2 : ℝ) • (U₁ + U₀) +
        (1 / 2 : ℝ) • (star P₀ P₀ + star Q₀ Q₀)) +
      ((1 / 2 : ℝ) * C₂ * ΔB₂) • η₂ +
      ((1 / 2 : ℝ) * Δt) • ((C₁ * ΔB₁) • star P₀ η₁ - (C₁ * ΔB₀) • star Q₀ η₁ +
        (Δt * C₁ ^ 2) • star η₁ η₁) ∧
    U₁ = U₀ + Δt • (V₁ + V₀) + ((1 / 2 : ℝ) * Δt * C₂ * ΔB₂) • η₂

/-- Midpoint-corrected deterministic step `(Pbar, Qbar, Ubar, Vbar) ↦ (P₁, Q₁, U₁, V₁)` where the
nonlinear potential source is evaluated at `½(P₁ ⋆ P₁ + Pbar ⋆ Pbar + Q₁ ⋆ Q₁ + Qbar ⋆ Qbar)`
matching `½(U₁ + Ubar)`. -/
@[expose] def IsMSPCorrectedDetStep (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E) (Δt : ℝ)
    (Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ : E) : Prop :=
  P₁ = Pbar - Δt • (A ((1 / 2 : ℝ) • (Q₁ + Qbar)) +
      (1 / 2 : ℝ) • star ((1 / 2 : ℝ) • (U₁ + Ubar)) (Q₁ + Qbar)) ∧
    Q₁ = Qbar + Δt • (A ((1 / 2 : ℝ) • (P₁ + Pbar)) +
      (1 / 2 : ℝ) • star ((1 / 2 : ℝ) • (U₁ + Ubar)) (P₁ + Pbar)) ∧
    V₁ = Vbar + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + Ubar)) - (1 / 2 : ℝ) • (U₁ + Ubar) +
        (1 / 2 : ℝ) • (star P₁ P₁ + star Pbar Pbar + star Q₁ Q₁ + star Qbar Qbar)) ∧
    U₁ = Ubar + Δt • (V₁ + Vbar)

/-- Two-stage midpoint-corrected scheme `IsMSPCorrectedStep`: stochastic half-step
`IsCEFDStochHalfStep` followed by `IsMSPCorrectedDetStep`. -/
@[expose] def IsMSPCorrectedStep (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (C₁ C₂ Δt ΔB₀ ΔB₁ ΔB₂ : ℝ) (η₁ η₂ P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁ : E) : Prop :=
  ∃ Pbar Qbar Ubar Vbar : E,
    IsCEFDStochHalfStep C₁ C₂ ΔB₀ ΔB₁ ΔB₂ η₁ η₂ P₀ Q₀ U₀ V₀ Pbar Qbar Ubar Vbar ∧
    IsMSPCorrectedDetStep A star Δt Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁

/-- Pathwise discrete charge invariance on `IsMSPCorrectedDetStep`. -/
theorem mspCorrectedDetStep_charge_eq (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : E, star x y = star y x)
    (hstar_adj : ∀ x y z : E, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {Δt : ℝ} {Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ : E}
    (hstep : IsMSPCorrectedDetStep A star Δt Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁) :
    discCharge P₁ Q₁ = discCharge Pbar Qbar :=
  detPQStep_charge_eq A star hA hstar_comm hstar_adj Δt ((1 / 2 : ℝ) • (U₁ + Ubar))
    Pbar Qbar P₁ Q₁ hstep.1 hstep.2.1

/-- Pathwise discrete energy invariance on `IsMSPCorrectedDetStep`. -/
theorem mspCorrectedDetStep_energy_eq (A : E →ₗ[ℝ] E) (star : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : E, star x y = star y x)
    (hstar_adj : ∀ x y z : E, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {Δt : ℝ} {Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁ : E}
    (hstep : IsMSPCorrectedDetStep A star Δt Pbar Qbar Ubar Vbar P₁ Q₁ U₁ V₁) :
    discEnergy A star P₁ Q₁ U₁ V₁ = discEnergy A star Pbar Qbar Ubar Vbar := by
  have hV' : V₁ = Vbar + ((1 / 2 : ℝ) * Δt) •
      (A ((1 / 2 : ℝ) • (U₁ + Ubar)) - (1 / 2 : ℝ) • (U₁ + Ubar) +
        (1 / 2 : ℝ) • ((star P₁ P₁ + star Q₁ Q₁) + (star Pbar Pbar + star Qbar Qbar))) := by
    rw [hstep.2.2.1, show star P₁ P₁ + star Pbar Pbar + star Q₁ Q₁ + star Qbar Qbar =
      (star P₁ P₁ + star Q₁ Q₁) + (star Pbar Pbar + star Qbar Qbar) by abel]
  refine detStep_energy_eq_of_src A star hA hstar_comm hstar_adj
    hstep.1 hstep.2.1 hV' hstep.2.2.2 ?_
  have hU_sub : U₁ - Ubar = (2 * Δt) • ((1 / 2 : ℝ) • (V₁ + Vbar)) := by
    rw [hstep.2.2.2]; module
  have hpol :
      2 * (⟪U₁, star P₁ P₁ + star Q₁ Q₁⟫ - ⟪Ubar, star Pbar Pbar + star Qbar Qbar⟫) =
        ⟪U₁ + Ubar, (star P₁ P₁ + star Q₁ Q₁) - (star Pbar Pbar + star Qbar Qbar)⟫ +
        ⟪U₁ - Ubar, (star P₁ P₁ + star Q₁ Q₁) + (star Pbar Pbar + star Qbar Qbar)⟫ := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring
  rw [hpol, hU_sub]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm (V₁ + Vbar)]
  ring

/-- **Remark 3.5 (Charge preservation of raw `MSP`, Eq. (3.15))**:
Raw `MSP` preserves the discrete averaged charge evolution law
`𝔼[𝒩(P^n, Q^n)] = 𝔼[𝒩(P^0, Q^0)] + 2 C₁² ‖η₁‖² n Δt`. -/
theorem mspRaw_avg_charge_evolution {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (A : F →ₗ[ℝ] F) (star : F →ₗ[ℝ] F →ₗ[ℝ] F)
    (hA : ∀ x y : F, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : F, star x y = star y x)
    (hstar_adj : ∀ x y z : F, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {C₁ C₂ Δt : ℝ} {η₁ η₂ : F} {P_d Q_d U_d V_d : ℕ → Ω → F} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hState : ∀ k < n, IsStepStateIndep P (P_d k) (Q_d k) (U_d k) (V_d k)
      (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hstep : ∀ k < n, ∀ ω : Ω, IsMSPRawStep A star C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω)
      η₁ η₂ (P_d k ω) (Q_d k ω) (U_d k ω) (V_d k ω)
      (P_d (k + 1) ω) (Q_d (k + 1) ω) (U_d (k + 1) ω) (V_d (k + 1) ω)) :
    ∫ ω, discCharge (P_d n ω) (Q_d n ω) ∂P =
      ∫ ω, discCharge (P_d 0 ω) (Q_d 0 ω) ∂P + 2 * C₁ ^ 2 * ⟪η₁, η₁⟫ * ((n : ℝ) * Δt) := by
  refine cefd_avg_charge_general hNoise hState fun k hk ω ↦ ?_
  obtain ⟨hP_eq, hQ_eq, _, _⟩ := hstep k hk ω
  apply detPQStep_charge_eq A star hA hstar_comm hstar_adj Δt
    ((1 / 2 : ℝ) • (U_d (k + 1) ω + U_d k ω))
  · simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_add, smul_sub, smul_smul] at hP_eq ⊢; rw [hP_eq]; module
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add, smul_smul] at hQ_eq ⊢; rw [hQ_eq]; module


/-- **Remark 3.5 (Charge preservation of midpoint-corrected `MSP`)**:
The midpoint-corrected scheme `IsMSPCorrectedStep` preserves the discrete averaged charge
evolution law. -/
theorem mspCorrected_avg_charge_evolution {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : F →ₗ[ℝ] F) (star : F →ₗ[ℝ] F →ₗ[ℝ] F)
    (hA : ∀ x y : F, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : F, star x y = star y x)
    (hstar_adj : ∀ x y z : F, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {C₁ C₂ Δt : ℝ} {η₁ η₂ : F} {P_d Q_d U_d V_d : ℕ → Ω → F} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hState : ∀ k < n, IsStepStateIndep P (P_d k) (Q_d k) (U_d k) (V_d k)
      (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hstep : ∀ k < n, ∀ ω : Ω, IsMSPCorrectedStep A star C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω)
      η₁ η₂ (P_d k ω) (Q_d k ω) (U_d k ω) (V_d k ω)
      (P_d (k + 1) ω) (Q_d (k + 1) ω) (U_d (k + 1) ω) (V_d (k + 1) ω)) :
    ∫ ω, discCharge (P_d n ω) (Q_d n ω) ∂P =
      ∫ ω, discCharge (P_d 0 ω) (Q_d 0 ω) ∂P + 2 * C₁ ^ 2 * ⟪η₁, η₁⟫ * ((n : ℝ) * Δt) := by
  refine cefd_avg_charge_general hNoise hState fun k hk ω ↦ ?_
  obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hdet⟩ := hstep k hk ω
  exact mspCorrectedDetStep_charge_eq A star hA hstar_comm hstar_adj hdet

/-- **Remark 3.5 (Energy preservation of midpoint-corrected `MSP`)**:
Replacing `(1/2) * (P_{n-1}² + Q_{n-1}²)` by the true midpoint
`(1/2) * (P_n² + Pbar_n² + Q_n² + Qbar_n²)` (`IsMSPCorrectedStep`) restores exact discrete
averaged energy preservation. -/
theorem mspCorrected_avg_energy_evolution {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (A : F →L[ℝ] F) (star : F →L[ℝ] F →L[ℝ] F)
    (hA : ∀ x y : F, ⟪x, A y⟫ = ⟪A x, y⟫) (hstar_comm : ∀ x y : F, star x y = star y x)
    (hstar_adj : ∀ x y z : F, ⟪x, star y z⟫ = ⟪star x y, z⟫)
    {C₁ C₂ Δt : ℝ} {η₁ η₂ : F} {P_d Q_d U_d V_d : ℕ → Ω → F} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hH0_int : Integrable (fun ω ↦
      discEnergy A.toLinearMap (toBilinLinearMap star) (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω)) P)
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hState : ∀ k < n, IsStepStateIndep P (P_d k) (Q_d k) (U_d k) (V_d k)
      (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hstep : ∀ k < n, ∀ ω : Ω, IsMSPCorrectedStep A.toLinearMap (toBilinLinearMap star)
      C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω) η₁ η₂
      (P_d k ω) (Q_d k ω) (U_d k ω) (V_d k ω)
      (P_d (k + 1) ω) (Q_d (k + 1) ω) (U_d (k + 1) ω) (V_d (k + 1) ω)) :
    ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star)
        (P_d n ω) (Q_d n ω) (U_d n ω) (V_d n ω) ∂P =
      ∫ ω, discEnergy A.toLinearMap (toBilinLinearMap star)
          (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω) ∂P -
        C₂ ^ 2 * ⟪η₂, η₂⟫ * ((n : ℝ) * Δt) + 4 * C₁ ^ 2 * ⟪η₁, A η₁⟫ * ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 * ∑ k ∈ Finset.range n, (∫ ω, ⟪U_d k ω, star η₁ η₁⟫ ∂P) * Δt := by
  refine cefd_avg_energy_general A star hA hstar_comm hH0_int hNoise hState fun k hk ω ↦ ?_
  obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hdet⟩ := hstep k hk ω
  exact mspCorrectedDetStep_energy_eq A.toLinearMap (toBilinLinearMap star)
    hA hstar_comm hstar_adj hdet

end RemarkMSP

end Papers.arxiv_2305_05117
