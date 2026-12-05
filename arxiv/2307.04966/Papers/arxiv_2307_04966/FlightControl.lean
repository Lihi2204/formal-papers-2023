module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04966.SpecialRegimes
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FinCases

/-!
# Boeing-747 Flight Control, Adversarial Minimax & Benchmark Non-Causality (`sec::exp`)

Formalizes Section V (`sec::exp`, `main.tex:536–634`) of `arXiv:2307.04966v1` and the `main.tex:155`
non-causality counterexample for the optimal Frobenius benchmark controller $K_0$:
- **Section V-A (`subsec::flight`, `main.tex:537–596`)**: Boeing-747 longitudinal flight control
  state-space matrices `(boeing747A, boeing747B, boeing747C)` ($n = 4, m = 2, p = 2$, horizon
  $N = 10$), lifted operators `(boeing747F, boeing747G, boeing747J, boeing747L)`, standard Gaussian
  nominal distribution `boeing747NominalDist = N(0, I)`, and joint intended-domain well-posedness /
  main-theorem instantiation (`boeing747_drRoMf_wellPosed`, `boeing747_radiusGrid_instantiation`).
- **Section V-B (`main.tex:598–634`)**: Existence of a worst-case adversarial distribution $P_c \in
  \mathcal{P}$ for any causal controller $K_c$ (`exists_worstCase_adversarial_dist`), the 4-step
  minimax saddle-point inequality chain `eq. (605)–(609)`
  (`adversarial_regret_saddle_inequalities`), empirical dominance under
  $P_{\mathrm{DR\text{-}RO\text{-}MF}}$ implying the validated adversarial gap
  `eq. (615) → (620), (625)` (`adversarial_empirical_dominance_implies_gap`), and the relative
  percentage regret reduction formula `eq::perc` (`relativeRegretReductionPct`,
  `relativeRegretReductionPct_nonneg`).
- **Source erratum (`main.tex:155`)**: Explicit $N = 2, n = m = p = 1$ strictly causal LTI
  state-space system ($A = B = C = [1]$) where `noncausalK0 F G J L` has strictly nonzero
  upper-triangular $(0, 1)$ block $-1/3 \neq 0$, proving `¬ IsCausalController (noncausalK0 ...)`
  (`noncausalK0_not_causal_counterexample`).

## Main declarations

- `multivariateGaussian_zero_one_ac_volume`, `hasFiniteMoment_two_multivariateGaussian_zero_one`,
  `secondMomentMatrix_multivariateGaussian_zero_one`
- `boeing747A`, `boeing747B`, `boeing747C`, `boeing747Horizon`, `boeing747F`, `boeing747G`,
  `boeing747J`, `boeing747L`, `boeing747NominalDist`, `boeing747RadiusGrid`
- `boeing747_operators_strictlyCausal_and_nontrivial`, `boeing747_drRoMf_wellPosed`,
  `boeing747_radiusGrid_instantiation`
- `IsWorstCaseAdversarialDist`, `exists_worstCase_adversarial_dist`,
  `adversarial_regret_saddle_inequalities`, `adversarial_empirical_dominance_implies_gap`,
  `relativeRegretReductionPct`, `relativeRegretReductionPct_nonneg`
- `noncausalK0_not_causal_counterexample`

## Source correspondence

- `main.tex:537–566` (`subsec::flight`, Boeing-747 flight control setup): `boeing747A`,
  `boeing747B`, `boeing747C`, `boeing747Horizon`, `boeing747F`, `boeing747G`, `boeing747J`,
  `boeing747L`, `boeing747NominalDist`, `boeing747RadiusGrid`,
  `boeing747_operators_strictlyCausal_and_nontrivial`, `boeing747_drRoMf_wellPosed`,
  `boeing747_radiusGrid_instantiation`.
- `main.tex:598–634` (`eq:adversarial`, `eq:theoretical_exp`, `eq:gap`, `eq::perc`):
  `IsWorstCaseAdversarialDist`, `exists_worstCase_adversarial_dist`,
  `adversarial_regret_saddle_inequalities`, `adversarial_empirical_dominance_implies_gap`,
  `relativeRegretReductionPct`, `relativeRegretReductionPct_nonneg`.

## Formalization notes

- `main.tex:155` writes *"Given a noncausal controller $K_0 \!\in\! \cal K$, we define the regret
  as:"*, placing the noncausal Frobenius benchmark $K_0$ inside the causal controller class
  $\mathcal{K}$; `noncausalK0_not_causal_counterexample` disproves $K_0 \in \mathcal{K}$ on an
  explicit $N = 2$ strictly causal LTI state-space system.
-/

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Standard Gaussian Nominal Distribution Properties ($P_0 = \mathcal{N}(0, I)$) -/

section StandardGaussianNominal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard multivariate Gaussian $\mathcal{N}(0, I)$ is absolutely continuous with respect to
Lebesgue `volume`. -/
theorem multivariateGaussian_zero_one_ac_volume :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) ≪ volume := by
  rw [show (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1) from
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
  exact withDensity_absolutelyContinuous _ _

/-- Standard multivariate Gaussian $\mathcal{N}(0, I)$ has finite second moment. -/
theorem hasFiniteMoment_two_multivariateGaussian_zero_one :
    TauCeti.HasFiniteMoment 2 (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) := by
  let P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  have hmem : MemLp id 2 P₀ := ProbabilityTheory.IsGaussian.memLp_two_id
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
    (measurable_const.edist measurable_id).aestronglyMeasurable]
  exact hmem.congr_eNorm (measurable_const.edist measurable_id).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])

/-- Standard multivariate Gaussian $\mathcal{N}(0, I)$ has identity second-moment matrix
$M_0 = \mathbb{E}[z z^T] = I$. -/
theorem secondMomentMatrix_multivariateGaussian_zero_one :
    secondMomentMatrix (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1) id = 1 := by
  let P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  have hmem : MemLp id 2 P₀ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hmean : ∫ z : EuclideanSpace ℝ ι, id z ∂P₀ = 0 := by
    ext i
    have hi : Integrable (fun z : EuclideanSpace ℝ ι ↦ z) P₀ := hmem.integrable one_le_two
    have heval := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hi
    change (∫ z : EuclideanSpace ℝ ι, z ∂P₀) i = 0
    have hproj : (EuclideanSpace.proj i) (∫ z : EuclideanSpace ℝ ι, z ∂P₀) =
        (∫ z : EuclideanSpace ℝ ι, z ∂P₀) i := rfl
    rw [← hproj, ← heval]
    have h0 := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) i
    simpa [P₀] using h0
  rw [secondMomentMatrix_eq_covMatrix_add_outer hmem, Measure.map_id, hmean]
  have hcov : TauCeti.covMatrix P₀ = 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef
  have houter :
      Matrix.vecMulVec (0 : EuclideanSpace ℝ ι).ofLp (0 : EuclideanSpace ℝ ι).ofLp = 0 := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [hcov, houter, add_zero]

end StandardGaussianNominal

/-! ### Section V-A: Boeing-747 Longitudinal Flight Control (`subsec::flight`) -/

section Boeing747FlightControl

/-- Boeing-747 linearized longitudinal state matrix $A \in \mathbb{R}^{4 \times 4}$
(`main.tex:541–546`). -/
def boeing747A : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0.9801, 0.0003, -0.0980, 0.0038],
              ![-0.3868, 0.9071, 0.0471, -0.0008],
              ![0.1591, -0.0015, 0.9691, 0.0003],
              ![-0.0198, 0.0958, 0.0021, 1.000]]

/-- Boeing-747 linearized longitudinal input matrix $B \in \mathbb{R}^{4 \times 2}$
(`main.tex:547–552`). -/
def boeing747B : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![-0.0001, 0.0058],
              ![0.0296, 0.0153],
              ![0.0012, -0.0908],
              ![0.0015, 0.0008]]

/-- Boeing-747 measurement matrix $C \in \mathbb{R}^{2 \times 4}$ (`main.tex:553–556`). -/
def boeing747C : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
              ![0, 0, 0, 1]]

/-- Boeing-747 planning horizon $N = 10$ (`main.tex:560`). -/
abbrev boeing747Horizon : ℕ := 10

/-- Lifted state-input operator $F \in \mathbb{R}^{40 \times 20}$ for Boeing 747 (`N = 10`). -/
def boeing747F : Matrix (Fin 10 × Fin 4) (Fin 10 × Fin 2) ℝ :=
  stateInputOp 10 boeing747A boeing747B

/-- Lifted state-disturbance operator $G \in \mathbb{R}^{40 \times 40}$ for Boeing 747
(`N = 10`). -/
def boeing747G : Matrix (Fin 10 × Fin 4) (Fin 10 × Fin 4) ℝ :=
  stateDisturbanceOp 10 boeing747A

/-- Lifted measurement-input operator $J \in \mathbb{R}^{20 \times 20}$ for Boeing 747
(`N = 10`). -/
def boeing747J : Matrix (Fin 10 × Fin 2) (Fin 10 × Fin 2) ℝ :=
  measInputOp 10 boeing747A boeing747B boeing747C

/-- Lifted measurement-disturbance operator $L \in \mathbb{R}^{20 \times 40}$ for Boeing 747
(`N = 10`). -/
def boeing747L : Matrix (Fin 10 × Fin 2) (Fin 10 × Fin 4) ℝ :=
  measDisturbanceOp 10 boeing747A boeing747C

/-- Nominal joint disturbance distribution $P_0 = \mathcal{N}(0, I_{60})$ for Boeing 747
(`main.tex:560`). -/
def boeing747NominalDist : Measure (DistSpace 10 4 2) :=
  multivariateGaussian 0 1

/-- Set of 13 Wasserstein radii evaluated in the Boeing-747 flight control experiments
(`main.tex:562`). -/
def boeing747RadiusGrid : Finset ℝ :=
  {0, 0.2, 0.4, 0.6, 0.8, 1, 1.5, 2, 4, 8, 16, 32, 126}

/-- Non-degeneracy of the Boeing-747 model: `boeing747B` and `boeing747C` are nonzero and the
lifted operators `(boeing747F, boeing747G, boeing747J, boeing747L)` are all strictly causal. -/
theorem boeing747_operators_strictlyCausal_and_nontrivial :
    boeing747B ≠ 0 ∧
    boeing747C ≠ 0 ∧
    boeing747F.IsStrictBlockLowerTriangular ∧
    boeing747G.IsStrictBlockLowerTriangular ∧
    boeing747J.IsStrictBlockLowerTriangular ∧
    boeing747L.IsStrictBlockLowerTriangular := by
  refine ⟨?_, ?_,
    isStrictBlockLowerTriangular_stateInputOp 10 boeing747A boeing747B,
    isStrictBlockLowerTriangular_stateDisturbanceOp 10 boeing747A,
    isStrictBlockLowerTriangular_measInputOp 10 boeing747A boeing747B boeing747C,
    isStrictBlockLowerTriangular_measDisturbanceOp 10 boeing747A boeing747C⟩
  · intro hB
    have h01 : boeing747B 0 1 = 0 := by rw [hB]; rfl
    norm_num [boeing747B] at h01
  · intro hC
    have h00 : boeing747C 0 0 = 0 := by rw [hC]; rfl
    norm_num [boeing747C] at h00

private lemma boeing747_maxEigenvalue_regretMat_zero_pos :
    0 < (isHermitian_regretMat boeing747F boeing747G boeing747J boeing747L 0).maxEigenvalue := by
  rw [maxEigenvalue_regretMat_pos_iff_nehariZ_ne_zero]
  have hE0 : youlaE boeing747J 0 = 0 := by simp [youlaE_def]
  rw [hE0]
  intro hZ0
  have hW0 : nehariW boeing747F boeing747G boeing747L = 0 := by
    rw [nehariZ_def, Matrix.mul_zero, Matrix.zero_mul, zero_sub, neg_eq_zero] at hZ0
    exact hZ0
  have hFGL0 : boeing747Fᵀ * boeing747G * boeing747Lᵀ = 0 := by
    have hdetT : IsUnit (factorT boeing747F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorT boeing747F)
    have hdetU : IsUnit (factorU boeing747L).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorU boeing747L)
    have hdetTT : IsUnit (factorT boeing747F)ᵀ.det := by
      rw [Matrix.det_transpose]; exact hdetT
    have hdetUT : IsUnit (factorU boeing747L)ᵀ.det := by
      rw [Matrix.det_transpose]; exact hdetU
    have hmul : (factorT boeing747F)ᵀ * (nehariW boeing747F boeing747G boeing747L) *
        (factorU boeing747L)ᵀ = -(boeing747Fᵀ * boeing747G * boeing747Lᵀ) := by
      rw [nehariW_def]
      calc (factorT boeing747F)ᵀ *
            (-((factorT boeing747F)⁻¹)ᵀ * boeing747Fᵀ * boeing747G * boeing747Lᵀ *
              ((factorU boeing747L)⁻¹)ᵀ) * (factorU boeing747L)ᵀ
          = -(((factorT boeing747F)ᵀ * (factorT boeing747F)ᵀ⁻¹) *
              (boeing747Fᵀ * boeing747G * boeing747Lᵀ) *
              ((factorU boeing747L)ᵀ⁻¹ * (factorU boeing747L)ᵀ)) := by
              simp only [Matrix.transpose_nonsing_inv, Matrix.mul_neg, Matrix.neg_mul,
                Matrix.mul_assoc]
        _ = -(boeing747Fᵀ * boeing747G * boeing747Lᵀ) := by
              rw [Matrix.mul_nonsing_inv _ hdetTT, Matrix.nonsing_inv_mul _ hdetUT,
                Matrix.one_mul, Matrix.mul_one]
    rw [hW0, Matrix.mul_zero, Matrix.zero_mul] at hmul
    exact neg_eq_zero.mp hmul.symm
  have h0 : (boeing747Fᵀ * boeing747G * boeing747Lᵀ)
      ((8 : Fin 10), (0 : Fin 2)) ((1 : Fin 10), (0 : Fin 2)) = 0 := by
    rw [hFGL0]
    rfl
  have hnonzero : (boeing747Fᵀ * boeing747G * boeing747Lᵀ)
      ((8 : Fin 10), (0 : Fin 2)) ((1 : Fin 10), (0 : Fin 2)) ≠ 0 := by
    let A2 : Matrix (Fin 4) (Fin 4) ℝ := boeing747A * boeing747A
    let A4 : Matrix (Fin 4) (Fin 4) ℝ := A2 * A2
    let A8 : Matrix (Fin 4) (Fin 4) ℝ := A4 * A4
    have hpow8 : boeing747A ^ 8 = A8 := by
      simp [A8, A4, A2, pow_succ, Matrix.mul_assoc]
    have hFG : ∀ i : Fin 4,
        (boeing747Fᵀ * boeing747G) ((8 : Fin 10), (0 : Fin 2)) ((0 : Fin 10), i) =
          (boeing747Bᵀ * A8) (0 : Fin 2) i := fun i ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hsingle : (∑ t : Fin 10, ∑ k : Fin 4,
          boeing747Fᵀ ((8 : Fin 10), (0 : Fin 2)) (t, k) *
            boeing747G (t, k) ((0 : Fin 10), i)) =
          ∑ k : Fin 4, boeing747Fᵀ ((8 : Fin 10), (0 : Fin 2)) ((9 : Fin 10), k) *
            boeing747G ((9 : Fin 10), k) ((0 : Fin 10), i) := by
        refine Finset.sum_eq_single (9 : Fin 10) ?_ (by simp)
        intro t _ ht9
        have ht : ¬ 8 < t.val := by omega
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hF : boeing747F (t, k) ((8 : Fin 10), (0 : Fin 2)) = 0 := by
          simp [boeing747F, stateInputOp_apply, ht]
        simp [Matrix.transpose_apply, hF]
      rw [hsingle, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hF9 : boeing747F ((9 : Fin 10), k) ((8 : Fin 10), (0 : Fin 2)) =
          boeing747B k (0 : Fin 2) := by
        simp [boeing747F, stateInputOp_apply]
      have hG9 : boeing747G ((9 : Fin 10), k) ((0 : Fin 10), i) = A8 k i := by
        simp [boeing747G, stateDisturbanceOp_apply, hpow8]
      rw [Matrix.transpose_apply, Matrix.transpose_apply, hF9, hG9]
    have hprod_eq : (boeing747Fᵀ * boeing747G * boeing747Lᵀ)
        ((8 : Fin 10), (0 : Fin 2)) ((1 : Fin 10), (0 : Fin 2)) =
        (boeing747Bᵀ * A8) (0 : Fin 2) (0 : Fin 4) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hsingle : (∑ τ : Fin 10, ∑ i : Fin 4,
          (boeing747Fᵀ * boeing747G) ((8 : Fin 10), (0 : Fin 2)) (τ, i) *
            boeing747Lᵀ (τ, i) ((1 : Fin 10), (0 : Fin 2))) =
          ∑ i : Fin 4, (boeing747Fᵀ * boeing747G) ((8 : Fin 10), (0 : Fin 2)) ((0 : Fin 10), i) *
            boeing747Lᵀ ((0 : Fin 10), i) ((1 : Fin 10), (0 : Fin 2)) := by
        refine Finset.sum_eq_single (0 : Fin 10) ?_ (by simp)
        intro τ _ hτ0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hL : boeing747L ((1 : Fin 10), (0 : Fin 2)) (τ, i) = 0 := by
          simp [boeing747L, measDisturbanceOp_apply, hτ0]
        simp [Matrix.transpose_apply, hL]
      rw [hsingle, Fin.sum_univ_four]
      have hL0 : ∀ i : Fin 4,
          boeing747L ((1 : Fin 10), (0 : Fin 2)) ((0 : Fin 10), i) =
            boeing747C (0 : Fin 2) i := fun i ↦ by
        simp [boeing747L, measDisturbanceOp_apply]
      simp [Matrix.transpose_apply, hL0, hFG, boeing747C]
    rw [hprod_eq]
    norm_num [A8, A4, A2, boeing747A, boeing747B, Matrix.mul_apply, Fin.sum_univ_four]
  exact hnonzero h0

/-- **Joint intended-domain non-vacuity & well-posedness on Boeing 747 (`subsec::flight`)**:
the concrete Boeing-747 longitudinal flight control problem ($N = 10, n = 4, m = 2, p = 2$,
$P_0 = \mathcal{N}(0, I_{60})$) satisfies every hypothesis of `thm::SDQO`, `eq::finalpb`, and the
`sub::special` limiting regimes:
1. $J$ is strictly causal, $P_0 \ll \mathrm{vol}$, $P_0$ is a probability measure with finite
   second moment and $M_0 = I_{60}$, and $\lambda_{\max}(\mathcal{C}_0) > 0$;
2. for every $r > 0$, the tractable SDP feasible set is nonempty and `drRoMfValue` equals
   `tractableSdpValue`;
3. at $r = 0$ (and as $r \to 0^+$), `drRoMfValue` equals the nominal LQG value minus
   $\mathrm{Tr}(T_{K_0}^T T_{K_0})$;
4. as $r \to \infty$, `drRoMfValue ... r / r ^ 2` converges to `roMfValue`. -/
theorem boeing747_drRoMf_wellPosed :
    boeing747J.IsStrictBlockLowerTriangular ∧
    boeing747NominalDist ≪ volume ∧
    IsProbabilityMeasure boeing747NominalDist ∧
    TauCeti.HasFiniteMoment 2 boeing747NominalDist ∧
    secondMomentMatrix boeing747NominalDist id = 1 ∧
    0 < (isHermitian_regretMat boeing747F boeing747G boeing747J boeing747L 0).maxEigenvalue ∧
    (∀ r : ℝ, 0 < r →
      (∃ Y γ X, IsTractableSdpFeasible boeing747F boeing747G boeing747L Y γ X) ∧
      drRoMfValue boeing747F boeing747G boeing747J boeing747L boeing747NominalDist r =
        tractableSdpValue boeing747F boeing747G boeing747L r) ∧
    drRoMfValue boeing747F boeing747G boeing747J boeing747L boeing747NominalDist 0 =
      sInf { val : ℝ | ∃ K : Matrix (Fin 10 × Fin 2) (Fin 10 × Fin 2) ℝ,
        IsCausalController K ∧
        val = ∫ z, closedLoopCost boeing747F boeing747G boeing747J boeing747L K
          (jointFst z) (jointSnd z) ∂boeing747NominalDist } -
      ((benchmarkTransferOp boeing747F boeing747G boeing747L)ᵀ *
        benchmarkTransferOp boeing747F boeing747G boeing747L).trace ∧
    Tendsto (drRoMfValue boeing747F boeing747G boeing747J boeing747L boeing747NominalDist)
      (𝓝[≥] 0)
      (𝓝 (drRoMfValue boeing747F boeing747G boeing747J boeing747L boeing747NominalDist 0)) ∧
    Tendsto (fun r : ℝ ↦
      drRoMfValue boeing747F boeing747G boeing747J boeing747L boeing747NominalDist r / r ^ 2)
      atTop (𝓝 (roMfValue boeing747F boeing747G boeing747J boeing747L)) := by
  have hJ : boeing747J.IsStrictBlockLowerTriangular :=
    isStrictBlockLowerTriangular_measInputOp 10 boeing747A boeing747B boeing747C
  have hac : boeing747NominalDist ≪ volume :=
    multivariateGaussian_zero_one_ac_volume
  have hprob : IsProbabilityMeasure boeing747NominalDist := by
    dsimp [boeing747NominalDist]
    infer_instance
  have hfin : TauCeti.HasFiniteMoment 2 boeing747NominalDist :=
    hasFiniteMoment_two_multivariateGaussian_zero_one
  have hmom : secondMomentMatrix boeing747NominalDist id = 1 :=
    secondMomentMatrix_multivariateGaussian_zero_one
  refine ⟨hJ, hac, hprob, hfin, hmom, boeing747_maxEigenvalue_regretMat_zero_pos, ?_, ?_,
    tendsto_drRoMfValue_nhdsWithin_zero boeing747F boeing747G boeing747J boeing747L hfin,
    tendsto_drRoMfValue_div_sq_atTop boeing747F boeing747G boeing747J boeing747L hac hfin⟩
  · intro r hr
    refine ⟨?_, drRoMfValue_eq_tractableSdp boeing747F boeing747G hJ boeing747L hac hfin hmom hr⟩
    let γ₀ :=
      (isHermitian_regretMat boeing747F boeing747G boeing747J boeing747L 0).maxEigenvalue + 1
    have hγ₀ : 0 < γ₀ := by
      linarith [maxEigenvalue_regretMat_nonneg boeing747F boeing747G boeing747J boeing747L 0]
    have hD₀ : (γ₀ • (1 : Matrix (JointIdx 10 4 2) (JointIdx 10 4 2) ℝ) -
        regretMat boeing747F boeing747G boeing747J boeing747L 0).PosDef :=
      (posDef_gamma_smul_one_sub_iff
        (isHermitian_regretMat boeing747F boeing747G boeing747J boeing747L 0)).mpr (by linarith)
    have hDbar₀ : (γ₀ • (1 : Matrix (JointIdx 10 4 2) (JointIdx 10 4 2) ℝ) -
        transformedRegretMat boeing747F boeing747G boeing747J boeing747L 0).PosDef :=
      (posDef_gamma_sub_transformedRegretMat_iff_regretMat
        boeing747F boeing747G boeing747J boeing747L 0 γ₀).mpr hD₀
    let E₀ := youlaE boeing747J 0
    let Y₀ := nehariY boeing747F boeing747G boeing747L hγ₀ E₀
    let X₀ := γ₀ ^ 2 • (γ₀ • (1 : Matrix (JointIdx 10 4 2) (JointIdx 10 4 2) ℝ) -
      transformedRegretMat boeing747F boeing747G boeing747J boeing747L 0)⁻¹
    have hE₀_c : IsCausalController E₀ :=
      isCausalController_youlaE hJ Matrix.isBlockLowerTriangular_zero
    have hY₀_c : IsCausalController Y₀ :=
      (isCausalController_nehariY_iff boeing747F boeing747G boeing747L hγ₀ E₀).mpr hE₀_c
    have hX₀_psd : X₀.PosSemidef := hDbar₀.inv.posSemidef.smul (sq_nonneg γ₀)
    have hnorm := (posDef_gamma_sub_transformedRegretMat_iff
      boeing747F boeing747G boeing747J boeing747L 0 hγ₀).mp hDbar₀
    have hcontr : (nehariContractionLmi boeing747F boeing747G boeing747L hγ₀ Y₀).PosDef :=
      (posDef_nehariContractionLmi_iff boeing747F boeing747G boeing747L hγ₀ Y₀).mpr hnorm
    have hZ_sub : (nehariFactorM boeing747F boeing747G boeing747L hγ₀)⁻¹ * Y₀ +
        nehariH boeing747F boeing747G boeing747L hγ₀ =
        nehariZ boeing747F boeing747G boeing747L E₀ := by
      rw [← nehariZ_youlaOfNehari_eq boeing747F boeing747G boeing747L hγ₀ Y₀,
        youlaOfNehari_nehariY]
    have hlmi5 : (tractableSdpLmi boeing747F boeing747G boeing747L hγ₀ Y₀ X₀).PosSemidef := by
      rw [tractableSdpLmi_def, hZ_sub, posSemidef_drRoMfLmi5_iff_epigraph]
      have hlmi4_eq : drRoMfEpigraphLmi4 (nehariP boeing747F boeing747G boeing747L)
          (nehariZ boeing747F boeing747G boeing747L E₀) γ₀ X₀ =
          Matrix.fromBlocks X₀ (γ₀ • 1) (γ₀ • 1)
            (γ₀ • (1 : Matrix (JointIdx 10 4 2) (JointIdx 10 4 2) ℝ) -
              transformedRegretMat boeing747F boeing747G boeing747J boeing747L 0) := by
        rw [drRoMfEpigraphLmi4_def, gamma_sub_transformedRegretMat_eq_fromBlocks]
      rw [hlmi4_eq, posSemidef_epigraph_iff_schur X₀ hDbar₀ γ₀]
      simpa [X₀] using Matrix.PosSemidef.zero
    exact ⟨Y₀, γ₀, X₀, hγ₀, hY₀_c, hX₀_psd, hlmi5, hcontr⟩
  · have hzero := drRoMfValue_zero_radius_eq_lqg_sub_benchmark
      boeing747F boeing747G boeing747J boeing747L hfin
    rwa [hmom, Matrix.mul_one] at hzero

/-- Every positive radius in `boeing747RadiusGrid` (`{0.2, 0.4, ..., 126}`, `main.tex:562`)
satisfies exact SDP equivalence `drRoMfValue = tractableSdpValue`. -/
theorem boeing747_radiusGrid_instantiation :
    ∀ r ∈ boeing747RadiusGrid, r ≠ 0 →
      drRoMfValue boeing747F boeing747G boeing747J boeing747L boeing747NominalDist r =
        tractableSdpValue boeing747F boeing747G boeing747L r := by
  intro r hr hne
  have hr_pos : 0 < r := by
    simp only [boeing747RadiusGrid, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals norm_num
  exact (boeing747_drRoMf_wellPosed.2.2.2.2.2.2.1 r hr_pos).2

end Boeing747FlightControl

/-! ### Section V-B: Performance Under Adversarially Chosen Distribution (`main.tex:598–634`) -/

section AdversarialPerformance

variable {N n m p : ℕ}

/-- Predicate stating that `Pc ∈ wassersteinBall P₀ r` is a worst-case adversarial distribution for
controller `Kc` (`eq:adversarial`, `main.tex:601`):
$P_c \in \arg\max_{P \in \mathcal{P}} \mathbb{E}_P[R(K_c, w, v)]$. -/
def IsWorstCaseAdversarialDist (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ)
    (Kc : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (Pc : Measure (DistSpace N n p)) : Prop :=
  Pc ∈ wassersteinBall P₀ r ∧
  ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc = drRoMfWorstCase F G J L P₀ r Kc ∧
  ∀ P ∈ wassersteinBall P₀ r,
    ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂P ≤
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc

theorem isWorstCaseAdversarialDist_iff (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ)
    (Kc : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (Pc : Measure (DistSpace N n p)) :
    IsWorstCaseAdversarialDist F G J L P₀ r Kc Pc ↔
      Pc ∈ wassersteinBall P₀ r ∧
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc = drRoMfWorstCase F G J L P₀ r Kc ∧
      ∀ P ∈ wassersteinBall P₀ r,
        ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂P ≤
          ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc := Iff.rfl

/-- Relative percentage reduction in expected regret when deploying $K_{\mathrm{dr}}$ against the
worst-case adversarial distribution $P_c$ of $K_c$ (`eq::perc`, `main.tex:631`). -/
def relativeRegretReductionPct (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (Pc : Measure (DistSpace N n p))
    (Kc Kdr : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) : ℝ :=
  ((∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc) -
    (∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc)) /
    (∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc) * 100

theorem relativeRegretReductionPct_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (Pc : Measure (DistSpace N n p))
    (Kc Kdr : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    relativeRegretReductionPct F G J L Pc Kc Kdr =
      ((∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc) -
        (∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc)) /
        (∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc) * 100 := rfl

/-- **Existence of the adversarial distribution $P_c$ (`eq:adversarial`, `main.tex:601`)**:
for any $P_0 \ll \mathrm{vol}$ with finite second moment, radius $r > 0$, and controller $K_c$,
there exists a worst-case distribution $P_c \in \mathcal{P}$ attaining `drRoMfWorstCase`. -/
theorem exists_worstCase_adversarial_dist [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r)
    (Kc : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    ∃ Pc : Measure (DistSpace N n p),
      IsWorstCaseAdversarialDist F G J L P₀ r Kc Pc := by
  have hpt : ∀ (P : Measure (DistSpace N n p)),
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂P =
        ∫ z, z.ofLp ⬝ᵥ regretMat F G J L Kc *ᵥ z.ofLp ∂P := fun P ↦ by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [regret_eq_quadForm, jointVec_jointFst_jointSnd]
  by_cases hpos : 0 < (isHermitian_regretMat F G J L Kc).maxEigenvalue
  · have hmain := sdqo_duality_of_maxEigenvalue_pos hac hfin
      (isHermitian_regretMat F G J L Kc) hpos hr
    dsimp only at hmain
    set γStar := sdqoOptimalGamma (isHermitian_regretMat F G J L Kc) hpos
      (secondMomentMatrix_posDef_of_ac_volume hac hfin) hr
    set PStar := sdqoPushforward (regretMat F G J L Kc) γStar P₀
    have hPStar_mem : PStar ∈ wassersteinBall P₀ r := by
      rw [wassersteinBall_def]
      exact hmain.2.2.2.1
    have hisG := hmain.2.2.2.2.2.1
    have hPStar_int : ∫ z : DistSpace N n p,
        z.ofLp ⬝ᵥ regretMat F G J L Kc *ᵥ z.ofLp ∂PStar =
        sdqoDualObj (regretMat F G J L Kc) (secondMomentMatrix P₀ id) r γStar :=
      sdqoPushforward_integral_quadForm hfin (isHermitian_regretMat F G J L Kc) hr.le
        hmain.2.1.isUnit hmain.2.2.1
    refine ⟨PStar, hPStar_mem, ?_, ?_⟩
    · rw [hpt PStar, hPStar_int, drRoMfWorstCase_eq_quadForm, wassersteinBall_def, hisG.csSup_eq]
    · intro P hP
      rw [hpt P, hpt PStar, hPStar_int]
      rw [wassersteinBall_def] at hP
      exact hisG.2 ⟨P, hP, rfl⟩
  · have hZ0 : nehariZ F G L (youlaE J Kc) = 0 := by
      by_contra hne
      exact hpos ((maxEigenvalue_regretMat_pos_iff_nehariZ_ne_zero F G J L Kc).mpr hne)
    have hC0 : regretMat F G J L Kc = 0 := regretMat_eq_zero_of_nehariZ_eq_zero F G J L Kc hZ0
    have hP₀_mem : P₀ ∈ wassersteinBall P₀ r := by
      rw [mem_wassersteinBall_iff]
      exact ⟨inferInstance, by simp [TauCeti.wassersteinEDist_self]⟩
    have hint0 : ∀ P : Measure (DistSpace N n p),
        ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂P = 0 := fun P ↦ by
      rw [hpt P, hC0]
      simp
    have hworst0 : drRoMfWorstCase F G J L P₀ r Kc = 0 := by
      rw [drRoMfWorstCase_def]
      have hset0 : { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
          val = ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂P } = {0} := by
        ext val
        simp only [hint0, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨P₀, hP₀_mem, h⟩⟩
      rw [hset0, csSup_singleton]
    exact ⟨P₀, hP₀_mem, by rw [hint0, hworst0], fun P _ ↦ by rw [hint0, hint0]⟩

/-- **Adversarial saddle-point inequality chain (`eq. (605)–(609)`, `main.tex:604–609`)**:
for an optimal causal DR-RO-MF controller $K_{\mathrm{dr}}$ (`drRoMfWorstCase ... Kdr =
drRoMfValue ...`) with adversarial distribution $P_{\mathrm{dr}}$ and any causal controller $K_c$
with adversarial distribution $P_c$,
$$\mathbb{E}_{P_c}[R(K_c)] = \sup_{P \in \mathcal{P}} \mathbb{E}_P[R(K_c)]
  \ge \text{DR-RO-MF} = \mathbb{E}_{P_{\mathrm{dr}}}[R(K_{\mathrm{dr}})]
  \ge \mathbb{E}_{P_c}[R(K_{\mathrm{dr}})].$$ -/
theorem adversarial_regret_saddle_inequalities
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 ≤ r)
    {Kdr Kc : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hKc_causal : IsCausalController Kc)
    (hKdr_opt : drRoMfWorstCase F G J L P₀ r Kdr = drRoMfValue F G J L P₀ r)
    {Pdr Pc : Measure (DistSpace N n p)}
    (hPdr : IsWorstCaseAdversarialDist F G J L P₀ r Kdr Pdr)
    (hPc : IsWorstCaseAdversarialDist F G J L P₀ r Kc Pc) :
    ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc = drRoMfWorstCase F G J L P₀ r Kc ∧
    drRoMfValue F G J L P₀ r ≤ drRoMfWorstCase F G J L P₀ r Kc ∧
    drRoMfValue F G J L P₀ r = ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pdr ∧
    ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc ≤
      ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pdr ∧
    ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc ≤
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc := by
  have hbdd : BddBelow { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
      IsCausalController K ∧ val = drRoMfWorstCase F G J L P₀ r K } := by
    refine ⟨-(((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
      secondMomentMatrix P₀ id).trace, ?_⟩
    rintro val ⟨K, _, rfl⟩
    exact drRoMfWorstCase_ge_neg_benchmark F G J L hfin hr K
  have hmin_le : drRoMfValue F G J L P₀ r ≤ drRoMfWorstCase F G J L P₀ r Kc := by
    rw [drRoMfValue_def]
    exact csInf_le hbdd ⟨Kc, hKc_causal, rfl⟩
  have hval_eq : drRoMfValue F G J L P₀ r =
      ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pdr := by
    rw [← hKdr_opt, ← hPdr.2.1]
  have hlast : ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc ≤
      ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pdr :=
    hPdr.2.2 Pc hPc.1
  refine ⟨hPc.2.1, hmin_le, hval_eq, hlast, ?_⟩
  linarith [hPc.2.1]

/-- **Empirical dominance under $P_{\mathrm{dr}}$ implies the validated adversarial gap
(`eq. (615) → (620), (625)`, `main.tex:614–626`)**:
for *any* controller $K_{\mathrm{dr}}$ (optimal or suboptimal) with adversarial distribution
$P_{\mathrm{dr}} \in \mathcal{P}$ and any controller $K_c$ with adversarial distribution
$P_c \in \mathcal{P}$, if $\mathbb{E}_{P_{\mathrm{dr}}}[R(K_{\mathrm{dr}})] \le
\mathbb{E}_{P_{\mathrm{dr}}}[R(K_c)]$ (`eq. (615)`), then:
- $\mathbb{E}_{P_{\mathrm{dr}}}[R(K_c)] \le \mathbb{E}_{P_c}[R(K_c)]$ (`eq. (625)`), and
- $\mathbb{E}_{P_c}[R(K_{\mathrm{dr}})] \le \mathbb{E}_{P_{\mathrm{dr}}}[R(K_{\mathrm{dr}})] \le
  \mathbb{E}_{P_{\mathrm{dr}}}[R(K_c)] \le \mathbb{E}_{P_c}[R(K_c)]$ (`eq:gap`, `eq. (620)`). -/
theorem adversarial_empirical_dominance_implies_gap
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ)
    {Kdr Kc : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    {Pdr Pc : Measure (DistSpace N n p)}
    (hPdr : IsWorstCaseAdversarialDist F G J L P₀ r Kdr Pdr)
    (hPc : IsWorstCaseAdversarialDist F G J L P₀ r Kc Pc)
    (hemp : ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pdr ≤
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pdr) :
    ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pdr ≤
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc ∧
    ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc ≤
      ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pdr ∧
    ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc ≤
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc := by
  have h625 : ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pdr ≤
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc :=
    hPc.2.2 Pdr hPdr.1
  have h608 : ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc ≤
      ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pdr :=
    hPdr.2.2 Pc hPc.1
  exact ⟨h625, h608, (h608.trans hemp).trans h625⟩

/-- Nonnegativity of the relative percentage regret reduction (`eq::perc`, `main.tex:631`) when
$\mathbb{E}_{P_c}[R(K_c)] > 0$ and $\mathbb{E}_{P_c}[R(K_{\mathrm{dr}})] \le
\mathbb{E}_{P_c}[R(K_c)]$. -/
theorem relativeRegretReductionPct_nonneg
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (Pc : Measure (DistSpace N n p))
    (Kc Kdr : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (hpos : 0 < ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc)
    (hle : ∫ z, regret F G J L Kdr (jointFst z) (jointSnd z) ∂Pc ≤
      ∫ z, regret F G J L Kc (jointFst z) (jointSnd z) ∂Pc) :
    0 ≤ relativeRegretReductionPct F G J L Pc Kc Kdr := by
  rw [relativeRegretReductionPct_def]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hle) hpos.le) (by norm_num)

end AdversarialPerformance

/-! ### Source Erratum (`main.tex:155`): Benchmark Controller $K_0$ Is Strictly Non-Causal -/

section BenchmarkNonCausalityCounterexample

/-- **Source erratum (`main.tex:155`)**: `main.tex:155` writes *"Given a noncausal controller
$K_0 \!\in\! \cal K$, we define the regret as:"*, placing $K_0 = (I + E_0 J)^{-1} E_0$
(`main.tex:197`) inside the causal controller class $\mathcal{K}$, whereas $K_0$ is genuinely
**non-causal** ($K_0 \notin \mathcal{K}$). Even on the scalar $N = 2, n = m = p = 1$ strictly
causal state-space system $A = B = C = [1]$, $I + E_0 J$ is invertible (`det = 3/4 ≠ 0`) and $K_0$
has strictly nonzero future-to-past entry $K_0((0, 0), (1, 0)) = -1/3 \neq 0$, violating
`IsCausalController`. -/
theorem noncausalK0_not_causal_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let F := stateInputOp 2 A B
    let G := stateDisturbanceOp 2 A
    let J := measInputOp 2 A B C
    let L := measDisturbanceOp 2 A C
    F.IsStrictBlockLowerTriangular ∧
    G.IsStrictBlockLowerTriangular ∧
    J.IsStrictBlockLowerTriangular ∧
    L.IsStrictBlockLowerTriangular ∧
    IsUnit (1 + noncausalE0 F G L * J) ∧
    noncausalK0 F G J L ((0 : Fin 2), (0 : Fin 1)) ((1 : Fin 2), (0 : Fin 1)) = -1 / 3 ∧
    ¬ IsCausalController (noncausalK0 F G J L) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let F := stateInputOp 2 A B
  let G := stateDisturbanceOp 2 A
  let J := measInputOp 2 A B C
  let L := measDisturbanceOp 2 A C
  let S : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 1 ∧ q.1 = 0 then 1 else 0
  have hFGJL : F = S ∧ G = S ∧ J = S ∧ L = S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨t, i⟩ ⟨τ, j⟩
      fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
        simp [F, S, A, B, stateInputOp_apply, Matrix.mul_apply]
    · ext ⟨t, i⟩ ⟨τ, j⟩
      fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
        simp [G, S, A, stateDisturbanceOp_apply]
    · ext ⟨t, i⟩ ⟨τ, j⟩
      fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
        simp [J, S, A, B, C, measInputOp_apply, Matrix.mul_apply]
    · ext ⟨t, i⟩ ⟨τ, j⟩
      fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
        simp [L, S, A, C, measDisturbanceOp_apply, Matrix.mul_apply]
  obtain ⟨hFS, hGS, hJS, hLS⟩ := hFGJL
  let Tinv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p = q then (if p.1 = 0 then (1 / 2 : ℝ) else 1) else 0
  have hT_mul : gramT F * Tinv = 1 := by
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [gramT_def, hFS, S, Tinv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Function.swap]
    norm_num
  have hTinv_eq : (gramT F)⁻¹ = Tinv := Matrix.inv_eq_right_inv hT_mul
  let Uinv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p = q then (if p.1 = 0 then 1 else (1 / 2 : ℝ)) else 0
  have hU_mul : gramU L * Uinv = 1 := by
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [gramU_def, hLS, S, Uinv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Function.swap]
    norm_num
  have hUinv_eq : (gramU L)⁻¹ = Uinv := Matrix.inv_eq_right_inv hU_mul
  let Emat : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then (-1 / 4 : ℝ) else 0
  have hE0_eq : noncausalE0 F G L = Emat := by
    rw [noncausalE0_def, hTinv_eq, hUinv_eq, hFS, hGS, hLS]
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [Tinv, Uinv, S, Emat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Function.swap]
    norm_num
  let Mmat : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p = q then (if p.1 = 0 then (3 / 4 : ℝ) else 1) else 0
  let Minv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p = q then (if p.1 = 0 then (4 / 3 : ℝ) else 1) else 0
  have h1EJ : 1 + noncausalE0 F G L * J = Mmat := by
    rw [hE0_eq, hJS]
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [Emat, S, Mmat, Matrix.mul_apply, Fintype.sum_prod_type]
    norm_num
  have hM_mul : Mmat * Minv = 1 := by
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [Mmat, Minv, Matrix.mul_apply]
  have hMinv_mul : Minv * Mmat = 1 := by
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [Mmat, Minv, Matrix.mul_apply]
  have hunit : IsUnit (1 + noncausalE0 F G L * J) := by
    rw [h1EJ]
    exact ⟨⟨Mmat, Minv, hM_mul, hMinv_mul⟩, rfl⟩
  have hMinv_eq : Mmat⁻¹ = Minv := Matrix.inv_eq_right_inv hM_mul
  have hK0_entry : noncausalK0 F G J L ((0 : Fin 2), (0 : Fin 1)) ((1 : Fin 2), (0 : Fin 1)) =
      -1 / 3 := by
    rw [noncausalK0_def, youlaK_def, h1EJ, hMinv_eq, hE0_eq]
    simp [Minv, Emat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hnot_causal : ¬ IsCausalController (noncausalK0 F G J L) := by
    intro hcausal
    rw [isCausalController_iff] at hcausal
    have hzero := hcausal (t := (0 : Fin 2)) (τ := (1 : Fin 2)) (i := (0 : Fin 1))
      (j := (0 : Fin 1)) (by decide)
    rw [hK0_entry] at hzero
    norm_num at hzero
  exact ⟨isStrictBlockLowerTriangular_stateInputOp 2 A B,
    isStrictBlockLowerTriangular_stateDisturbanceOp 2 A,
    isStrictBlockLowerTriangular_measInputOp 2 A B C,
    isStrictBlockLowerTriangular_measDisturbanceOp 2 A C,
    hunit, hK0_entry, hnot_causal⟩

end BenchmarkNonCausalityCounterexample

end

end Papers.arxiv_2307_04966
