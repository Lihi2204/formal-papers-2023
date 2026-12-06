module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2304_02355.GradientEstimators

import Papers.arxiv_2304_02355.GaussianGrowth
import Papers.arxiv_2304_02355.MixedStrategySVS

/-!
# Algorithm 1 Iterates and Conditional Lyapunov Drift Analysis

Formalization of Algorithm 1, the one-step projection and residual
decomposition (Eq. (1), Eqs. (19)–(21)),
the stochastic trajectory predicate `Papers.arxiv_2304_02355.IsZerothOrderTraj`, and the
one-step conditional Lyapunov drift inequalities (Eqs. (22)–(28)) for both
one-point and two-point zeroth-order feedback from Sections III–IV of Tatarenko and Kamgarpour
(`arXiv:2304.02355v2`).

## Main declarations

- `Papers.arxiv_2304_02355.zerothOrderStep`,
  `Papers.arxiv_2304_02355.zerothOrderStep_mem`,
  `Papers.arxiv_2304_02355.zerothOrderStep_eq_residual_form`: one-step projected zeroth-order
  gradient update (Algorithm 1).
- `Papers.arxiv_2304_02355.norm_zerothOrderStep_sub_sq_le`: deterministic non-expansiveness and
  quadratic Lyapunov expansion (Eqs. (19)–(21)).
- `Papers.arxiv_2304_02355.IsZerothOrderTraj`,
  `Papers.arxiv_2304_02355.IsZerothOrderTraj.state_mem`,
  `Papers.arxiv_2304_02355.IsZerothOrderTraj.stronglyAdapted_state`,
  `Papers.arxiv_2304_02355.IsZerothOrderTraj.integrable_dist_sq`: stochastic trajectory predicate
  for Algorithm 1 with Gaussian query innovations adapted to a filtration `ℱ`.
- `Papers.arxiv_2304_02355.condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_onePoint`,
  `Papers.arxiv_2304_02355.condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_twoPoint`: one-step
  conditional Lyapunov drift inequalities (Eqs. (22)–(28)).

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`),
Sections III–IV:

- Algorithm 1 (L322–338) and Eq. (1) (L342–345): `zerothOrderStep`, `IsZerothOrderTraj`.
- Eq. (10) (L413–416): `zerothOrderStep_eq_residual_form`.
- Eqs. (19)–(28) (L557–605): `norm_zerothOrderStep_sub_sq_le`,
  `condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_onePoint`,
  `condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_twoPoint`.

## Formalization notes

- In `ECC2024_Arxiv.tex:593` (between Eq. (24) and Eq. (26)), the proof writes
  $(1 - \nu \gamma_t)$ instead of $(1 - 2 \nu \gamma_t)$ when substituting Proposition 1 into
  $-2 \gamma_t \langle \tilde{M}^{(t)}(\mu(t)), \mu(t) - a^* \rangle$; both give contraction
  $1 - c' / t$ with $c' > 1$ for $c \ge 1 / \nu$, and we retain the sharper factor
  $1 - 2 \nu \gamma_t$.
-/

public section

open Asymptotics Bornology Filter MeasureTheory Metric ProbabilityTheory Set GameTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

/-! ### One-Step Projected Zeroth-Order Update and Deterministic Lyapunov Expansion -/

section DeterministicStep

/-- One-step projected zeroth-order gradient update (Algorithm 1, Eq. (1)):
`μ^{i}(t+1) = Proj_{A_i}[μ^i(t) - γ m_j^i(t)]`. -/
noncomputable def zerothOrderStep {N d : ℕ}
    (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (mode : FeedbackMode) (γ σ : ℝ) (μ z : JointAction N d) : JointAction N d :=
  WithLp.toLp 2 fun i : Fin N ↦
    hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)
      (μ i - γ • gradEst J i mode σ μ z)

/-- Definitional equality for `zerothOrderStep`. -/
theorem zerothOrderStep_def {N d : ℕ}
    (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (mode : FeedbackMode) (γ σ : ℝ) (μ z : JointAction N d) :
    zerothOrderStep A hne hclosed hconv J mode γ σ μ z =
      WithLp.toLp 2 fun i : Fin N ↦
        hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)
          (μ i - γ • gradEst J i mode σ μ z) := by rfl

@[simp, grind =]
theorem zerothOrderStep_apply {N d : ℕ}
    (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (mode : FeedbackMode) (γ σ : ℝ) (μ z : JointAction N d) (i : Fin N) :
    zerothOrderStep A hne hclosed hconv J mode γ σ μ z i =
      hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)
        (μ i - γ • gradEst J i mode σ μ z) := by rfl

/-- Every iterate produced by `zerothOrderStep` lies in `piLpStrategySet A`. -/
theorem zerothOrderStep_mem {N d : ℕ}
    (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (mode : FeedbackMode) (γ σ : ℝ) (μ z : JointAction N d) :
    zerothOrderStep A hne hclosed hconv J mode γ σ μ z ∈ piLpStrategySet A := by
  rw [mem_piLpStrategySet_iff]
  intro i
  exact hilbertProjection_mem (A i) (hne i) (hclosed i).isComplete (hconv i) _

/-- Residual decomposition of `zerothOrderStep`:
`μ^i(t+1) = Proj_{A_i}[μ^i(t) - γ (M̃^σ_i(μ(t)) + R_{i,j}(t))]`. -/
theorem zerothOrderStep_eq_residual_form {N d : ℕ}
    (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (mode : FeedbackMode) (γ σ : ℝ) (μ z : JointAction N d) (i : Fin N) :
    zerothOrderStep A hne hclosed hconv J mode γ σ μ z i =
      hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)
        (μ i - γ • (mixedPseudoGrad J σ μ i + gradEstResidual J i mode σ μ z)) := by
  simp only [zerothOrderStep_apply, gradEstResidual_def, add_sub_cancel]

private lemma continuous_gradEst_pair {N d : ℕ}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (i : Fin N) (mode : FeedbackMode) (σ : ℝ) :
    Continuous (fun p : JointAction N d × JointAction N d ↦
      gradEst J i mode σ p.1 p.2) := by
  have h_shift : Continuous (fun p : JointAction N d × JointAction N d ↦ p.1 + σ • p.2) :=
    continuous_fst.add (continuous_snd.const_smul σ)
  have h_p2i : Continuous (fun p : JointAction N d × JointAction N d ↦ p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).comp continuous_snd
  cases mode
  · simp only [gradEst_onePoint, onePointGradEst_def]
    exact (((hJ_cont i).comp h_shift).div_const σ).smul h_p2i
  · simp only [gradEst_twoPoint, twoPointGradEst_def]
    exact ((((hJ_cont i).comp h_shift).sub ((hJ_cont i).comp continuous_fst)).div_const
      σ).smul h_p2i

private lemma continuous_gradEstResidual_pair {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ : ℝ} (hσ : 0 < σ) (i : Fin N) (mode : FeedbackMode) :
    Continuous (fun p : JointAction N d × JointAction N d ↦
      gradEstResidual J i mode σ p.1 p.2) := by
  have hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)) :=
    fun j ↦ (hgame.contDiff j).continuous
  have h_mpg : Continuous (fun p : JointAction N d × JointAction N d ↦
      mixedPseudoGrad J σ p.1 i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).comp
      (continuous_mixedPseudoGrad hgame hgrowth hσ)).comp continuous_fst
  have heq : (fun p : JointAction N d × JointAction N d ↦ gradEstResidual J i mode σ p.1 p.2) =
      (fun p ↦ gradEst J i mode σ p.1 p.2) - fun p ↦ mixedPseudoGrad J σ p.1 i := by
    ext p k; simp only [Pi.sub_apply, PiLp.sub_apply, gradEstResidual_apply]
  rw [heq]
  exact (continuous_gradEst_pair hJ_cont i mode σ).sub h_mpg

/-- Joint continuity of `(μ, z) ↦ zerothOrderStep A hne hclosed hconv J mode γ σ μ z` when each
cost `J i` is continuous. -/
theorem continuous_zerothOrderStep {N d : ℕ}
    (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hJ_cont : ∀ i, Continuous (fun x : JointAction N d ↦ J i (WithLp.ofLp x)))
    (mode : FeedbackMode) (γ σ : ℝ) :
    Continuous (fun p : JointAction N d × JointAction N d ↦
      zerothOrderStep A hne hclosed hconv J mode γ σ p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).comp
    (continuous_pi fun i ↦ ?_)
  refine (continuous_hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)).comp ?_
  have h_proj1 : Continuous (fun p : JointAction N d × JointAction N d ↦ p.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).comp continuous_fst
  exact h_proj1.sub ((continuous_gradEst_pair hJ_cont i mode σ).const_smul γ)

/-- Deterministic one-step squared-distance expansion (Eqs. (19)–(21)):
for any feasible reference profile `aStar ∈ piLpStrategySet A`,
`‖μ⁺ - a*‖² ≤ ‖μ - a*‖² - 2 γ ⟪M̃^σ(μ), μ - a*⟫ - 2 γ ∑_i ⟪R_{i,j}, μ_i - a*_i⟫`
`+ 2 γ² ‖M̃^σ(μ)‖² + 2 γ² ∑_i ‖R_{i,j}‖²`. -/
theorem norm_zerothOrderStep_sub_sq_le {N d : ℕ}
    (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (mode : FeedbackMode) (γ σ : ℝ) (μ z : JointAction N d)
    {aStar : JointAction N d} (haStar : aStar ∈ piLpStrategySet A) :
    ‖zerothOrderStep A hne hclosed hconv J mode γ σ μ z - aStar‖ ^ 2 ≤
      ‖μ - aStar‖ ^ 2 -
        2 * γ * inner ℝ (mixedPseudoGrad J σ μ) (μ - aStar) -
        2 * γ * ∑ i : Fin N, inner ℝ (gradEstResidual J i mode σ μ z) (μ i - aStar i) +
        2 * γ ^ 2 * ‖mixedPseudoGrad J σ μ‖ ^ 2 +
        2 * γ ^ 2 * ∑ i : Fin N, ‖gradEstResidual J i mode σ μ z‖ ^ 2 := by
  rw [mem_piLpStrategySet_iff] at haStar
  have h_coord (i : Fin N) :
      ‖zerothOrderStep A hne hclosed hconv J mode γ σ μ z i - aStar i‖ ^ 2 ≤
        ‖μ i - aStar i‖ ^ 2 -
          2 * γ * inner ℝ (mixedPseudoGrad J σ μ i) (μ i - aStar i) -
          2 * γ * inner ℝ (gradEstResidual J i mode σ μ z) (μ i - aStar i) +
          2 * γ ^ 2 * ‖mixedPseudoGrad J σ μ i‖ ^ 2 +
          2 * γ ^ 2 * ‖gradEstResidual J i mode σ μ z‖ ^ 2 := by
    rw [zerothOrderStep_eq_residual_form]
    have hfix :
        hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i) (aStar i) = aStar i :=
      hilbertProjection_eq_self (hne i) (hclosed i).isComplete (hconv i) (haStar i)
    have hlip := lipschitzWith_one_hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)
    have hdist :
        ‖hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)
            (μ i - γ • (mixedPseudoGrad J σ μ i + gradEstResidual J i mode σ μ z)) - aStar i‖ ≤
          ‖(μ i - γ • (mixedPseudoGrad J σ μ i + gradEstResidual J i mode σ μ z)) - aStar i‖ := by
      conv_lhs => rw [← hfix]
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hlip.dist_le_mul
        (μ i - γ • (mixedPseudoGrad J σ μ i + gradEstResidual J i mode σ μ z)) (aStar i)
    have hsq1 :
        ‖hilbertProjection (A i) (hne i) (hclosed i).isComplete (hconv i)
            (μ i - γ • (mixedPseudoGrad J σ μ i + gradEstResidual J i mode σ μ z)) - aStar i‖ ^ 2 ≤
          ‖(μ i - γ • (mixedPseudoGrad J σ μ i + gradEstResidual J i mode σ μ z)) - aStar i‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    set u : EuclideanSpace ℝ (Fin d) := μ i - aStar i
    set g : EuclideanSpace ℝ (Fin d) := mixedPseudoGrad J σ μ i
    set r : EuclideanSpace ℝ (Fin d) := gradEstResidual J i mode σ μ z
    have hsub_eq : (μ i - γ • (g + r)) - aStar i = u - γ • (g + r) := by dsimp [u]; abel
    have h_rhs_eq : ‖u - γ • (g + r)‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * γ * inner ℝ g u - 2 * γ * inner ℝ r u + γ ^ 2 * ‖g + r‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, inner_add_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm u g, real_inner_comm u r]
      ring
    rw [hsub_eq, h_rhs_eq] at hsq1
    have hgr_sq : ‖g + r‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 * ‖r‖ ^ 2 := by
      have h1 : ‖g + r‖ ≤ ‖g‖ + ‖r‖ := norm_add_le g r
      have h2 : ‖g + r‖ ^ 2 ≤ (‖g‖ + ‖r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖g‖ - ‖r‖)]
    nlinarith [sq_nonneg γ]
  calc ‖zerothOrderStep A hne hclosed hconv J mode γ σ μ z - aStar‖ ^ 2
      = ∑ i : Fin N, ‖zerothOrderStep A hne hclosed hconv J mode γ σ μ z i - aStar i‖ ^ 2 :=
        jointAction_norm_sq _
    _ ≤ ∑ i : Fin N, (‖μ i - aStar i‖ ^ 2 -
          2 * γ * inner ℝ (mixedPseudoGrad J σ μ i) (μ i - aStar i) -
          2 * γ * inner ℝ (gradEstResidual J i mode σ μ z) (μ i - aStar i) +
          2 * γ ^ 2 * ‖mixedPseudoGrad J σ μ i‖ ^ 2 +
          2 * γ ^ 2 * ‖gradEstResidual J i mode σ μ z‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ h_coord i
    _ = (∑ i : Fin N, ‖μ i - aStar i‖ ^ 2) -
          2 * γ * (∑ i : Fin N, inner ℝ (mixedPseudoGrad J σ μ i) (μ i - aStar i)) -
          2 * γ * (∑ i : Fin N, inner ℝ (gradEstResidual J i mode σ μ z) (μ i - aStar i)) +
          2 * γ ^ 2 * (∑ i : Fin N, ‖mixedPseudoGrad J σ μ i‖ ^ 2) +
          2 * γ ^ 2 * (∑ i : Fin N, ‖gradEstResidual J i mode σ μ z‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ‖μ - aStar‖ ^ 2 -
          2 * γ * inner ℝ (mixedPseudoGrad J σ μ) (μ - aStar) -
          2 * γ * ∑ i : Fin N, inner ℝ (gradEstResidual J i mode σ μ z) (μ i - aStar i) +
          2 * γ ^ 2 * ‖mixedPseudoGrad J σ μ‖ ^ 2 +
          2 * γ ^ 2 * ∑ i : Fin N, ‖gradEstResidual J i mode σ μ z‖ ^ 2 := by
        have hnorm_sub : ‖μ - aStar‖ ^ 2 = ∑ i : Fin N, ‖μ i - aStar i‖ ^ 2 := by
          simpa using jointAction_norm_sq (μ - aStar)
        have hinner_sub : inner ℝ (mixedPseudoGrad J σ μ) (μ - aStar) =
            ∑ i : Fin N, inner ℝ (mixedPseudoGrad J σ μ i) (μ i - aStar i) := by
          simpa using jointAction_inner_apply (mixedPseudoGrad J σ μ) (μ - aStar)
        rw [← hnorm_sub, ← hinner_sub, ← jointAction_norm_sq (mixedPseudoGrad J σ μ)]

end DeterministicStep

/-! ### Conditional Expectation Disintegration for Independent Innovations -/

section ConditionalExpectationHelper

private lemma indep_prod_measure_eq {Ω α β : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → α} (hX : Measurable[m] X) {Y : Ω → β} (hY : Measurable Y)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) m P) :
    P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) := by
  have hX_amb : Measurable X := hX.mono hm le_rfl
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply (hX_amb.prodMk hY) (hA.prod hB),
    Measure.map_apply hX_amb hA, Measure.map_apply hY hB]
  have hYA : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' B) := ⟨B, hB, rfl⟩
  have hXA : MeasurableSet[m] (X ⁻¹' A) := hX hA
  have hinter : P ((Y ⁻¹' B) ∩ (X ⁻¹' A)) = P (Y ⁻¹' B) * P (X ⁻¹' A) := by
    simpa using hind (Y ⁻¹' B) (X ⁻¹' A) hYA hXA
  rw [Set.inter_comm, mul_comm] at hinter
  exact hinter

private lemma condExp_comp_of_indep {Ω α β : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → α} (hX : Measurable[m] X) {Y : Ω → β} (hY : Measurable Y)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) m P)
    {φ : α × β → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    P[fun ω ↦ φ (X ω, Y ω) | m] =ᵐ[P] fun ω ↦ ∫ y : β, φ (X ω, y) ∂(P.map Y) := by
  let ν : Measure β := P.map Y
  have hX_amb : Measurable X := hX.mono hm le_rfl
  have h_prod_meas : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod ν :=
    indep_prod_measure_eq hm hX hY hind
  have hφ_prod_int : Integrable φ ((P.map X).prod ν) := by
    rw [← h_prod_meas]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hX_amb.prodMk hY).aemeasurable).mpr hφ_int
  have h_inner_int : Integrable (fun x : α ↦ ∫ y : β, φ (x, y) ∂ν) (P.map X) :=
    hφ_prod_int.integral_prod_left
  have h_inner_meas : StronglyMeasurable (fun x : α ↦ ∫ y : β, φ (x, y) ∂ν) :=
    hφ_meas.stronglyMeasurable.integral_prod_right'
  have h_rhs_sm : StronglyMeasurable[m] (fun ω ↦ ∫ y : β, φ (X ω, y) ∂ν) :=
    h_inner_meas.comp_measurable hX
  have h_rhs_int : Integrable (fun ω ↦ ∫ y : β, φ (X ω, y) ∂ν) P :=
    (integrable_map_measure h_inner_meas.aestronglyMeasurable hX_amb.aemeasurable).mp h_inner_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hφ_int
    (fun s _ _ ↦ h_rhs_int.integrableOn) (fun s hs _ ↦ ?_)
    h_rhs_sm.aestronglyMeasurable).symm
  let W : Ω → ℝ × α := fun ω ↦ (s.indicator (1 : Ω → ℝ) ω, X ω)
  have hW : Measurable[m] W := (measurable_const.indicator hs).prodMk hX
  have hW_amb : Measurable W := hW.mono hm le_rfl
  have h_prodW : P.map (fun ω ↦ (W ω, Y ω)) = (P.map W).prod ν :=
    indep_prod_measure_eq hm hW hY hind
  let Ψ : (ℝ × α) × β → ℝ := fun p ↦ p.1.1 * φ (p.1.2, p.2)
  have hΨ_meas : Measurable Ψ :=
    (measurable_fst.comp measurable_fst).mul
      (hφ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hΨ_comp_eq : (fun ω ↦ Ψ (W ω, Y ω)) = s.indicator (fun ω ↦ φ (X ω, Y ω)) := by
    funext ω; by_cases hω : ω ∈ s <;> simp [Ψ, W, hω]
  have hΨ_int : Integrable Ψ ((P.map W).prod ν) := by
    rw [← h_prodW]
    refine (integrable_map_measure hΨ_meas.aestronglyMeasurable
      (hW_amb.prodMk hY).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ Ψ (W ω, Y ω)) P
    rw [hΨ_comp_eq]
    exact hφ_int.indicator (hm s hs)
  have h_lhs_eq : ∫ ω in s, φ (X ω, Y ω) ∂P = ∫ p : (ℝ × α) × β, Ψ p ∂((P.map W).prod ν) := by
    rw [← integral_indicator (hm s hs), ← hΨ_comp_eq, ← h_prodW,
      integral_map (hW_amb.prodMk hY).aemeasurable hΨ_meas.aestronglyMeasurable]
  have h_rhs_eq : ∫ ω in s, (∫ y : β, φ (X ω, y) ∂ν) ∂P =
      ∫ q : ℝ × α, q.1 * (∫ y : β, φ (q.2, y) ∂ν) ∂(P.map W) := by
    rw [← integral_indicator (hm s hs)]
    have h_ind_eq : s.indicator (fun ω ↦ ∫ y : β, φ (X ω, y) ∂ν) =
        fun ω ↦ (W ω).1 * (∫ y : β, φ ((W ω).2, y) ∂ν) := by
      funext ω; by_cases hω : ω ∈ s <;> simp [W, hω]
    rw [h_ind_eq, ← integral_map (φ := W) (f := fun q : ℝ × α ↦ q.1 * ∫ y : β, φ (q.2, y) ∂ν)
      hW_amb.aemeasurable
      ((measurable_fst.mul (h_inner_meas.measurable.comp measurable_snd)).aestronglyMeasurable)]
  rw [h_lhs_eq, h_rhs_eq, integral_prod Ψ hΨ_int]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  exact (integral_const_mul q.1 (fun y ↦ φ (q.2, y))).symm

end ConditionalExpectationHelper

/-! ### Stochastic Trajectory of Algorithm 1 and One-Step Conditional Drift -/

section StochasticTrajectory

/-- Trajectory predicate for **Algorithm 1**: given a filtration `ℱ` on a
probability space `(Ω, mΩ, P)`, `μ(0)` is an arbitrary `ℱ 0`-measurable vector in
`JointAction N d`, each standard Gaussian innovation `Z(t)` is `ℱ (t + 1)`-measurable and
independent of `ℱ t`, `μ(t + 1) = zerothOrderStep ... (μ(t)) (Z(t))`, and
`ξ(t) = μ(t) + σ(t) • Z(t)`. -/
structure IsZerothOrderTraj {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N d : ℕ} (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (mode : FeedbackMode) (γ σ : ℕ → ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (μ Z ξ : ℕ → Ω → JointAction N d) : Prop where
  stronglyMeasurable_init : StronglyMeasurable[ℱ 0] (μ 0)
  stronglyMeasurable_noise : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t)
  indep_noise : ∀ t, Indep (MeasurableSpace.comap (Z t) inferInstance) (ℱ t) P
  law_noise : ∀ t, P.map (Z t) = stdGaussian (JointAction N d)
  step_eq : ∀ t ω,
    μ (t + 1) ω = zerothOrderStep A hne hclosed hconv J mode (γ t) (σ t) (μ t ω) (Z t ω)
  query_eq : ∀ t ω, ξ t ω = μ t ω + σ t • Z t ω

namespace IsZerothOrderTraj

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
  {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
  {hconv : ∀ i, Convex ℝ (A i)}
  {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
  {mode : FeedbackMode} {γ σ : ℕ → ℝ}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {μ Z ξ : ℕ → Ω → JointAction N d}

/-- Every iterate `μ t` with `1 ≤ t` in a trajectory of Algorithm 1 lies in
`piLpStrategySet A`. -/
theorem state_mem (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) : μ t ω ∈ piLpStrategySet A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [htraj.step_eq]
  exact zerothOrderStep_mem A hne hclosed hconv J mode (γ k) (σ k) (μ k ω) (Z k ω)

/-- The state process `μ` of Algorithm 1 is strongly adapted to the filtration `ℱ`. -/
theorem stronglyAdapted_state
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hJ_cont : ∀ i, Continuous (fun x : JointAction N d ↦ J i (WithLp.ofLp x))) :
    StronglyAdapted ℱ μ := by
  intro t
  induction t with
  | zero => exact htraj.stronglyMeasurable_init
  | succ t ih =>
    have hstep_fun : μ (t + 1) = fun ω ↦
        zerothOrderStep A hne hclosed hconv J mode (γ t) (σ t) (μ t ω) (Z t ω) :=
      funext (htraj.step_eq t)
    rw [hstep_fun]
    have hcont := continuous_zerothOrderStep A hne hclosed hconv hJ_cont mode (γ t) (σ t)
    have hpair : Measurable[ℱ (t + 1)] (fun ω ↦ (μ t ω, Z t ω)) :=
      (ih.mono (ℱ.mono t.le_succ)).measurable.prodMk (htraj.stronglyMeasurable_noise t).measurable
    exact (hcont.measurable.comp hpair).stronglyMeasurable

/-- In a compact game, the squared distance `‖μ t ω - aStar‖ ^ 2` is `P`-integrable at every
step `t ≥ 1`. -/
theorem integrable_dist_sq [IsProbabilityMeasure P]
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J) (aStar : JointAction N d) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖μ t ω - aStar‖ ^ 2) P := by
  obtain ⟨R_A, _, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  have hμ_meas : Measurable (μ t) :=
    ((htraj.stronglyAdapted_state (fun i ↦ (hgame.isConvexGame.contDiff i).continuous) t).mono
      (ℱ.le t)).measurable
  have hdist_cont : Continuous (fun x : JointAction N d ↦ ‖x - aStar‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  refine (integrable_const ((R_A + ‖aStar‖) ^ 2)).mono'
    (hdist_cont.measurable.comp hμ_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖μ t ω - aStar‖ ≤ R_A + ‖aStar‖ :=
    (norm_sub_le (μ t ω) aStar).trans (add_le_add_left (hR_A (μ t ω) (htraj.state_mem ht ω)) _)
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

end IsZerothOrderTraj

private lemma integrable_residual_inner_traj {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {γ σ : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (aStar : JointAction N d) {σ_max : ℝ} (hσ_max : 0 < σ_max)
    {t : ℕ} (ht : 1 ≤ t) (hσt : σ t ∈ Set.Ioc 0 σ_max) (i : Fin N) :
    Integrable (fun ω ↦
      inner ℝ (gradEstResidual J i mode (σ t) (μ t ω) (Z t ω)) (μ t ω i - aStar i)) P := by
  obtain ⟨R_A, _, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  obtain ⟨α, hα0, hα2, C_J, hC_J, hJ_le⟩ :=
    (hgrowth i).abs_le_const_mul_exp (hgame.isConvexGame.contDiff i).continuous
  obtain ⟨M_pg, hM_pg_pos, hM_pg⟩ :=
    exists_bound_norm_mixedPseudoGrad hgame hgrowth hσ_max
  obtain ⟨M_exp, hM_exp_pos, hM_exp⟩ :=
    (exists_bound_integral_exp_tail_stdGaussian (E := JointAction N d)
      (by norm_num : (0 : ℝ) ≤ 2) hα0 hα2 hσ_max 1).1
  let B_const : ℝ :=
    ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t * M_exp + M_pg) * (R_A + ‖aStar‖)
  let φ : JointAction N d × JointAction N d → ℝ := fun p ↦
    inner ℝ (gradEstResidual J i mode (σ t) p.1 p.2) (p.1 i - aStar i)
  have hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)) :=
    fun j ↦ (hgame.isConvexGame.contDiff j).continuous
  have hφ_cont : Continuous φ := by
    have h_p1i : Continuous (fun p : JointAction N d × JointAction N d ↦ p.1 i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_fst
    exact (continuous_gradEstResidual_pair hgame.isConvexGame hgrowth hσt.1 i mode).inner
      (h_p1i.sub continuous_const)
  have hμ_meas : Measurable (μ t) :=
    ((htraj.stronglyAdapted_state hJ_cont t).mono (ℱ.le t)).measurable
  have hZ_meas : Measurable (Z t) :=
    ((htraj.stronglyMeasurable_noise t).mono (ℱ.le (t + 1))).measurable
  have h_prod_meas : P.map (fun ω ↦ (μ t ω, Z t ω)) =
      (P.map (μ t)).prod (stdGaussian (JointAction N d)) := by
    rw [← htraj.law_noise t]
    exact indep_prod_measure_eq (ℱ.le t) (htraj.stronglyAdapted_state hJ_cont t).measurable
      hZ_meas (htraj.indep_noise t)
  refine (integrable_map_measure hφ_cont.aestronglyMeasurable
    (hμ_meas.prodMk hZ_meas).aemeasurable).mp ?_
  rw [h_prod_meas, integrable_prod_iff hφ_cont.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · have h_raw_int := integrable_gradEst hgame.isConvexGame hgrowth i mode (σ t) x
    have h_res_int : Integrable (fun y : JointAction N d ↦
        gradEstResidual J i mode (σ t) x y) (stdGaussian (JointAction N d)) :=
      (h_raw_int.sub (integrable_const (mixedPseudoGrad J (σ t) x i))).congr
        (ae_of_all _ fun y ↦ (gradEstResidual_apply J i mode (σ t) x y).symm)
    exact (h_res_int.inner_const (x i - aStar i)).congr (ae_of_all _ fun y ↦ rfl)
  · have hσ_pos : 0 < σ t := hσt.1
    have hB_nn : 0 ≤ B_const := by dsimp [B_const]; positivity
    have h_bound : Integrable (fun x : JointAction N d ↦
        (piLpStrategySet A).indicator (fun _ ↦ B_const) x) (P.map (μ t)) := by
      refine (integrable_const (max B_const 0)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (aestronglyMeasurable_const.indicator
          (isCompact_piLpStrategySet hgame.isCompact).isClosed.measurableSet)
      · rw [Real.norm_eq_abs]
        by_cases hx_mem : x ∈ piLpStrategySet A
        · rw [Set.indicator_of_mem hx_mem]
          exact abs_le.mpr ⟨by linarith [le_max_left B_const 0, hB_nn],
            le_max_left B_const 0⟩
        · rw [Set.indicator_of_notMem hx_mem]
          simp
    refine h_bound.mono' (hφ_cont.norm.aestronglyMeasurable.integral_prod_right') ?_
    have hae_mem : ∀ᵐ x ∂(P.map (μ t)), x ∈ piLpStrategySet A :=
      (ae_map_iff hμ_meas.aemeasurable
        (isCompact_piLpStrategySet hgame.isCompact).isClosed.measurableSet).mpr
        (ae_of_all _ fun ω ↦ htraj.state_mem ht ω)
    filter_upwards [hae_mem] with x hx
    rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hx_norm : ‖x‖ ≤ R_A := hR_A x hx
    have hxi_norm : ‖x i - aStar i‖ ≤ R_A + ‖aStar‖ := by
      calc ‖x i - aStar i‖ ≤ ‖x i‖ + ‖aStar i‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖aStar‖ := add_le_add (PiLp.norm_apply_le x i) (PiLp.norm_apply_le aStar i)
        _ ≤ R_A + ‖aStar‖ := by linarith
    have hdom_y : Integrable (fun y : JointAction N d ↦
        (((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
          (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) + M_pg) * (R_A + ‖aStar‖))
        (stdGaussian (JointAction N d)) := by
      have h0 := (integrable_norm_pow_mul_exp_shift_stdGaussian (N := N) (d := d)
        zero_le_one hα0 hα2 (norm_nonneg x) (σ t) 1).const_mul
        ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t)
      have h1 : Integrable (fun y : JointAction N d ↦
          ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
            (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)))
          (stdGaussian (JointAction N d)) := by
        refine h0.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
        exact (norm_add_le x (σ t • y)).trans (by rw [norm_smul, Real.norm_eq_abs])
      exact (h1.add (integrable_const M_pg)).mul_const (R_A + ‖aStar‖)
    have hpt_y : ∀ y : JointAction N d,
        ‖φ (x, y)‖ ≤ (((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
          (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) + M_pg) * (R_A + ‖aStar‖) := by
      intro y
      dsimp [φ]
      have hexp_ge : 1 ≤ Real.exp (1 * ‖x + σ t • y‖ ^ α) := Real.one_le_exp (by positivity)
      have hJx : |J i (WithLp.ofLp x)| ≤ C_J * Real.exp (R_A ^ α) :=
        (hJ_le x).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg x) hx_norm hα0)) (by positivity))
      have h_est_le : ‖gradEst J i mode (σ t) x y‖ ≤
          ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
            (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) := by
        have hyi : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
        cases mode
        · simp only [gradEst_onePoint, onePointGradEst_def, norm_smul, Real.norm_eq_abs,
            abs_div, abs_of_pos hσ_pos]
          calc |J i (WithLp.ofLp (x + σ t • y))| / σ t * ‖y i‖
              ≤ (C_J * Real.exp (‖x + σ t • y‖ ^ α)) / σ t * ‖y‖ := by
                gcongr; exact hJ_le _
            _ ≤ ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
                  (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) := by
                rw [pow_one, one_mul]
                have hpos : 0 ≤ ‖y‖ * Real.exp (‖x + σ t • y‖ ^ α) / σ t := by positivity
                have hCJ_exp : 0 ≤ C_J * Real.exp (R_A ^ α) := by positivity
                calc C_J * Real.exp (‖x + σ t • y‖ ^ α) / σ t * ‖y‖
                    = C_J * (‖y‖ * Real.exp (‖x + σ t • y‖ ^ α) / σ t) := by ring
                  _ ≤ (2 * C_J + C_J * Real.exp (R_A ^ α)) *
                        (‖y‖ * Real.exp (‖x + σ t • y‖ ^ α) / σ t) :=
                      mul_le_mul_of_nonneg_right (by linarith) hpos
                  _ = ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
                        (‖y‖ * Real.exp (‖x + σ t • y‖ ^ α)) := by ring
        · simp only [gradEst_twoPoint, twoPointGradEst_def, norm_smul, Real.norm_eq_abs,
            abs_div, abs_of_pos hσ_pos]
          have hdiff : |J i (WithLp.ofLp (x + σ t • y)) - J i (WithLp.ofLp x)| ≤
              (2 * C_J + C_J * Real.exp (R_A ^ α)) * Real.exp (1 * ‖x + σ t • y‖ ^ α) := by
            calc |J i (WithLp.ofLp (x + σ t • y)) - J i (WithLp.ofLp x)|
                ≤ |J i (WithLp.ofLp (x + σ t • y))| + |J i (WithLp.ofLp x)| := abs_sub _ _
              _ ≤ C_J * Real.exp (1 * ‖x + σ t • y‖ ^ α) +
                    (C_J * Real.exp (R_A ^ α)) * Real.exp (1 * ‖x + σ t • y‖ ^ α) := by
                  refine add_le_add (by simpa only [one_mul] using hJ_le _) ?_
                  calc |J i (WithLp.ofLp x)| ≤ C_J * Real.exp (R_A ^ α) := hJx
                    _ = (C_J * Real.exp (R_A ^ α)) * 1 := by ring
                    _ ≤ (C_J * Real.exp (R_A ^ α)) * Real.exp (1 * ‖x + σ t • y‖ ^ α) :=
                        mul_le_mul_of_nonneg_left hexp_ge (by positivity)
              _ ≤ (2 * C_J + C_J * Real.exp (R_A ^ α)) * Real.exp (1 * ‖x + σ t • y‖ ^ α) := by
                  have : 0 ≤ Real.exp (1 * ‖x + σ t • y‖ ^ α) := by positivity
                  nlinarith
          have hdiv_nonneg :
              0 ≤ (2 * C_J + C_J * Real.exp (R_A ^ α)) *
                Real.exp (1 * ‖x + σ t • y‖ ^ α) / σ t := by
            positivity
          calc |J i (WithLp.ofLp (x + σ t • y)) - J i (WithLp.ofLp x)| / σ t * ‖y i‖
              ≤ ((2 * C_J + C_J * Real.exp (R_A ^ α)) * Real.exp (1 * ‖x + σ t • y‖ ^ α)) /
                  σ t * ‖y‖ :=
                mul_le_mul (div_le_div_of_nonneg_right hdiff hσ_pos.le) hyi (norm_nonneg _)
                  hdiv_nonneg
            _ = ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
                  (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) := by rw [pow_one]; ring
      have h_res_le : ‖gradEstResidual J i mode (σ t) x y‖ ≤
          ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
            (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) + M_pg := by
        calc ‖gradEstResidual J i mode (σ t) x y‖
            = ‖gradEst J i mode (σ t) x y - mixedPseudoGrad J (σ t) x i‖ := by
                rw [gradEstResidual_apply]
          _ ≤ ‖gradEst J i mode (σ t) x y‖ + ‖mixedPseudoGrad J (σ t) x i‖ := norm_sub_le _ _
          _ ≤ ‖gradEst J i mode (σ t) x y‖ + ‖mixedPseudoGrad J (σ t) x‖ :=
              add_le_add_right (PiLp.norm_apply_le (mixedPseudoGrad J (σ t) x) i) _
          _ ≤ ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
                (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) + M_pg :=
              add_le_add h_est_le (hM_pg x hx (σ t) hσt)
      have h_rhs_nonneg : 0 ≤ ((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
          (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) + M_pg := by positivity
      calc ‖inner ℝ (gradEstResidual J i mode (σ t) x y) (x i - aStar i)‖
          ≤ ‖gradEstResidual J i mode (σ t) x y‖ * ‖x i - aStar i‖ :=
            norm_inner_le_norm _ _
        _ ≤ (((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
              (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) + M_pg) * (R_A + ‖aStar‖) :=
            mul_le_mul h_res_le hxi_norm (norm_nonneg _) h_rhs_nonneg
    have hφx_int : Integrable (fun y : JointAction N d ↦ ‖φ (x, y)‖)
        (stdGaussian (JointAction N d)) :=
      hdom_y.mono'
        ((hφ_cont.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact hpt_y y)
    have hint_y : Integrable (fun y : JointAction N d ↦
        ‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) (stdGaussian (JointAction N d)) := by
      have h0 := integrable_norm_pow_mul_exp_shift_stdGaussian (N := N) (d := d)
        zero_le_one hα0 hα2 (norm_nonneg x) (σ t) 1
      refine h0.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_add_le x (σ t • y)).trans (by rw [norm_smul, Real.norm_eq_abs])) hα0)
          zero_le_one)) (by positivity)
    calc ∫ y : JointAction N d, ‖φ (x, y)‖ ∂(stdGaussian (JointAction N d))
        ≤ ∫ y : JointAction N d,
            (((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
              (‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)) + M_pg) * (R_A + ‖aStar‖)
            ∂(stdGaussian (JointAction N d)) := integral_mono hφx_int hdom_y hpt_y
      _ = (((2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t) *
            (∫ y : JointAction N d, ‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)
              ∂(stdGaussian (JointAction N d))) + M_pg) * (R_A + ‖aStar‖) := by
          rw [integral_mul_const, integral_add (hint_y.const_mul _) (integrable_const M_pg),
            integral_const_mul, integral_const, Measure.real, measure_univ,
            ENNReal.toReal_one, smul_eq_mul, one_mul]
      _ ≤ B_const := by
          dsimp [B_const]
          have hint_y2 : Integrable (fun y : JointAction N d ↦
              ‖y‖ ^ 1 * Real.exp (2 * ‖x + σ t • y‖ ^ α)) (stdGaussian (JointAction N d)) := by
            have h0 := integrable_norm_pow_mul_exp_shift_stdGaussian (N := N) (d := d)
              (by norm_num : (0 : ℝ) ≤ 2) hα0 hα2 (norm_nonneg x) (σ t) 1
            refine h0.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
                ((norm_add_le x (σ t • y)).trans (by rw [norm_smul, Real.norm_eq_abs])) hα0)
                (by norm_num))) (by positivity)
          have h12 : ∫ y : JointAction N d, ‖y‖ ^ 1 * Real.exp (1 * ‖x + σ t • y‖ ^ α)
                ∂(stdGaussian (JointAction N d)) ≤
              ∫ y : JointAction N d, ‖y‖ ^ 1 * Real.exp (2 * ‖x + σ t • y‖ ^ α)
                ∂(stdGaussian (JointAction N d)) :=
            integral_mono hint_y hint_y2 (fun y ↦ by gcongr; norm_num)
          have htail := h12.trans (hM_exp x hx_norm (σ t) hσt)
          have hcoeff : 0 ≤ (2 * C_J + C_J * Real.exp (R_A ^ α)) / σ t := by positivity
          gcongr

private lemma integrable_residual_norm_sq_traj {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {γ σ : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ_max : ℝ} (hσ_max : 0 < σ_max)
    {t : ℕ} (ht : 1 ≤ t) (hσt : σ t ∈ Set.Ioc 0 σ_max) (i : Fin N) :
    Integrable (fun ω ↦ ‖gradEstResidual J i mode (σ t) (μ t ω) (Z t ω)‖ ^ 2) P := by
  obtain ⟨B_res, hB_res_pos, hB_res⟩ :
      ∃ B_res > 0, ∀ x ∈ piLpStrategySet A,
        Integrable (fun y : JointAction N d ↦ ‖gradEstResidual J i mode (σ t) x y‖ ^ 2)
          (stdGaussian (JointAction N d)) ∧
        ∫ y : JointAction N d, ‖gradEstResidual J i mode (σ t) x y‖ ^ 2
          ∂(stdGaussian (JointAction N d)) ≤ B_res := by
    cases mode
    · obtain ⟨C₁, hC₁, h1⟩ :=
        exists_bound_integral_norm_sq_gradEstResidual_onePoint hgame hgrowth hσ_max
      refine ⟨C₁ * (d : ℝ) / (σ t) ^ 2 + 1, by positivity [hσt.1], fun x hx ↦ ?_⟩
      obtain ⟨hint, hle⟩ := h1 x hx (σ t) hσt i
      exact ⟨hint, hle.trans (by linarith)⟩
    · obtain ⟨C₂, hC₂, h2⟩ :=
        exists_bound_integral_norm_sq_gradEstResidual_twoPoint hgame hgrowth hσ_max
      refine ⟨C₂ * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1) + 1, by positivity, fun x hx ↦ ?_⟩
      obtain ⟨hint, hle⟩ := h2 x hx (σ t) hσt i
      exact ⟨hint, hle.trans (by linarith)⟩
  let φ : JointAction N d × JointAction N d → ℝ := fun p ↦
    ‖gradEstResidual J i mode (σ t) p.1 p.2‖ ^ 2
  have hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)) :=
    fun j ↦ (hgame.isConvexGame.contDiff j).continuous
  have hφ_cont : Continuous φ :=
    (continuous_gradEstResidual_pair hgame.isConvexGame hgrowth hσt.1 i mode).norm.pow 2
  have hμ_meas : Measurable (μ t) :=
    ((htraj.stronglyAdapted_state hJ_cont t).mono (ℱ.le t)).measurable
  have hZ_meas : Measurable (Z t) :=
    ((htraj.stronglyMeasurable_noise t).mono (ℱ.le (t + 1))).measurable
  have h_prod_meas : P.map (fun ω ↦ (μ t ω, Z t ω)) =
      (P.map (μ t)).prod (stdGaussian (JointAction N d)) := by
    rw [← htraj.law_noise t]
    exact indep_prod_measure_eq (ℱ.le t) (htraj.stronglyAdapted_state hJ_cont t).measurable
      hZ_meas (htraj.indep_noise t)
  refine (integrable_map_measure hφ_cont.aestronglyMeasurable
    (hμ_meas.prodMk hZ_meas).aemeasurable).mp ?_
  rw [h_prod_meas, integrable_prod_iff hφ_cont.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ piLpStrategySet A
    · exact (hB_res x hx).1
    · obtain ⟨C_unif, hC_unif_pos, h_unif⟩ :
          ∃ C_unif : ℝ, 0 < C_unif ∧
            ∀ y ∈ piLpStrategySet (fun i : Fin N ↦ ({x i} : Set (EuclideanSpace ℝ (Fin d)))),
              Integrable (fun z : JointAction N d ↦ ‖gradEstResidual J i mode (σ t) y z‖ ^ 2)
                (stdGaussian (JointAction N d)) := by
        have hcomp_univ : IsCompactConvexGame
            (fun i : Fin N ↦ ({x i} : Set (EuclideanSpace ℝ (Fin d)))) J :=
          isCompactConvexGame_iff.mpr
            ⟨isConvexGame_iff.mpr
              ⟨fun i ↦ ⟨Set.singleton_nonempty (x i), convex_singleton (x i), isClosed_singleton⟩,
              hgame.isConvexGame.contDiff, hgame.isConvexGame.convexOn⟩,
            fun _ ↦ isCompact_singleton⟩
        cases mode
        · obtain ⟨C₁, hC₁, h1⟩ :=
            exists_bound_integral_norm_sq_gradEstResidual_onePoint hcomp_univ hgrowth hσ_max
          exact ⟨C₁, hC₁, fun y hy ↦ (h1 y hy (σ t) hσt i).1⟩
        · obtain ⟨C₂, hC₂, h2⟩ :=
            exists_bound_integral_norm_sq_gradEstResidual_twoPoint hcomp_univ hgrowth hσ_max
          exact ⟨C₂, hC₂, fun y hy ↦ (h2 y hy (σ t) hσt i).1⟩
      exact h_unif x (fun i ↦ Set.mem_singleton (x i))
  · have h_bound : Integrable (fun x : JointAction N d ↦
        (piLpStrategySet A).indicator (fun _ ↦ B_res) x) (P.map (μ t)) := by
      refine (integrable_const B_res).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (aestronglyMeasurable_const.indicator
          (isCompact_piLpStrategySet hgame.isCompact).isClosed.measurableSet)
      · rw [Real.norm_eq_abs]
        by_cases hx_mem : x ∈ piLpStrategySet A
        · rw [Set.indicator_of_mem hx_mem, abs_of_nonneg hB_res_pos.le]
        · rw [Set.indicator_of_notMem hx_mem]
          simp [hB_res_pos.le]
    refine h_bound.mono' (hφ_cont.norm.aestronglyMeasurable.integral_prod_right') ?_
    have hae_mem : ∀ᵐ x ∂(P.map (μ t)), x ∈ piLpStrategySet A :=
      (ae_map_iff hμ_meas.aemeasurable
        (isCompact_piLpStrategySet hgame.isCompact).isClosed.measurableSet).mpr
        (ae_of_all _ fun ω ↦ htraj.state_mem ht ω)
    filter_upwards [hae_mem] with x hx
    rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_eq : (fun y : JointAction N d ↦ ‖φ (x, y)‖) = fun y ↦ φ (x, y) :=
      funext fun y ↦ Real.norm_of_nonneg (sq_nonneg _)
    rw [hnorm_eq]
    exact (hB_res x hx).2

private lemma condExp_norm_zerothOrderIter_succ_sub_sq_aux
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ_max : ℝ} (hσ_max : 0 < σ_max)
    {C_svs M_pg : ℝ} (hM_pg_pos : 0 < M_pg)
    (h_almost_svs : ∀ x ∈ piLpStrategySet A, ∀ s ∈ Set.Ioc 0 σ_max,
      -C_svs * (N : ℝ) * (d : ℝ) * s ^ 2 + ν * ‖x - aStar‖ ^ 2 ≤
        inner ℝ (mixedPseudoGrad J s x) (x - aStar))
    (hM_pg : ∀ x ∈ piLpStrategySet A, ∀ s ∈ Set.Ioc 0 σ_max,
      ‖mixedPseudoGrad J s x‖ ≤ M_pg)
    {t : ℕ} (ht : 1 ≤ t) (hγt : 0 < γ t) (hσt : σ t ∈ Set.Ioc 0 σ_max)
    {V_res : ℝ}
    (hV_res : ∀ x ∈ piLpStrategySet A, ∀ i : Fin N,
      ∫ y : JointAction N d, ‖gradEstResidual J i mode (σ t) x y‖ ^ 2
        ∂(stdGaussian (JointAction N d)) ≤ V_res) :
    P[fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
      (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
        2 * C_svs * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
        2 * M_pg ^ 2 * γ t ^ 2 +
        2 * (N : ℝ) * V_res * γ t ^ 2 := by
  obtain ⟨R_A, _, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  have hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)) :=
    fun j ↦ (hgame.isConvexGame.contDiff j).continuous
  have hμ_sm := htraj.stronglyAdapted_state hJ_cont t
  have hμ_meas : Measurable[ℱ t] (μ t) := hμ_sm.measurable
  have hZ_meas : Measurable (Z t) :=
    ((htraj.stronglyMeasurable_noise t).mono (ℱ.le (t + 1))).measurable
  let T1 : Ω → ℝ := fun ω ↦
    ‖μ t ω - aStar‖ ^ 2 -
      2 * γ t * inner ℝ (mixedPseudoGrad J (σ t) (μ t ω)) (μ t ω - aStar) +
      2 * γ t ^ 2 * ‖mixedPseudoGrad J (σ t) (μ t ω)‖ ^ 2
  let T2 : Ω → ℝ := fun ω ↦
    -2 * γ t * ∑ i : Fin N,
      inner ℝ (gradEstResidual J i mode (σ t) (μ t ω) (Z t ω)) (μ t ω i - aStar i)
  let T3 : Ω → ℝ := fun ω ↦
    2 * γ t ^ 2 * ∑ i : Fin N, ‖gradEstResidual J i mode (σ t) (μ t ω) (Z t ω)‖ ^ 2
  have hT1_sm : StronglyMeasurable[ℱ t] T1 := by
    have h_mpg_cont := continuous_mixedPseudoGrad hgame.isConvexGame hgrowth hσt.1
    have h_cont : Continuous (fun x : JointAction N d ↦
        ‖x - aStar‖ ^ 2 - 2 * γ t * inner ℝ (mixedPseudoGrad J (σ t) x) (x - aStar) +
          2 * γ t ^ 2 * ‖mixedPseudoGrad J (σ t) x‖ ^ 2) := by fun_prop
    exact h_cont.stronglyMeasurable.comp_measurable hμ_meas
  have hT1_int : Integrable T1 P := by
    let B1 : ℝ := (R_A + ‖aStar‖) ^ 2 +
      2 * γ t * (M_pg * (R_A + ‖aStar‖)) + 2 * γ t ^ 2 * M_pg ^ 2
    refine (integrable_const B1).mono'
      ((hT1_sm.mono (ℱ.le t)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have hx := htraj.state_mem ht ω
    have h1 : ‖μ t ω - aStar‖ ≤ R_A + ‖aStar‖ :=
      (norm_sub_le (μ t ω) aStar).trans (add_le_add_left (hR_A (μ t ω) hx) _)
    have h2 : ‖mixedPseudoGrad J (σ t) (μ t ω)‖ ≤ M_pg := hM_pg (μ t ω) hx (σ t) hσt
    have h3 : |inner ℝ (mixedPseudoGrad J (σ t) (μ t ω)) (μ t ω - aStar)| ≤
        M_pg * (R_A + ‖aStar‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul h2 h1 (norm_nonneg _) hM_pg_pos.le)
    rw [Real.norm_eq_abs, abs_le]
    dsimp [T1, B1]
    have hsq1 : ‖μ t ω - aStar‖ ^ 2 ≤ (R_A + ‖aStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : ‖mixedPseudoGrad J (σ t) (μ t ω)‖ ^ 2 ≤ M_pg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h_abs3 := abs_le.mp h3
    constructor
    · nlinarith [sq_nonneg (R_A + ‖aStar‖), sq_nonneg M_pg, sq_nonneg (γ t)]
    · nlinarith [sq_nonneg (R_A + ‖aStar‖), sq_nonneg M_pg, sq_nonneg (γ t)]
  have hT2_int : Integrable T2 P :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_residual_inner_traj htraj hgame hgrowth aStar hσ_max ht hσt i).const_mul
      (-2 * γ t)
  have hT3_int : Integrable T3 P :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_residual_norm_sq_traj htraj hgame hgrowth hσ_max ht hσt i).const_mul
      (2 * γ t ^ 2)
  have h_pt_le : (fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2) ≤ᵐ[P] fun ω ↦ T1 ω + T2 ω + T3 ω := by
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [htraj.step_eq]
    have hstep := norm_zerothOrderStep_sub_sq_le A hne hclosed hconv J mode (γ t) (σ t)
      (μ t ω) (Z t ω) hsvs.mem
    calc ‖zerothOrderStep A hne hclosed hconv J mode (γ t) (σ t) (μ t ω) (Z t ω) - aStar‖ ^ 2
        ≤ ‖μ t ω - aStar‖ ^ 2 -
            2 * γ t * inner ℝ (mixedPseudoGrad J (σ t) (μ t ω)) (μ t ω - aStar) -
            2 * γ t * ∑ i : Fin N,
              inner ℝ (gradEstResidual J i mode (σ t) (μ t ω) (Z t ω)) (μ t ω i - aStar i) +
            2 * γ t ^ 2 * ‖mixedPseudoGrad J (σ t) (μ t ω)‖ ^ 2 +
            2 * γ t ^ 2 * ∑ i : Fin N, ‖gradEstResidual J i mode (σ t) (μ t ω) (Z t ω)‖ ^ 2 :=
          hstep
      _ = T1 ω + T2 ω + T3 ω := by
          dsimp only [T1, T2, T3]
          ring
  have h_mono : P[fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2 | ℱ t] ≤ᵐ[P] P[T1 + T2 + T3 | ℱ t] :=
    condExp_mono (htraj.integrable_dist_sq hgame aStar (by omega : 1 ≤ t + 1))
      ((hT1_int.add hT2_int).add hT3_int) h_pt_le
  have hT1_ce : P[T1 | ℱ t] = T1 :=
    condExp_of_stronglyMeasurable (ℱ.le t) hT1_sm hT1_int
  have hT2_ce : P[T2 | ℱ t] =ᵐ[P] 0 := by
    let φ2 : JointAction N d × JointAction N d → ℝ := fun p ↦
      -2 * γ t * ∑ i : Fin N,
        inner ℝ (gradEstResidual J i mode (σ t) p.1 p.2) (p.1 i - aStar i)
    have hφ2_cont : Continuous φ2 := by
      have h_mpg_cont := continuous_mixedPseudoGrad hgame.isConvexGame hgrowth hσt.1
      have h_term : ∀ i : Fin N, Continuous (fun p : JointAction N d × JointAction N d ↦
          inner ℝ (gradEstResidual J i mode (σ t) p.1 p.2) (p.1 i - aStar i)) := by
        intro i
        have h_p1i : Continuous (fun p : JointAction N d × JointAction N d ↦ p.1 i) :=
          (PiLp.continuous_apply 2 _ i).comp continuous_fst
        exact (continuous_gradEstResidual_pair hgame.isConvexGame hgrowth hσt.1 i mode).inner
          (h_p1i.sub continuous_const)
      fun_prop
    have h_ce2 := condExp_comp_of_indep (ℱ.le t) hμ_meas hZ_meas
      (htraj.indep_noise t) hφ2_cont.measurable hT2_int
    filter_upwards [h_ce2] with ω hω
    simp only [Pi.zero_apply]
    rw [hω, htraj.law_noise t]
    dsimp only [φ2]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ ?_]
    swap
    · have hint : Integrable (gradEstResidual J i mode (σ t) (μ t ω))
          (stdGaussian (JointAction N d)) :=
        ((integrable_gradEst hgame.isConvexGame hgrowth i mode (σ t) (μ t ω)).sub
          (integrable_const (mixedPseudoGrad J (σ t) (μ t ω) i))).congr
          (ae_of_all _ fun z ↦ (gradEstResidual_apply J i mode (σ t) (μ t ω) z).symm)
      exact hint.inner_const (μ t ω i - aStar i)
    have h_each_zero : ∀ i : Fin N,
        ∫ y : JointAction N d,
          inner ℝ (gradEstResidual J i mode (σ t) (μ t ω) y) (μ t ω i - aStar i)
          ∂(stdGaussian (JointAction N d)) = 0 := by
      intro i
      have hint : Integrable (gradEstResidual J i mode (σ t) (μ t ω))
          (stdGaussian (JointAction N d)) :=
        ((integrable_gradEst hgame.isConvexGame hgrowth i mode (σ t) (μ t ω)).sub
          (integrable_const (mixedPseudoGrad J (σ t) (μ t ω) i))).congr
          (ae_of_all _ fun z ↦ (gradEstResidual_apply J i mode (σ t) (μ t ω) z).symm)
      have heq : (fun y : JointAction N d ↦
          inner ℝ (gradEstResidual J i mode (σ t) (μ t ω) y) (μ t ω i - aStar i)) =
          fun y ↦ (innerSL ℝ (μ t ω i - aStar i)) (gradEstResidual J i mode (σ t) (μ t ω) y) := by
        funext y; exact real_inner_comm _ _
      rw [heq, ContinuousLinearMap.integral_comp_comm (innerSL ℝ (μ t ω i - aStar i)) hint,
        integral_gradEstResidual_eq_zero hgame.isConvexGame hgrowth i mode hσt.1 (μ t ω),
        map_zero]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ h_each_zero i)
  have hT3_ce : P[T3 | ℱ t] ≤ᵐ[P] fun _ ↦ 2 * (N : ℝ) * V_res * γ t ^ 2 := by
    let φ3 : JointAction N d × JointAction N d → ℝ := fun p ↦
      2 * γ t ^ 2 * ∑ i : Fin N, ‖gradEstResidual J i mode (σ t) p.1 p.2‖ ^ 2
    have hφ3_cont : Continuous φ3 := by
      have h_term : ∀ i : Fin N, Continuous (fun p : JointAction N d × JointAction N d ↦
          ‖gradEstResidual J i mode (σ t) p.1 p.2‖ ^ 2) := fun i ↦
        (continuous_gradEstResidual_pair hgame.isConvexGame hgrowth hσt.1 i mode).norm.pow 2
      fun_prop
    have h_ce3 := condExp_comp_of_indep (ℱ.le t) hμ_meas hZ_meas
      (htraj.indep_noise t) hφ3_cont.measurable hT3_int
    filter_upwards [h_ce3] with ω hω
    rw [hω, htraj.law_noise t]
    dsimp only [φ3]
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun y : JointAction N d ↦ ‖gradEstResidual J i mode (σ t) (μ t ω) y‖ ^ 2)
          (stdGaussian (JointAction N d)) := by
      intro i _
      have hcomp_pt : IsCompactConvexGame
          (fun j : Fin N ↦ ({μ t ω j} : Set (EuclideanSpace ℝ (Fin d)))) J :=
        isCompactConvexGame_iff.mpr
          ⟨isConvexGame_iff.mpr
            ⟨fun j ↦ ⟨Set.singleton_nonempty (μ t ω j), convex_singleton (μ t ω j),
              isClosed_singleton⟩,
            hgame.isConvexGame.contDiff, hgame.isConvexGame.convexOn⟩,
          fun _ ↦ isCompact_singleton⟩
      cases mode
      · obtain ⟨C₁, _, h1⟩ :=
          exists_bound_integral_norm_sq_gradEstResidual_onePoint hcomp_pt hgrowth hσ_max
        exact (h1 (μ t ω) (fun _ ↦ Set.mem_singleton _) (σ t) hσt i).1
      · obtain ⟨C₂, _, h2⟩ :=
          exists_bound_integral_norm_sq_gradEstResidual_twoPoint hcomp_pt hgrowth hσ_max
        exact (h2 (μ t ω) (fun _ ↦ Set.mem_singleton _) (σ t) hσt i).1
    rw [integral_const_mul, integral_finsetSum _ hint_i]
    have hsum_le : ∑ i : Fin N,
        ∫ y : JointAction N d, ‖gradEstResidual J i mode (σ t) (μ t ω) y‖ ^ 2
          ∂(stdGaussian (JointAction N d)) ≤ (N : ℝ) * V_res := by
      calc ∑ i : Fin N, ∫ y : JointAction N d, ‖gradEstResidual J i mode (σ t) (μ t ω) y‖ ^ 2
              ∂(stdGaussian (JointAction N d))
          ≤ ∑ _i : Fin N, V_res :=
            Finset.sum_le_sum fun i _ ↦ hV_res (μ t ω) (htraj.state_mem ht ω) i
        _ = (N : ℝ) * V_res := by simp
    calc 2 * γ t ^ 2 * ∑ i : Fin N,
            ∫ y : JointAction N d, ‖gradEstResidual J i mode (σ t) (μ t ω) y‖ ^ 2
              ∂(stdGaussian (JointAction N d))
        ≤ 2 * γ t ^ 2 * ((N : ℝ) * V_res) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (N : ℝ) * V_res * γ t ^ 2 := by ring
  filter_upwards [h_mono, condExp_add (hT1_int.add hT2_int) hT3_int (ℱ t),
    condExp_add hT1_int hT2_int (ℱ t), hT2_ce, hT3_ce] with ω hle hadd1 hadd2 hce2 hce3
  simp only [Pi.add_apply, Pi.zero_apply] at hle hadd1 hadd2 hce2
  rw [hadd1, hadd2, hT1_ce, hce2, add_zero] at hle
  have hx := htraj.state_mem ht ω
  have hsvs_t := h_almost_svs (μ t ω) hx (σ t) hσt
  have hmpg_t := hM_pg (μ t ω) hx (σ t) hσt
  have hmpg_sq : ‖mixedPseudoGrad J (σ t) (μ t ω)‖ ^ 2 ≤ M_pg ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmpg_t 2
  dsimp [T1] at hle
  nlinarith [sq_nonneg (γ t)]

/-- **One-step conditional Lyapunov drift inequality (one-point mode, Eqs. (19)–(28))**:
for `t ≥ 1`, `0 < γ t`, and `σ t ∈ (0, σ_max]`,
`𝔼[‖μ(t+1) - a*‖² | ℱ_t] ≤ (1 - 2 ν γ_t) ‖μ(t) - a*‖² + C_bias N d γ_t σ_t² + C_var N d γ_t² / σ_t²`
`P`-almost everywhere. -/
theorem condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_onePoint
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .onePoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C_bias > 0, ∃ C_var > 0, ∀ t ≥ 1, 0 < γ t → σ t ∈ Set.Ioc 0 σ_max →
      P[fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
        (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
          C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
          C_var * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 := by
  obtain ⟨C_svs, hC_svs, h_almost_svs⟩ :=
    mixedPseudoGrad_almost_svs hgame hsvs hgrowth hlip hσ_max
  obtain ⟨M_pg, hM_pg_pos, hM_pg⟩ :=
    exists_bound_norm_mixedPseudoGrad hgame hgrowth hσ_max
  obtain ⟨C₁, hC₁, h_res_sq⟩ :=
    exists_bound_integral_norm_sq_gradEstResidual_onePoint hgame hgrowth hσ_max
  refine ⟨2 * C_svs + 1, by positivity, 2 * M_pg ^ 2 * σ_max ^ 2 + 2 * C₁ + 1, by positivity,
    fun t ht hγt hσt ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hsub : Subsingleton (JointAction 0 d) := ⟨fun x y ↦ PiLp.ext fun i ↦ Fin.elim0 i⟩
    have h0_succ : (fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2) = 0 :=
      funext fun ω ↦ by rw [Subsingleton.elim (μ (t + 1) ω) aStar]; simp
    rw [h0_succ, condExp_zero]
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [Subsingleton.elim (μ t ω) aStar]
    simp
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsub : Subsingleton (JointAction N 0) :=
      ⟨fun x y ↦ PiLp.ext fun i ↦ PiLp.ext fun k ↦ Fin.elim0 k⟩
    have h0_succ : (fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2) = 0 :=
      funext fun ω ↦ by rw [Subsingleton.elim (μ (t + 1) ω) aStar]; simp
    rw [h0_succ, condExp_zero]
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [Subsingleton.elim (μ t ω) aStar]
    simp
  have hNd_ge1 : (1 : ℝ) ≤ (N : ℝ) * (d : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
    nlinarith
  have haux := condExp_norm_zerothOrderIter_succ_sub_sq_aux htraj hgame hsvs hgrowth hσ_max
    hM_pg_pos h_almost_svs hM_pg ht hγt hσt
    (V_res := C₁ * (d : ℝ) / σ t ^ 2)
    (fun x hx i ↦ (h_res_sq x hx (σ t) hσt i).2)
  filter_upwards [haux] with ω hω
  refine hω.trans ?_
  have hσ2_pos : 0 < σ t ^ 2 := sq_pos_of_pos hσt.1
  have hσ2_le : σ t ^ 2 ≤ σ_max ^ 2 := pow_le_pow_left₀ hσt.1.le hσt.2 2
  have h_mpg_absorb : 2 * M_pg ^ 2 * γ t ^ 2 ≤
      (2 * M_pg ^ 2 * σ_max ^ 2) * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 := by
    rw [le_div_iff₀ hσ2_pos]
    have h1 : 2 * M_pg ^ 2 * γ t ^ 2 * σ t ^ 2 ≤
        (2 * M_pg ^ 2 * σ_max ^ 2) * ((N : ℝ) * (d : ℝ)) * γ t ^ 2 := by
      have : 0 ≤ 2 * M_pg ^ 2 * γ t ^ 2 := by positivity
      calc 2 * M_pg ^ 2 * γ t ^ 2 * σ t ^ 2
          ≤ 2 * M_pg ^ 2 * γ t ^ 2 * σ_max ^ 2 := mul_le_mul_of_nonneg_left hσ2_le this
        _ = (2 * M_pg ^ 2 * σ_max ^ 2) * 1 * γ t ^ 2 := by ring
        _ ≤ (2 * M_pg ^ 2 * σ_max ^ 2) * ((N : ℝ) * (d : ℝ)) * γ t ^ 2 := by gcongr
    linarith [show (2 * M_pg ^ 2 * σ_max ^ 2) * ((N : ℝ) * (d : ℝ)) * γ t ^ 2 =
      (2 * M_pg ^ 2 * σ_max ^ 2) * (N : ℝ) * (d : ℝ) * γ t ^ 2 by ring]
  have h_var_eq : 2 * (N : ℝ) * (C₁ * (d : ℝ) / σ t ^ 2) * γ t ^ 2 =
      2 * C₁ * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 := by ring
  have h_nonneg1 : 0 ≤ (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 := by positivity
  have h_nonneg2 : 0 ≤ (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 := by positivity
  calc (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
        2 * C_svs * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
        2 * M_pg ^ 2 * γ t ^ 2 +
        2 * (N : ℝ) * (C₁ * (d : ℝ) / σ t ^ 2) * γ t ^ 2
      ≤ (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
          (2 * C_svs + 1) * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
          (2 * M_pg ^ 2 * σ_max ^ 2 + 2 * C₁ + 1) * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 := by
        rw [h_var_eq]
        have hb : 2 * C_svs * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 ≤
            (2 * C_svs + 1) * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 := by nlinarith
        have hv : (2 * M_pg ^ 2 * σ_max ^ 2) * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 +
            2 * C₁ * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 ≤
            (2 * M_pg ^ 2 * σ_max ^ 2 + 2 * C₁ + 1) * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 := by
          rw [← add_div]; gcongr; nlinarith [show 0 ≤ (N : ℝ) * (d : ℝ) * γ t ^ 2 by positivity]
        linarith

/-- **One-step conditional Lyapunov drift inequality (two-point mode, Eqs. (19)–(28))**:
for `t ≥ 1`, `0 < γ t`, and `σ t ∈ (0, σ_max]`,
`𝔼[‖μ(t+1) - a*‖² | ℱ_t] ≤ (1 - 2 ν γ_t) ‖μ(t) - a*‖² + C_bias N d γ_t σ_t² + C_var N² d² γ_t²`
`P`-almost everywhere. -/
theorem condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_twoPoint
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .twoPoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C_bias > 0, ∃ C_var > 0, ∀ t ≥ 1, 0 < γ t → σ t ∈ Set.Ioc 0 σ_max →
      P[fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
        (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
          C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
          C_var * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2 := by
  obtain ⟨C_svs, hC_svs, h_almost_svs⟩ :=
    mixedPseudoGrad_almost_svs hgame hsvs hgrowth hlip hσ_max
  obtain ⟨M_pg, hM_pg_pos, hM_pg⟩ :=
    exists_bound_norm_mixedPseudoGrad hgame hgrowth hσ_max
  obtain ⟨C₂, hC₂, h_res_sq⟩ :=
    exists_bound_integral_norm_sq_gradEstResidual_twoPoint hgame hgrowth hσ_max
  refine ⟨2 * C_svs + 1, by positivity, 2 * M_pg ^ 2 + 6 * C₂ + 1, by positivity,
    fun t ht hγt hσt ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hsub : Subsingleton (JointAction 0 d) := ⟨fun x y ↦ PiLp.ext fun i ↦ Fin.elim0 i⟩
    have h0_succ : (fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2) = 0 :=
      funext fun ω ↦ by rw [Subsingleton.elim (μ (t + 1) ω) aStar]; simp
    rw [h0_succ, condExp_zero]
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [Subsingleton.elim (μ t ω) aStar]
    simp
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsub : Subsingleton (JointAction N 0) :=
      ⟨fun x y ↦ PiLp.ext fun i ↦ PiLp.ext fun k ↦ Fin.elim0 k⟩
    have h0_succ : (fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2) = 0 :=
      funext fun ω ↦ by rw [Subsingleton.elim (μ (t + 1) ω) aStar]; simp
    rw [h0_succ, condExp_zero]
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [Subsingleton.elim (μ t ω) aStar]
    simp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
  have hN1_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hd1_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hN2d2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith
  have hpoly_le : (N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1 ≤ 3 * (N : ℝ) * (d : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have haux := condExp_norm_zerothOrderIter_succ_sub_sq_aux htraj hgame hsvs hgrowth hσ_max
    hM_pg_pos h_almost_svs hM_pg ht hγt hσt
    (V_res := C₂ * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1))
    (fun x hx i ↦ (h_res_sq x hx (σ t) hσt i).2)
  filter_upwards [haux] with ω hω
  refine hω.trans ?_
  have h1 : 2 * M_pg ^ 2 * γ t ^ 2 ≤ 2 * M_pg ^ 2 * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2 := by
    have : 0 ≤ 2 * M_pg ^ 2 * γ t ^ 2 := by positivity
    nlinarith
  have h2 : 2 * (N : ℝ) * (C₂ * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1)) * γ t ^ 2 ≤
      6 * C₂ * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2 := by
    have : 0 ≤ 2 * (N : ℝ) * C₂ * γ t ^ 2 := by positivity
    nlinarith
  have h3 : 2 * C_svs * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 ≤
      (2 * C_svs + 1) * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 := by
    have : 0 ≤ (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 := by positivity
    nlinarith
  have h4 : 0 ≤ (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2 := by positivity
  linarith

end StochasticTrajectory

end Papers.arxiv_2304_02355


