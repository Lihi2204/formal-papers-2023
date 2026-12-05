module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_02423.BregmanStability
public import Papers.arxiv_2311_02423.OnePointMartingale

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Order.PartialSups
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Martingale and `L²` Maximal Noise Bounds for General `N`-Player One-Point MMW

Deterministic schedule helpers and `L²` martingale convergence and maximal-inequality bounds for
the `N`-player one-point bandit estimator `(1PE)` used in Theorem 4 (`\label{thm:VS}`,
`Body/GeneralGames.tex:31-60`, `Appendix/App-General.tex:113-431`) of `arXiv:2311.02423v1`.
All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Deterministic & Schedule Helpers -/

section DeterministicHelpers

private def reLm : ℂ →ₗ[ℝ] ℝ :=
  { toFun := Complex.re, map_add' := Complex.add_re, map_smul' := fun _ _ ↦ by simp }

private def imLm : ℂ →ₗ[ℝ] ℝ :=
  { toFun := Complex.im, map_add' := Complex.add_im, map_smul' := fun _ _ ↦ by simp }

private lemma coord_sum_smul {ι : Type*} {d : ι → Type*} (f : ℕ → JointMatrix d) (c : ℕ → ℝ)
    (n : ℕ) (i : ι) (a b : d i) (φ : ℂ →ₗ[ℝ] ℝ) :
    φ ((∑ k ∈ Finset.range n, c k • f k) i a b) = ∑ k ∈ Finset.range n, c k * φ (f k i a b) := by
  rw [show (∑ k ∈ Finset.range n, c k • f k) i a b = ∑ k ∈ Finset.range n, (c k • f k) i a b by
    simp [WithLp.ofLp_sum, Matrix.sum_apply], map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, Matrix.smul_apply, φ.map_smul, smul_eq_mul]

private lemma abs_coord_le_norm {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (X : JointMatrix d) (i : ι) (a b : d i) {φ : ℂ →ₗ[ℝ] ℝ} (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖) :
    |φ (X i a b)| ≤ ‖X‖ :=
  (hφ _).trans ((Matrix.norm_apply_le_frobenius_norm (X i) a b).trans (PiLp.norm_apply_le X i))

private lemma sm_coord {ι Ω : Type*} {d : ι → Type*} {m : MeasurableSpace Ω}
    {f : Ω → JointMatrix d} (hf : StronglyMeasurable[m] f) (i : ι) (a b : d i)
    {φ : ℂ →ₗ[ℝ] ℝ} (hφc : Continuous φ) : StronglyMeasurable[m] (fun ω ↦ φ (f ω i a b)) :=
  (hφc.comp ((continuous_apply_apply a b).comp
    (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i))).comp_stronglyMeasurable hf

/-- Any quantum game with at least one player and nonempty local spaces has nonempty outcomes. -/
lemma nonempty_outcomes_of_quantumGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame ι d Outcomes) : Nonempty Outcomes := by
  by_contra h; rw [not_nonempty_iff] at h
  have h01 : (0 : Matrix (∀ i, d i) (∀ i, d i) ℂ) = 1 :=
    (Finset.sum_eq_zero fun ω _ ↦ isEmptyElim ω).symm.trans G.povm_sum_eq_one
  have hval := congrArg (fun M : Matrix (∀ i, d i) (∀ i, d i) ℂ ↦
    M (fun i ↦ Classical.arbitrary (d i)) (fun i ↦ Classical.arbitrary (d i))) h01
  simp at hval

/-- If `∑ γ_t^2 / δ_t^2 < ∞` and `δ_t` is uniformly bounded above, then `γ_t → 0`. -/
lemma tendsto_zero_of_summable_sq_div_sq {ι : Type*} [Nonempty ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] {γ δ : ℕ → ℝ} (hγ_nn : ∀ t, 0 ≤ γ t)
    (hδ_pos : ∀ t, 0 < δ t) (hδ_safe : ∀ t i, δ t ≤ safetyRadius (d i))
    (hγδ2_sum : Summable (fun t ↦ (γ t) ^ 2 / (δ t) ^ 2)) : Tendsto γ atTop (𝓝 0) := by
  let i₀ : ι := Classical.arbitrary ι; let r₀ : ℝ := safetyRadius (d i₀)
  have hsq : Tendsto (fun t ↦ (γ t) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ sq_nonneg (γ t)) (fun t ↦ ?_)
      (by simpa using hγδ2_sum.tendsto_atTop_zero.const_mul (r₀ ^ 2))
    calc (γ t) ^ 2 = (δ t) ^ 2 * ((γ t) ^ 2 / (δ t) ^ 2) := by field_simp [(hδ_pos t).ne']
      _ ≤ r₀ ^ 2 * ((γ t) ^ 2 / (δ t) ^ 2) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hδ_pos t).le (hδ_safe t i₀) 2) (by positivity)
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hrt; exact hrt.congr fun t ↦ Real.sqrt_sq (hγ_nn t)

/-- Tail sums of a summable sequence become arbitrarily small after multiplication by a constant. -/
lemma eventually_mul_tsum_lt {f : ℕ → ℝ} (hf : Summable f) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, C * (∑' k, f (k + n)) < ε := by
  have h0 : Tendsto (fun n ↦ ∑' k, f (k + n)) atTop (𝓝 0) := by
    rw [show (fun n ↦ ∑' k, f (k + n)) = fun n ↦ (∑' k, f k) - ∑ k ∈ Finset.range n, f k from
      funext fun n ↦ by linarith [hf.sum_add_tsum_nat_add n]]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, f k)).sub hf.hasSum.tendsto_sum_nat
  exact (tendsto_order.mp (by simpa [mul_zero] using h0.const_mul C)).2 ε hε

/-- Finite partial sums of a shifted nonnegative tail are bounded by the full tail sum. -/
lemma mul_sum_range_le_of_tsum_lt {f : ℕ → ℝ} {C B : ℝ} (hC : 0 ≤ C)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_sum : Summable f) {T₀ : ℕ}
    (hlt : C * ∑' k, f (k + T₀) < B) (n : ℕ) : C * ∑ k ∈ Finset.range n, f (k + T₀) ≤ B :=
  ((mul_le_mul_of_nonneg_left (Summable.sum_le_tsum (Finset.range n) (fun k _ ↦ hf_nn (k + T₀))
    ((summable_nat_add_iff T₀).mpr hf_sum)) hC).trans_lt hlt).le

private lemma continuous_jointPayoffGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame ι d Outcomes) :
    Continuous G.jointPayoffGrad := by
  rw [show G.jointPayoffGrad = fun X ↦ WithLp.toLp 2 fun i ↦ G.payoffGrad i X from
    funext fun X ↦ PiLp.ext fun _ ↦ by simp]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ G.continuous_payoffGrad i)

/-- Uniform Frobenius norm bound on player payoff gradients over the compact joint spectraplex. -/
lemma exists_payoffGrad_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame ι d Outcomes) :
    ∃ M_V : ℝ, 1 ≤ M_V ∧ ∀ i, ∀ Z ∈ jointSpectraplex d, ‖G.payoffGrad i Z‖ ≤ M_V := by
  obtain ⟨C, hC⟩ := (isCompact_jointSpectraplex d).exists_bound_of_continuousOn
    (continuous_jointPayoffGrad G).continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun i Z hZ ↦ by
    rw [← G.jointPayoffGrad_apply Z i]
    exact (PiLp.norm_apply_le _ i).trans ((hC Z hZ).trans (le_max_right _ _))⟩

/-- Rayleigh quotient differences are invariant under traceless projection. -/
lemma rayleigh_sub_projTraceless_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {u w : EuclideanSpace ℂ m}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    RCLike.re (star u.ofLp ⬝ᵥ (projTraceless A).mulVec u.ofLp) -
      RCLike.re (star w.ofLp ⬝ᵥ (projTraceless A).mulVec w.ofLp) =
      RCLike.re (star u.ofLp ⬝ᵥ A.mulVec u.ofLp) - RCLike.re (star w.ofLp ⬝ᵥ A.mulVec w.ofLp) := by
  have hrew (B : Matrix m m ℂ) : RCLike.re (star u.ofLp ⬝ᵥ B.mulVec u.ofLp) -
      RCLike.re (star w.ofLp ⬝ᵥ B.mulVec w.ofLp) =
      RCLike.re (B * (pureStateDensity u - pureStateDensity w)).trace := by
    rw [← trace_mul_pureStateDensity B u, ← trace_mul_pureStateDensity B w, mul_sub,
      Matrix.trace_sub, map_sub]
  rw [hrew, hrew]; exact re_trace_projTraceless_mul_sub_of_isDensityMatrix hA
    (isDensityMatrix_pureStateDensity_iff.mpr hu) (isDensityMatrix_pureStateDensity_iff.mpr hw)

/-- Matrix relative entropy `realRelativeEntropy P X` is nonnegative for density matrices
`P, X` with `X` positive definite. -/
lemma realRelativeEntropy_nonneg_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {P X : Matrix m m ℂ} (hP : P.IsDensityMatrix) (hX : X.IsDensityMatrix) (hpos : X.PosDef) :
    0 ≤ Matrix.realRelativeEntropy P X := by
  have hker : LinearMap.ker X.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hpos.mulVec_injective]; exact bot_le
  nlinarith [hP.half_frobenius_norm_sub_sq_le_realRelativeEntropy hX hker, sq_nonneg ‖P - X‖]

private lemma integrable_norm_sq_of_sm_bdd {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {f : Ω → E}
    (hf_sm : StronglyMeasurable f) (hf_bdd : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact integrable_of_stronglyMeasurable_bounded ((continuous_norm.pow 2).comp_stronglyMeasurable
    hf_sm) ⟨(max C 0) ^ 2, fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hC ω).trans (le_max_left _ _)) 2⟩

private lemma integrable_sq_real_of_sm_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_sm : StronglyMeasurable f)
    (hf_bdd : ∃ C : ℝ, ∀ ω, |f ω| ≤ C) : Integrable (fun ω ↦ (f ω) ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_sm_bdd hf_sm (by
    obtain ⟨C, hC⟩ := hf_bdd; exact ⟨C, fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω⟩)

private lemma condExp_finsetSum_ae_eq_zero {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {s : Finset α} {f : α → Ω → ℝ}
    (hint : ∀ a ∈ s, Integrable (f a) μ) (h0 : ∀ a ∈ s, μ[f a | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ∑ a ∈ s, f a ω | m] =ᵐ[μ] 0 := by
  rw [show (fun ω ↦ ∑ a ∈ s, f a ω) = ∑ a ∈ s, f a by funext ω; simp [Finset.sum_apply]]
  filter_upwards [condExp_finsetSum (m := m) hint, (ae_ball_iff s.countable_toSet).mpr h0]
    with ω hs hall; rw [hs, Finset.sum_apply]; exact Finset.sum_eq_zero hall

end DeterministicHelpers

/-! ### Section 2: General `N`-Player One-Point Noise Martingale & `L²` Bounds -/

section PartialSumMartingale

/-- Partial sum `∑_{k < n} ξ k ω` of a scalar stochastic increment sequence. -/
def partialSum {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, ξ k ω

/-- Definitional equation for `partialSum`. -/
theorem partialSum_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum ξ n ω = ∑ k ∈ Finset.range n, ξ k ω := by rfl

private lemma partialSum_bounded {Ω : Type*} {ξ : ℕ → Ω → ℝ}
    (hξ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |ξ k ω| ≤ C) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, |partialSum ξ n ω| ≤ C := by
  choose Cf hCf using hξ_bdd
  exact ⟨∑ k ∈ Finset.range n, max (Cf k) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun ω ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun k _ ↦ (hCf k ω).trans (le_max_left _ _)⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}

private lemma partialSum_stronglyAdapted (hξ_sm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ξ k)) :
    StronglyAdapted 𝒢 (partialSum ξ) := fun n ↦
  Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k hk ↦
    (hξ_sm k).mono (𝒢.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma partialSum_memLp_two (hξ_sm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ξ k))
    (hξ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |ξ k ω| ≤ C) (n : ℕ) : MemLp (partialSum ξ n) 2 μ := by
  obtain ⟨C, _, hC⟩ := partialSum_bounded hξ_bdd n
  exact MemLp.of_bound ((partialSum_stronglyAdapted hξ_sm n).mono (𝒢.le n)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)

private lemma martingale_partialSum (hξ_sm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ξ k))
    (hξ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |ξ k ω| ≤ C) (hξ_ce : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0) :
    Martingale (partialSum ξ) 𝒢 μ := by
  have hadp := partialSum_stronglyAdapted hξ_sm
  have hint (n : ℕ) : Integrable (partialSum ξ n) μ := by
    obtain ⟨C, _, hC⟩ := partialSum_bounded hξ_bdd n
    exact integrable_of_stronglyMeasurable_bounded ((hadp n).mono (𝒢.le n))
      ⟨C, fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω⟩
  refine martingale_nat hadp hint fun n ↦ ?_
  obtain ⟨C, hC⟩ := hξ_bdd n
  have hξ_int := integrable_of_stronglyMeasurable_bounded (μ := μ) ((hξ_sm n).mono (𝒢.le (n + 1)))
    ⟨C, fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω⟩
  rw [show partialSum ξ (n + 1) = partialSum ξ n + ξ n by
    funext ω; simp [partialSum, Finset.sum_range_succ]]
  filter_upwards [condExp_add (m := 𝒢 n) (hint n) hξ_int, hξ_ce n] with ω ha h0
  rw [ha, Pi.add_apply, condExp_of_stronglyMeasurable (𝒢.le n) (hadp n) (hint n), h0,
    Pi.zero_apply, add_zero]

private lemma integral_sq_partialSum_eq (hξ_sm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ξ k))
    (hξ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |ξ k ω| ≤ C) (hξ_ce : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0) (n : ℕ) :
    ∫ ω, (partialSum ξ n ω) ^ 2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, (ξ k ω) ^ 2 ∂μ := by
  have hadp := partialSum_stronglyAdapted hξ_sm
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    obtain ⟨Cm, hCm0, hCm⟩ := partialSum_bounded hξ_bdd n; obtain ⟨Cξ, hCξ⟩ := hξ_bdd n
    have hM_sm := (hadp n).mono (𝒢.le n); have hξ_sm' := (hξ_sm n).mono (𝒢.le (n + 1))
    have hM_sq := integrable_sq_real_of_sm_bdd (μ := μ) hM_sm ⟨Cm, hCm⟩
    have hξ_sq := integrable_sq_real_of_sm_bdd (μ := μ) hξ_sm' ⟨Cξ, hCξ⟩
    have hξ_int := integrable_of_stronglyMeasurable_bounded (μ := μ) hξ_sm'
      ⟨Cξ, fun ω ↦ by rw [Real.norm_eq_abs]; exact hCξ ω⟩
    have hcr_int : Integrable (fun ω ↦ partialSum ξ n ω * ξ n ω) μ :=
      integrable_of_stronglyMeasurable_bounded (hM_sm.mul hξ_sm') ⟨Cm * max Cξ 0, fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCm ω) ((hCξ ω).trans (le_max_left _ _)) (abs_nonneg _) hCm0⟩
    have hce : μ[partialSum ξ n * ξ n | 𝒢 n] =ᵐ[μ] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hadp n) hcr_int hξ_int,
        hξ_ce n] with ω h1 h2; rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    have hcr : ∫ ω, partialSum ξ n ω * ξ n ω ∂μ = 0 := by
      rw [show (fun ω ↦ partialSum ξ n ω * ξ n ω) = partialSum ξ n * ξ n from rfl,
        ← integral_condExp (𝒢.le n), integral_congr_ae hce]; simp
    have h12 : Integrable (fun ω ↦ (partialSum ξ n ω) ^ 2 + 2 * (partialSum ξ n ω * ξ n ω)) μ :=
      hM_sq.add (hcr_int.const_mul 2)
    rw [show (fun ω ↦ (partialSum ξ (n + 1) ω) ^ 2) =
        fun ω ↦ ((partialSum ξ n ω) ^ 2 + 2 * (partialSum ξ n ω * ξ n ω)) + (ξ n ω) ^ 2 from
        funext fun ω ↦ by simp only [partialSum, Finset.sum_range_succ]; ring,
      integral_add h12 hξ_sq, integral_add hM_sq (hcr_int.const_mul 2),
      integral_const_mul, hcr, mul_zero, add_zero, ih, Finset.sum_range_succ]

private lemma ae_exists_tendsto_partialSum_of_summable_sq
    (hξ_sm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ξ k))
    (hξ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |ξ k ω| ≤ C) (hξ_ce : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0)
    (hsum : Summable (fun k ↦ ∫ ω, (ξ k ω) ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ r : ℝ, Tendsto (fun n ↦ partialSum ξ n ω) atTop (𝓝 r) := by
  have hM := martingale_partialSum hξ_sm hξ_bdd hξ_ce; set S_tot : ℝ := ∑' k, ∫ ω, (ξ k ω) ^ 2 ∂μ
  refine hM.submartingale.exists_ae_tendsto_of_bdd <| lt_of_le_of_lt (iSup_le fun n ↦ ?_)
    (ENNReal.ofReal_lt_top (r := 1 + S_tot))
  have hM_int := hM.integrable n
  have hM_sq : Integrable (fun ω ↦ (partialSum ξ n ω) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using (partialSum_memLp_two hξ_sm hξ_bdd n).integrable_sq
  have hL1_le : ∫ ω, ‖partialSum ξ n ω‖ ∂μ ≤ 1 + S_tot := by
    have h1 : ∫ ω, ‖partialSum ξ n ω‖ ∂μ ≤ ∫ ω, (1 + (partialSum ξ n ω) ^ 2) ∂μ :=
      integral_mono hM_int.norm ((integrable_const 1).add hM_sq) fun ω ↦ by
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (partialSum ξ n ω), sq_nonneg (|partialSum ξ n ω| -
          1)]
    rw [integral_add (integrable_const 1) hM_sq, integral_const, probReal_univ, smul_eq_mul,
      mul_one, integral_sq_partialSum_eq hξ_sm hξ_bdd hξ_ce n] at h1
    linarith [Summable.sum_le_tsum (Finset.range n)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum]
  rw [eLpNorm_one_eq_lintegral_eNorm hM_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hM_int]
  exact ENNReal.ofReal_le_ofReal hL1_le

private lemma doob_bad_prob_le_of_tsum (hξ_sm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ξ k))
    (hξ_bdd : ∀ k, ∃ C : ℝ, ∀ ω, |ξ k ω| ≤ C) (hξ_ce : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0)
    {f : ℕ → ℝ} {T₀ : ℕ} {C_var c η_target : ℝ} (hC : 0 ≤ C_var) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_sum : Summable f) (hc : 0 < c) (hvar : ∀ k, ∫ ω, (ξ k ω) ^ 2 ∂μ ≤ C_var * f (k + T₀))
    (htsum : (4 * C_var) * ∑' k, f (k + T₀) < c ^ 2 * η_target) :
    μ (⋃ k : ℕ, {ω | c ≤ |partialSum ξ k ω|}) ≤ ENNReal.ofReal η_target := by
  let M := partialSum ξ; have hM_mart := martingale_partialSum hξ_sm hξ_bdd hξ_ce
  let A : ℕ → Set Ω := fun n ↦ ⋃ k ≤ n, {ω | c ≤ |M k ω|}
  have hA_mono : Monotone A := fun _ _ hmn ω hω ↦ by
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    exact let ⟨k, hk, hge⟩ := hω; ⟨k, hk.trans hmn, hge⟩
  have hA_union : (⋃ n, A n) = ⋃ k : ℕ, {ω | c ≤ |M k ω|} := by
    ext ω; simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, k, le_rfl, h⟩⟩
  have hA_le (n : ℕ) : μ (A n) ≤ ENNReal.ofReal η_target := by
    let S : Ω → ℝ := partialSups (fun k ω ↦ ‖M k ω‖) n
    have hS_nn (ω : Ω) : 0 ≤ S ω := le_trans (norm_nonneg (M 0 ω))
      (le_partialSups_of_le (fun k ω ↦ ‖M k ω‖) (Nat.zero_le n) ω)
    have hS_sq_le : ∫ ω, (S ω) ^ 2 ∂μ ≤ c ^ 2 * η_target := by
      have hdoob := hM_mart.integral_sq_partialSups_norm_le n (partialSum_memLp_two hξ_sm hξ_bdd n)
      have hiso : ∫ ω, ‖M n ω‖ ^ 2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, (ξ k ω) ^ 2 ∂μ := by
        simpa [Real.norm_eq_abs, sq_abs] using integral_sq_partialSum_eq hξ_sm hξ_bdd hξ_ce n
      have hsum_le : 4 * ∑ k ∈ Finset.range n, ∫ ω, (ξ k ω) ^ 2 ∂μ ≤ c ^ 2 * η_target :=
        ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦ hvar k).trans_eq
          (Finset.mul_sum _ _ _).symm) (by norm_num)).trans_eq (by ring)).trans <|
          mul_sum_range_le_of_tsum_lt (by positivity) hf_nn hf_sum htsum n
      linarith
    have hS_sm : StronglyMeasurable S := by
      clear hS_sq_le hS_nn; induction n with
      | zero => simpa [S, partialSups_zero] using ((hM_mart.stronglyAdapted 0).mono (𝒢.le 0)).norm
      | succ m ihm =>
        rw [show S = fun ω ↦ max (partialSups (fun k ω ↦ ‖M k ω‖) m ω) ‖M (m + 1) ω‖ from
          funext fun ω ↦ congrFun (partialSups_succ (fun k ω ↦ ‖M k ω‖) m) ω]
        exact ihm.sup (((hM_mart.stronglyAdapted (m + 1)).mono (𝒢.le (m + 1))).norm)
    have hS_bdd : ∃ C : ℝ, ∀ ω, |S ω| ≤ C := by
      choose Cf hCf0 hCf using fun k ↦ partialSum_bounded hξ_bdd k
      exact ⟨∑ k ∈ Finset.range (n + 1), Cf k, fun ω ↦ by
        rw [abs_of_nonneg (hS_nn ω)]
        exact partialSups_le (fun k ω ↦ ‖M k ω‖) n (fun _ ↦ ∑ k ∈ Finset.range (n + 1), Cf k)
          (fun k hk ω' ↦ (by rw [Real.norm_eq_abs]; exact hCf k ω' : ‖M k ω'‖ ≤ Cf k).trans <|
            Finset.single_le_sum (fun m _ ↦ hCf0 m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
          ω⟩
    have hsub : A n ⊆ {ω | c ^ 2 ≤ (S ω) ^ 2} := fun ω hω ↦ by
      simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
      exact let ⟨k, hk, hge⟩ := hω
        pow_le_pow_left₀ hc.le (hge.trans (le_partialSups_of_le (fun j ω ↦ ‖M j ω‖) hk ω)) 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦
      sq_nonneg (S ω)) (integrable_sq_real_of_sm_bdd (μ := μ) hS_sm hS_bdd) (c ^ 2)
    have hreal : μ.real {ω | c ^ 2 ≤ (S ω) ^ 2} ≤ η_target := by nlinarith [sq_pos_of_pos hc]
    exact (measure_mono hsub).trans <| (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hreal)
  change μ (⋃ k : ℕ, {ω | c ≤ |M k ω|}) ≤ ENNReal.ofReal η_target; rw [← hA_union]
  exact le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop hA_mono)
    (Filter.Eventually.of_forall hA_le)

end PartialSumMartingale

section GeneralNoiseMartingale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]

/-- Real coordinate dimension `2 ∑_i |d i|^2` of `JointMatrix d`. -/
abbrev coordDim (d : ι → Type*) [∀ i, Fintype (d i)] : ℕ :=
  2 * ∑ i : ι, Fintype.card (d i) * Fintype.card (d i)

/-- Frobenius-norm bias constant for the `N`-player one-point estimator. -/
abbrev biasNormConst (d : ι → Type*) [∀ i, Fintype (d i)] (L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (onePointMaxTangentDim d : ℝ) * L * (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)

/-- Inner-product bias constant for the `N`-player one-point estimator. -/
abbrev biasConst (d : ι → Type*) [∀ i, Fintype (d i)] (L : ℝ) : ℝ :=
  Real.sqrt (2 * (Fintype.card ι : ℝ)) * biasNormConst d L

/-- Quadratic second-moment constant for the `N`-player one-point estimator. -/
abbrev errConst (d : ι → Type*) [∀ i, Fintype (d i)] (B : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)

/-- Traceless-projected payoff gradient evaluated at the `δ`-pivoted joint state. -/
def pivotGrad (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d) :
    JointMatrix d := jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ))

/-- Definitional equation for `pivotGrad`. -/
theorem pivotGrad_def (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d) :
    pivotGrad G δ X = jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ)) := by rfl

private lemma continuous_pivotGrad (G : QuantumGame ι d Outcomes) (δ : ℝ) :
    Continuous (pivotGrad G δ) := by
  let projLM : JointMatrix d →ₗ[ℝ] JointMatrix d :=
    { toFun := jointProjTraceless, map_add' := jointProjTraceless_add
      map_smul' := fun c V ↦ jointProjTraceless_smul c V }
  have hproj : Continuous (jointProjTraceless (d := d)) :=
    (projLM.mkContinuous 1 fun V ↦
      (norm_jointProjTraceless_le V).trans_eq (one_mul _).symm).continuous
  have hpiv : Continuous (fun X : JointMatrix d ↦ jointPivot d X δ) := by
    rw [show (fun X : JointMatrix d ↦ jointPivot d X δ) = fun X ↦ WithLp.toLp 2 fun i ↦
        X i + (δ / safetyRadius (d i)) • (refMatrix (d i) - X i) by
      funext X; ext i; simp [jointPivot_apply, pivotMatrix_def]]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      let hi := PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i
      hi.add ((continuous_const.sub hi).const_smul (δ / safetyRadius (d i))))
  exact hproj.comp ((continuous_jointPayoffGrad G).comp hpiv)

private lemma pivotGrad_isHermitian (G : QuantumGame ι d Outcomes) (δ : ℝ)
    (X : JointMatrix d) (i : ι) : (pivotGrad G δ X i).IsHermitian := by
  dsimp only [pivotGrad]; rw [jointProjTraceless_apply]
  exact (mem_tangentSpace_iff.mp (projTraceless_mem_tangentSpace _)).1

private lemma exists_pivotGrad_bound [∀ i, Nontrivial (d i)] (G : QuantumGame ι d Outcomes) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ jointSpectraplex d, ∀ δ : ℝ, 0 ≤ δ →
      (∀ i, δ ≤ safetyRadius (d i)) → ‖pivotGrad G δ X‖ ≤ C := by
  have hcont : Continuous (fun X : JointMatrix d ↦ jointProjTraceless (G.jointPayoffGrad X)) := by
    rw [show (fun X : JointMatrix d ↦ jointProjTraceless (G.jointPayoffGrad X)) = pivotGrad G 0 by
      funext X; dsimp only [pivotGrad]; congr 2; ext i; simp [jointPivot_apply, pivotMatrix_def]]
    exact continuous_pivotGrad G 0
  obtain ⟨C, hC⟩ := (isCompact_jointSpectraplex d).exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun X hX δ hδ0 hδr ↦
    (hC _ (mem_jointSpectraplex_of_forall fun i ↦ by
      rw [jointPivot_apply]
      exact mem_spectraplex_iff.mp <| pivotMatrix_mem_spectraplex (Fintype.one_lt_card (α := d i))
        (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i)) hδ0 (hδr i))).trans
      (le_max_left _ _)⟩

private def coordCLM (i : ι) (a b : d i) (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖) :
    JointMatrix d →L[ℝ] ℝ :=
  let lm : JointMatrix d →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ φ (X i a b), map_add' := fun _ _ ↦ by simp
      map_smul' := fun c X ↦ by
        rw [PiLp.smul_apply, Matrix.smul_apply, φ.map_smul, RingHom.id_apply, smul_eq_mul] }
  lm.mkContinuous 1 fun X ↦ by rw [Real.norm_eq_abs, one_mul]; exact abs_coord_le_norm X i a b hφ

section ProcessNoise

variable [∀ i, Nontrivial (d i)] {G : QuantumGame ι d Outcomes} {Ω : Type*}
  [mΩ : MeasurableSpace Ω]

/-- Zero-mean one-point martingale-difference noise `V̂_t - pivotGrad G δ_t X_t`. -/
def stepNoise (P : OnePointProcess G Ω) (t : ℕ) (ω : Ω) : JointMatrix d :=
  P.est t ω - pivotGrad G (P.δ t) (P.primalSeq ω t)

/-- Definitional equation for `stepNoise`. -/
theorem stepNoise_def (P : OnePointProcess G Ω) (t : ℕ) (ω : Ω) :
    stepNoise P t ω = P.est t ω - pivotGrad G (P.δ t) (P.primalSeq ω t) := by rfl

private abbrev shiftFilt (P : OnePointProcess G Ω) (T₀ : ℕ) : Filtration ℕ mΩ :=
  { seq := fun k ↦ P.ℱ (k + T₀), mono' := fun _ _ hij ↦ P.ℱ.mono (Nat.add_le_add_right hij T₀)
    le' := fun k ↦ P.ℱ.le (k + T₀) }

/-- Shifted partial sum of weighted vector-valued one-point noise increments. -/
abbrev vecNoiseSum (P : OnePointProcess G Ω) (T₀ k : ℕ) (ω : Ω) : JointMatrix d :=
  ∑ j ∈ Finset.range k, P.γ (j + T₀) • stepNoise P (j + T₀) ω

/-- Definitional equation for `vecNoiseSum`. -/
theorem vecNoiseSum_def (P : OnePointProcess G Ω) (T₀ k : ℕ) (ω : Ω) :
    vecNoiseSum P T₀ k ω = ∑ j ∈ Finset.range k, P.γ (j + T₀) • stepNoise P (j + T₀) ω := by rfl

/-- Shifted scalar martingale increment `γ_{k+T₀} ⟨stepNoise, X_{k+T₀} - X*⟩`. -/
abbrev scalarNoiseStep (P : OnePointProcess G Ω) (Xstar : JointMatrix d)
    (T₀ k : ℕ) (ω : Ω) : ℝ :=
  P.γ (k + T₀) * jointReTraceCLM (stepNoise P (k + T₀) ω) (P.primalSeq ω (k + T₀) - Xstar)

/-- Definitional equation for `scalarNoiseStep`. -/
theorem scalarNoiseStep_def (P : OnePointProcess G Ω) (Xstar : JointMatrix d)
    (T₀ k : ℕ) (ω : Ω) :
    scalarNoiseStep P Xstar T₀ k ω =
      P.γ (k + T₀) * jointReTraceCLM (stepNoise P (k + T₀) ω) (P.primalSeq ω (k + T₀) - Xstar) := by
  rfl

private lemma stepNoise_isHermitian (P : OnePointProcess G Ω) (t : ℕ) (ω : Ω) (i : ι) :
    (stepNoise P t ω i).IsHermitian :=
  (P.est_isHermitian t ω i).sub (pivotGrad_isHermitian G (P.δ t) (P.primalSeq ω t) i)

/-- Bias bound between `pivotGrad` and the traceless-projected gradient at `X_t`. -/
lemma norm_pivotGrad_sub_le [Nonempty ι] (P : OnePointProcess G Ω) {L : ℝ} (hL_nn : 0 ≤ L)
    (hSmooth : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖) (t : ℕ) (ω : Ω) :
    ‖pivotGrad G (P.δ t) (P.primalSeq ω t) -
        jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))‖ ≤
      biasNormConst d L * P.δ t := by
  have hle := norm_avg_onePointInnerAvg_sub_projTraceless_le G
    (P.primalSeq_mem_jointSpectraplex ω t) (card_basisIndex_le_onePointMaxTangentDim d)
    hL_nn hSmooth (P.δ_pos t) (P.δ_le_safetyRadius t)
  rwa [avg_onePointInnerAvg_eq_projTraceless_pivot G (P.primalSeq ω t) (P.δ_pos t).ne'] at hle

/-- Deterministic Frobenius norm bound on the one-point estimator `P.est t ω`. -/
lemma norm_est_le_sqrt_bound (P : OnePointProcess G Ω) (t : ℕ) {B : ℝ}
    (hB : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) (ω : Ω) :
    ‖P.est t ω‖ ≤ Real.sqrt
      ((Fintype.card ι : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 / (P.δ t) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), OnePointProcess.est_def]
  exact Real.sqrt_le_sqrt <| norm_onePointEst_sq_le G
    (card_basisIndex_le_onePointMaxTangentDim d) (fun i ↦ hB i (P.outcome t ω)) (P.dirIdx t ω)

private lemma stepNoise_stronglyMeasurable_succ (P : OnePointProcess G Ω) (t : ℕ) :
    StronglyMeasurable[P.ℱ (t + 1)] (stepNoise P t) := by
  have : IsTopologicalAddGroup (JointMatrix d) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  exact (P.est_stronglyMeasurable_succ t).sub
    (((continuous_pivotGrad G (P.δ t)).comp_stronglyMeasurable
      (P.primalSeq_stronglyMeasurable t)).mono (P.ℱ.mono (Nat.le_succ t)))

private lemma stepNoise_bounded (P : OnePointProcess G Ω) (t : ℕ) :
    ∃ C : ℝ, ∀ ω, ‖stepNoise P t ω‖ ≤ C := by
  obtain ⟨B, _, _, _, _, _, hB_obs, _, _, _⟩ := G.exists_payoff_bounds
  obtain ⟨Cavg, _, hCavg⟩ := exists_pivotGrad_bound G
  exact ⟨Real.sqrt ((Fintype.card ι : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 /
      (P.δ t) ^ 2) + Cavg, fun ω ↦ (norm_sub_le _ _).trans <| add_le_add
    (norm_est_le_sqrt_bound P t hB_obs ω)
    (hCavg _ (P.primalSeq_mem_jointSpectraplex ω t) (P.δ t) (P.δ_pos t).le
      (P.δ_le_safetyRadius t))⟩

private lemma condExp_stepNoise_ae_eq_zero (P : OnePointProcess G Ω) (t : ℕ) :
    P.μ[stepNoise P t | P.ℱ t] =ᵐ[P.μ] 0 := by
  let _ := P.isProbabilityMeasure
  let _ : ContinuousENorm (JointMatrix d) :=
    SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
  obtain ⟨B, _, _, _, _, _, hB_obs, _, _, _⟩ := G.exists_payoff_bounds
  obtain ⟨Cavg, _, hCavg⟩ := exists_pivotGrad_bound G
  let avg := fun ω ↦ pivotGrad G (P.δ t) (P.primalSeq ω t)
  have hest_int := integrable_of_stronglyMeasurable_bounded (μ := P.μ)
    ((P.est_stronglyMeasurable_succ t).mono (P.ℱ.le (t + 1))) ⟨_, norm_est_le_sqrt_bound P t hB_obs⟩
  have havg_sm : StronglyMeasurable[P.ℱ t] avg :=
    (continuous_pivotGrad G (P.δ t)).comp_stronglyMeasurable (P.primalSeq_stronglyMeasurable t)
  have havg_int := integrable_of_stronglyMeasurable_bounded (μ := P.μ) (havg_sm.mono (P.ℱ.le t))
    ⟨Cavg, fun ω ↦ hCavg _ (P.primalSeq_mem_jointSpectraplex ω t) (P.δ t) (P.δ_pos t).le
      (P.δ_le_safetyRadius t)⟩
  filter_upwards [condExp_sub (m := P.ℱ t) hest_int havg_int, P.condExp_est_ae_eq t] with ω hs hce
  change P.μ[P.est t - avg | P.ℱ t] ω = 0
  rw [hs, Pi.sub_apply, hce, condExp_of_stronglyMeasurable (P.ℱ.le t) havg_sm havg_int]
  dsimp only [avg, pivotGrad]; rw [sub_self]

private lemma condExp_coord_stepNoise_ae_eq_zero (P : OnePointProcess G Ω) (t : ℕ) (i : ι)
    (a b : d i) (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖) :
    P.μ[fun ω ↦ φ (stepNoise P t ω i a b) | P.ℱ t] =ᵐ[P.μ] 0 := by
  let _ := P.isProbabilityMeasure
  let _ : ContinuousENorm (JointMatrix d) :=
    SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
  let L := coordCLM i a b φ hφ
  have hnoise_int := integrable_of_stronglyMeasurable_bounded (μ := P.μ)
    ((stepNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1))) (stepNoise_bounded P t)
  filter_upwards [L.comp_condExp_comm (m := P.ℱ t) hnoise_int,
    condExp_stepNoise_ae_eq_zero P t] with ω h1 h2
  change P.μ[⇑L ∘ stepNoise P t | P.ℱ t] ω = 0
  rw [show P.μ[⇑L ∘ stepNoise P t | P.ℱ t] ω = L (P.μ[stepNoise P t | P.ℱ t] ω) from h1.symm,
    show P.μ[stepNoise P t | P.ℱ t] ω = 0 from h2, map_zero]

private lemma condExp_jointReTraceCLM_stepNoise_ae_eq_zero (P : OnePointProcess G Ω) (t : ℕ)
    {g : Ω → JointMatrix d} (hg_sm : StronglyMeasurable[P.ℱ t] g)
    (hg_bdd : ∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) :
    P.μ[fun ω ↦ jointReTraceCLM (stepNoise P t ω) (g ω) | P.ℱ t] =ᵐ[P.μ] 0 := by
  let _ := P.isProbabilityMeasure
  obtain ⟨Cn, hCn⟩ := stepNoise_bounded P t; obtain ⟨Cg, hCg⟩ := hg_bdd
  have hnoise_sm := (stepNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1))
  have hterm (i : ι) (a b : d i) (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖)
      (hφc : Continuous φ) :
      Integrable (fun ω ↦ φ (stepNoise P t ω i a b) * φ (g ω i b a)) P.μ ∧
        P.μ[fun ω ↦ φ (stepNoise P t ω i a b) * φ (g ω i b a) | P.ℱ t] =ᵐ[P.μ] 0 := by
    have hf_sm := sm_coord hnoise_sm i a b hφc; have hgs_sm := sm_coord hg_sm i b a hφc
    have hf_int : Integrable (fun ω ↦ φ (stepNoise P t ω i a b)) P.μ :=
      integrable_of_stronglyMeasurable_bounded hf_sm ⟨max Cn 0, fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_coord_le_norm _ _ _ _ hφ).trans ((hCn ω).trans (le_max_left _ _))⟩
    have hmul_int : Integrable (fun ω ↦ φ (stepNoise P t ω i a b) * φ (g ω i b a)) P.μ :=
      integrable_of_stronglyMeasurable_bounded (hf_sm.mul (hgs_sm.mono (P.ℱ.le t)))
        ⟨max Cn 0 * max Cg 0, fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((abs_coord_le_norm _ _ _ _ hφ).trans ((hCn ω).trans (le_max_left _ _)))
            ((abs_coord_le_norm _ _ _ _ hφ).trans ((hCg ω).trans (le_max_left _ _)))
            (abs_nonneg _) (le_max_right _ _)⟩
    refine ⟨hmul_int, ?_⟩
    filter_upwards [condExp_mul_of_stronglyMeasurable_right hgs_sm hmul_int hf_int,
      condExp_coord_stepNoise_ae_eq_zero P t i a b φ hφ] with ω h1 h2
    change P.μ[(fun ω ↦ φ (stepNoise P t ω i a b)) * (fun ω ↦ φ (g ω i b a)) | P.ℱ t] ω = 0
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, zero_mul]
  have hre := fun i a b ↦ hterm i a b reLm Complex.abs_re_le_norm Complex.continuous_re
  have him := fun i a b ↦ hterm i a b imLm Complex.abs_im_le_norm Complex.continuous_im
  dsimp only [reLm, imLm, LinearMap.coe_mk, AddHom.coe_mk] at hre him
  let fTerm (i : ι) (a b : d i) (ω : Ω) : ℝ :=
    (stepNoise P t ω i a b).re * (g ω i b a).re - (stepNoise P t ω i a b).im * (g ω i b a).im
  have hdiff (i : ι) (a b : d i) :
      Integrable (fTerm i a b) P.μ ∧ P.μ[fTerm i a b | P.ℱ t] =ᵐ[P.μ] 0 := by
    refine ⟨(hre i a b).1.sub (him i a b).1, ?_⟩
    filter_upwards [condExp_sub (m := P.ℱ t) (hre i a b).1 (him i a b).1,
      (hre i a b).2, (him i a b).2] with ω hs hr hi
    change P.μ[(fun ω ↦ (stepNoise P t ω i a b).re * (g ω i b a).re) -
      (fun ω ↦ (stepNoise P t ω i a b).im * (g ω i b a).im) | P.ℱ t] ω = 0
    rw [hs, Pi.sub_apply, hr, hi, Pi.zero_apply, sub_zero]
  rw [show (fun ω ↦ jointReTraceCLM (stepNoise P t ω) (g ω)) =
      fun ω ↦ ∑ i : ι, ∑ a : d i, ∑ b : d i, fTerm i a b ω by
    funext ω; rw [jointReTraceCLM_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [fTerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum,
        RCLike.re_to_complex, Complex.mul_re]]
  exact condExp_finsetSum_ae_eq_zero
    (fun i _ ↦ integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hdiff i a b).1)
    fun i _ ↦ condExp_finsetSum_ae_eq_zero
      (fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hdiff i a b).1)
      fun a _ ↦ condExp_finsetSum_ae_eq_zero (fun b _ ↦ (hdiff i a b).1) fun b _ ↦ (hdiff i a b).2

private lemma integral_norm_stepNoise_sq_le (P : OnePointProcess G Ω) (t : ℕ) {B : ℝ}
    (hB : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) :
    ∫ ω, ‖stepNoise P t ω‖ ^ 2 ∂P.μ ≤
      (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ) / (P.δ t) ^ 2 := by
  let _ := P.isProbabilityMeasure; let avg := fun ω ↦ pivotGrad G (P.δ t) (P.primalSeq ω t)
  obtain ⟨Cavg, _, hCavg⟩ := exists_pivotGrad_bound G
  have havg_sm : StronglyMeasurable[P.ℱ t] avg :=
    (continuous_pivotGrad G (P.δ t)).comp_stronglyMeasurable (P.primalSeq_stronglyMeasurable t)
  have havg_bdd : ∃ C, ∀ ω, ‖avg ω‖ ≤ C := ⟨Cavg, fun ω ↦
    hCavg _ (P.primalSeq_mem_jointSpectraplex ω t) (P.δ t) (P.δ_pos t).le (P.δ_le_safetyRadius t)⟩
  have hcross : ∫ ω, jointReTraceCLM (stepNoise P t ω) (avg ω) ∂P.μ = 0 := by
    rw [← integral_condExp (P.ℱ.le t),
      integral_congr_ae (condExp_jointReTraceCLM_stepNoise_ae_eq_zero P t havg_sm havg_bdd)]; simp
  have hself (A : JointMatrix d) (hA : ∀ i, (A i).IsHermitian) : jointReTraceCLM A A = ‖A‖ ^ 2 := by
    rw [jointReTraceCLM_apply, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (A i)
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hA i).eq] at h; exact h
  have hpt (ω : Ω) : ‖stepNoise P t ω‖ ^ 2 ≤
      (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ) / (P.δ t) ^ 2 -
        2 * jointReTraceCLM (stepNoise P t ω) (avg ω) := by
    have hcomm : jointReTraceCLM (avg ω) (stepNoise P t ω) =
        jointReTraceCLM (stepNoise P t ω) (avg ω) := by
      rw [jointReTraceCLM_apply, jointReTraceCLM_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.trace_mul_comm]
    have hsq : ‖P.est t ω‖ ^ 2 =
        ‖stepNoise P t ω‖ ^ 2 + 2 * jointReTraceCLM (stepNoise P t ω) (avg ω) + ‖avg ω‖ ^ 2 := by
      rw [← hself (P.est t ω) (P.est_isHermitian t ω),
        show P.est t ω = stepNoise P t ω + avg ω by simp [stepNoise, avg]]
      simp only [map_add, add_apply, hself (stepNoise P t ω) (stepNoise_isHermitian P t ω),
        hself (avg ω) (pivotGrad_isHermitian G (P.δ t) (P.primalSeq ω t)), hcomm]; ring
    have hest_le : ‖P.est t ω‖ ^ 2 ≤
        (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ) / (P.δ t) ^ 2 := by
      rw [OnePointProcess.est_def]
      simpa [mul_assoc, mul_comm, mul_left_comm] using norm_onePointEst_sq_le G
        (card_basisIndex_le_onePointMaxTangentDim d) (fun i ↦ hB i (P.outcome t ω)) (P.dirIdx t ω)
    linarith [sq_nonneg ‖avg ω‖]
  have hnoise_sm := (stepNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1))
  have hcr_int := integrable_jointReTraceCLM (μ := P.μ) hnoise_sm (havg_sm.mono (P.ℱ.le t))
    (stepNoise_bounded P t) havg_bdd
  calc _ ≤ ∫ ω, ((onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ) / (P.δ t) ^ 2 -
          2 * jointReTraceCLM (stepNoise P t ω) (avg ω)) ∂P.μ :=
        integral_mono (integrable_norm_sq_of_sm_bdd hnoise_sm (stepNoise_bounded P t))
          ((integrable_const _).sub (hcr_int.const_mul 2)) hpt
    _ = _ := by
        rw [integral_sub (integrable_const _) (hcr_int.const_mul 2), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul, hcross, mul_zero, sub_zero]

private lemma integral_sq_le_of_stepNoise_bound (P : OnePointProcess G Ω) (t : ℕ) {B c : ℝ}
    (hB : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) {f : Ω → ℝ} (hf_int : Integrable (fun ω ↦ (f ω) ^ 2) P.μ)
    (hpt : ∀ ω, (f ω) ^ 2 ≤ (P.γ t ^ 2 * c) * ‖stepNoise P t ω‖ ^ 2) (hc : 0 ≤ c) :
    ∫ ω, (f ω) ^ 2 ∂P.μ ≤
      (c * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)) *
        ((P.γ t) ^ 2 / (P.δ t) ^ 2) := by
  let _ := P.isProbabilityMeasure
  have hsq_int := integrable_norm_sq_of_sm_bdd (μ := P.μ)
    ((stepNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1))) (stepNoise_bounded P t)
  calc _ ≤ ∫ ω, (P.γ t ^ 2 * c) * ‖stepNoise P t ω‖ ^ 2 ∂P.μ :=
        integral_mono hf_int (hsq_int.const_mul _) hpt
    _ = (P.γ t ^ 2 * c) * ∫ ω, ‖stepNoise P t ω‖ ^ 2 ∂P.μ := integral_const_mul _ _
    _ ≤ (P.γ t ^ 2 * c) * ((onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 *
          (Fintype.card ι : ℝ) / (P.δ t) ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_norm_stepNoise_sq_le P t hB) (by positivity)
    _ = _ := by ring

private lemma coord_stepNoise_props (P : OnePointProcess G Ω) (T₀ : ℕ)
    {B : ℝ} (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) (i : ι) (a b : d i)
    (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖) (hφc : Continuous φ) :
    let dc : ℕ → Ω → ℝ := fun k ω ↦ P.γ (k + T₀) * φ (stepNoise P (k + T₀) ω i a b)
    (∀ k, StronglyMeasurable[shiftFilt P T₀ (k + 1)] (dc k)) ∧ (∀ k, ∃ C : ℝ, ∀ ω, |dc k ω| ≤ C) ∧
    (∀ k, P.μ[dc k | shiftFilt P T₀ k] =ᵐ[P.μ] 0) ∧
    (∀ k, ∫ ω, (dc k ω) ^ 2 ∂P.μ ≤
      ((onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)) *
        ((P.γ (k + T₀)) ^ 2 / (P.δ (k + T₀)) ^ 2)) := by
  let _ := P.isProbabilityMeasure; intro dc
  have hdc_sm (k : ℕ) : StronglyMeasurable[shiftFilt P T₀ (k + 1)] (dc k) :=
    stronglyMeasurable_const.mul <| (show P.ℱ (k + T₀ + 1) = shiftFilt P T₀ (k + 1) by
      dsimp only [shiftFilt]; congr 1; omega) ▸ sm_coord (stepNoise_stronglyMeasurable_succ P _)
      i a b hφc
  have hdc_bdd (k : ℕ) : ∃ C : ℝ, ∀ ω, |dc k ω| ≤ C := by
    obtain ⟨Cn, hCn⟩ := stepNoise_bounded P (k + T₀)
    exact ⟨|P.γ (k + T₀)| * max Cn 0, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((abs_coord_le_norm _ _ _ _ hφ).trans ((hCn ω).trans (le_max_left _ _))) (abs_nonneg _)⟩
  have hdc_ce (k : ℕ) : P.μ[dc k | shiftFilt P T₀ k] =ᵐ[P.μ] 0 := by
    filter_upwards [condExp_smul (m := P.ℱ (k + T₀)) (P.γ (k + T₀))
      (fun ω ↦ φ (stepNoise P (k + T₀) ω i a b)),
      condExp_coord_stepNoise_ae_eq_zero P (k + T₀) i a b φ hφ] with ω h1 h2
    change P.μ[P.γ (k + T₀) • fun ω ↦ φ (stepNoise P (k + T₀) ω i a b) | P.ℱ (k + T₀)] ω = 0
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  refine ⟨hdc_sm, hdc_bdd, hdc_ce, fun k ↦ ?_⟩
  simpa only [one_mul] using integral_sq_le_of_stepNoise_bound P (k + T₀) (c := 1) hB_obs
    (integrable_sq_real_of_sm_bdd ((hdc_sm k).mono ((shiftFilt P T₀).le (k + 1))) (hdc_bdd k))
    (fun ω ↦ by
      dsimp only [dc]; rw [mul_one, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm _ _ _ _ hφ) 2)
    zero_le_one

/-- Almost-sure convergence of the shifted weighted vector noise sum `vecNoiseSum`. -/
lemma ae_tendsto_weighted_stepNoise (P : OnePointProcess G Ω) (T₀ : ℕ)
    (hγδ2_sum : Summable (fun t ↦ (P.γ t) ^ 2 / (P.δ t) ^ 2)) :
    ∀ᵐ ω ∂P.μ, ∃ S_lim : JointMatrix d,
      Tendsto (fun n ↦ vecNoiseSum P T₀ n ω) atTop (𝓝 S_lim) := by
  let _ := P.isProbabilityMeasure
  obtain ⟨B, _, _, _, _, _, hB_obs, _, _, _⟩ := G.exists_payoff_bounds
  have hcoord (i : ι) (a b : d i) (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖)
      (hφc : Continuous φ) : ∀ᵐ ω ∂P.μ, ∃ r : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        P.γ (k + T₀) * φ (stepNoise P (k + T₀) ω i a b)) atTop (𝓝 r) := by
    obtain ⟨hsm, hbdd, hce, hvar⟩ := coord_stepNoise_props P T₀ hB_obs i a b φ hφ hφc
    exact ae_exists_tendsto_partialSum_of_summable_sq hsm hbdd hce <|
      Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hvar
        (((summable_nat_add_iff T₀).mpr hγδ2_sum).mul_left _)
  have hre := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
    hcoord i a b reLm Complex.abs_re_le_norm Complex.continuous_re
  have him := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
    hcoord i a b imLm Complex.abs_im_le_norm Complex.continuous_im
  filter_upwards [hre, him] with ω hω_re hω_im
  choose rRe hrRe using hω_re; choose rIm hrIm using hω_im
  let S_lim : JointMatrix d := WithLp.toLp 2 fun i ↦ Matrix.of fun a b ↦ ⟨rRe i a b, rIm i a b⟩
  refine ⟨S_lim, ?_⟩
  have hpi : Tendsto (fun n ↦ fun i a b ↦ vecNoiseSum P T₀ n ω i a b) atTop
      (𝓝 (fun i a b ↦ (⟨rRe i a b, rIm i a b⟩ : ℂ))) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
      have h1 := ((Complex.continuous_ofReal.tendsto _).comp (hrRe i a b)).add
        (((Complex.continuous_ofReal.tendsto _).comp (hrIm i a b)).mul tendsto_const_nhds
          (b := Complex.I))
      refine (h1.congr' (Filter.Eventually.of_forall fun n ↦ ?_)).trans
        (le_of_eq <| congrArg 𝓝 (Complex.re_add_im ⟨rRe i a b, rIm i a b⟩))
      have hr := coord_sum_smul (fun k ↦ stepNoise P (k + T₀) ω) (fun k ↦ P.γ (k + T₀)) n i a b reLm
      have hi := coord_sum_smul (fun k ↦ stepNoise P (k + T₀) ω) (fun k ↦ P.γ (k + T₀)) n i a b imLm
      dsimp only [Function.comp_apply, reLm, imLm, LinearMap.coe_mk, AddHom.coe_mk] at hr hi ⊢
      rw [← hr, ← hi]
      exact Complex.re_add_im (vecNoiseSum P T₀ n ω i a b)
  exact ((PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).tendsto _).comp hpi

/-- Maximal `L²` probability bound for the vector-valued one-point noise sum. -/
lemma vector_noise_bad_prob_le [Nonempty ι] (P : OnePointProcess G Ω) (T₀ : ℕ) {B η : ℝ}
    (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B)
    (hγδ2_sum : Summable (fun t ↦ (P.γ t) ^ 2 / (P.δ t) ^ 2))
    (hT₀_vec : (4 * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)) *
      (∑' k, (P.γ (k + T₀)) ^ 2 / (P.δ (k + T₀)) ^ 2) <
        (1 / (coordDim d : ℝ)) * (η / (2 * (coordDim d : ℝ)))) :
    MeasurableSet (⋃ k : ℕ, {ω | 1 ≤ ‖vecNoiseSum P T₀ k ω‖}) ∧
      P.μ (⋃ k : ℕ, {ω | 1 ≤ ‖vecNoiseSum P T₀ k ω‖}) ≤ ENNReal.ofReal (η / 2) := by
  let _ := P.isProbabilityMeasure
  have : IsTopologicalAddGroup (JointMatrix d) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  have hsmul (r : ℝ) : Continuous (fun x : JointMatrix d ↦ r • x) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).const_smul r)
  refine ⟨MeasurableSet.iUnion fun k ↦ measurableSet_le measurable_const
    ((Finset.stronglyMeasurable_fun_sum (Finset.range k) fun j _ ↦
      (hsmul (P.γ (j + T₀))).comp_stronglyMeasurable
        ((stepNoise_stronglyMeasurable_succ P (j + T₀)).mono
          (P.ℱ.le (j + T₀ + 1)))).norm.measurable), ?_⟩
  set K_dim : ℕ := coordDim d
  have hKr_pos : (0 : ℝ) < (K_dim : ℝ) := Nat.cast_pos.mpr <| Nat.mul_pos (by norm_num) <|
    Finset.sum_pos (fun i _ ↦ Nat.mul_pos Fintype.card_pos Fintype.card_pos) Finset.univ_nonempty
  set c : ℝ := 1 / Real.sqrt (K_dim : ℝ)
  have hc_sq : c ^ 2 = 1 / (K_dim : ℝ) := by
    dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt hKr_pos.le]
  let E_side (φ : ℂ →ₗ[ℝ] ℝ) : Set Ω := ⋃ i : ι, ⋃ a : d i, ⋃ b : d i, ⋃ k : ℕ,
    {ω | c ≤ |partialSum (fun j ω ↦ P.γ (j + T₀) * φ (stepNoise P (j + T₀) ω i a b)) k ω|}
  have hbound_side (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖) (hφc : Continuous φ) :
      P.μ (E_side φ) ≤ ((∑ i : ι, Fintype.card (d i) * Fintype.card (d i) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (η / (2 * (K_dim : ℝ))) := by
    have h1 (i : ι) (a b : d i) :
        P.μ (⋃ k : ℕ, {ω | c ≤ |partialSum (fun j ω ↦
            P.γ (j + T₀) * φ (stepNoise P (j + T₀) ω i a b)) k ω|}) ≤
          ENNReal.ofReal (η / (2 * (K_dim : ℝ))) := by
      obtain ⟨hsm, hbdd, hce, hvar⟩ := coord_stepNoise_props P T₀ hB_obs i a b φ hφ hφc
      exact doob_bad_prob_le_of_tsum hsm hbdd hce (by positivity) (fun _ ↦ by positivity)
        hγδ2_sum (by positivity) hvar (by simpa [hc_sq, mul_assoc] using hT₀_vec)
    exact ((measure_iUnion_fintype_le P.μ _).trans <| Finset.sum_le_sum fun i _ ↦
      (measure_iUnion_fintype_le P.μ _).trans <| Finset.sum_le_sum fun a _ ↦
        (measure_iUnion_fintype_le P.μ _).trans <| Finset.sum_le_sum fun b _ ↦ h1 i a b).trans_eq <|
      by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.sum_mul, mul_assoc]
  have hsub : (⋃ k : ℕ, {ω | 1 ≤ ‖vecNoiseSum P T₀ k ω‖}) ⊆ E_side reLm ∪ E_side imLm := by
    intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω; obtain ⟨k, hk⟩ := hω
    by_contra hnot; rw [Set.mem_union, not_or] at hnot
    simp only [E_side, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hnorm_sq : ‖vecNoiseSum P T₀ k ω‖ ^ 2 < 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum_lt : ∑ i : ι, ‖vecNoiseSum P T₀ k ω i‖ ^ 2 <
          ∑ i : ι, ∑ _a : d i, ∑ _b : d i, (2 / (K_dim : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ ?_
        have hre_e := coord_sum_smul (fun j ↦ stepNoise P (j + T₀) ω) (fun j ↦ P.γ (j + T₀)) k
          i a b reLm
        have him_e := coord_sum_smul (fun j ↦ stepNoise P (j + T₀) ω) (fun j ↦ P.γ (j + T₀)) k
          i a b imLm
        have h1 : (partialSum (fun j ω ↦ P.γ (j + T₀) * reLm (stepNoise P (j + T₀) ω i a b))
            k ω) ^ 2 < 1 / (K_dim : ℝ) := by
          rw [← sq_abs, ← hc_sq]; exact pow_lt_pow_left₀ (hnot.1 i a b k) (abs_nonneg _) two_ne_zero
        have h2 : (partialSum (fun j ω ↦ P.γ (j + T₀) * imLm (stepNoise P (j + T₀) ω i a b))
            k ω) ^ 2 < 1 / (K_dim : ℝ) := by
          rw [← sq_abs, ← hc_sq]; exact pow_lt_pow_left₀ (hnot.2 i a b k) (abs_nonneg _) two_ne_zero
        dsimp only [partialSum, reLm, imLm, LinearMap.coe_mk, AddHom.coe_mk] at hre_e him_e h1 h2
        rw [Complex.normSq_apply, ← sq, ← sq, hre_e, him_e]
        linarith [show (1 / (K_dim : ℝ)) + (1 / (K_dim : ℝ)) = 2 / (K_dim : ℝ) by ring]
      have hsum_eq : ∑ i : ι, ∑ _a : d i, ∑ _b : d i, (2 / (K_dim : ℝ)) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show (∑ i : ι, (Fintype.card (d i) : ℝ) *
            ((Fintype.card (d i) : ℝ) * (2 / (K_dim : ℝ)))) = (K_dim : ℝ) * (1 / (K_dim : ℝ)) by
          simp only [K_dim, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Finset.sum_mul,
            Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          mul_one_div_cancel hKr_pos.ne']
      linarith
    nlinarith
  calc _ ≤ P.μ (E_side reLm ∪ E_side imLm) := measure_mono hsub
    _ ≤ P.μ (E_side reLm) + P.μ (E_side imLm) := measure_union_le _ _
    _ ≤ _ := add_le_add (hbound_side reLm Complex.abs_re_le_norm Complex.continuous_re)
        (hbound_side imLm Complex.abs_im_le_norm Complex.continuous_im)
    _ = (K_dim : ℝ≥0∞) * ENNReal.ofReal (η / (2 * (K_dim : ℝ))) := by
        rw [← add_mul]; congr 1; simp only [K_dim, two_mul, Nat.cast_add]
    _ = ENNReal.ofReal ((K_dim : ℝ) * (η / (2 * (K_dim : ℝ)))) := by
        rw [← ENNReal.ofReal_natCast K_dim, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (η / 2) := by congr 1; field_simp [hKr_pos.ne']

/-- Maximal `L²` probability bound for the scalar one-point noise martingale. -/
lemma scalar_martingale_bad_prob_le [Nonempty ι] (P : OnePointProcess G Ω)
    {Xstar : JointMatrix d} (hXstar_mem : Xstar ∈ jointSpectraplex d)
    (T₀ : ℕ) {B η : ℝ} (hB_obs : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) (hγ_nn : ∀ t, 0 ≤ P.γ t)
    (hγδ2_sum : Summable (fun t ↦ (P.γ t) ^ 2 / (P.δ t) ^ 2))
    (hT₀_mart : (4 * (Real.sqrt (2 * (Fintype.card ι : ℝ))) ^ 2 *
      (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)) *
      (∑' k, (P.γ (k + T₀)) ^ 2 / (P.δ (k + T₀)) ^ 2) < 1 ^ 2 * (η / 2)) :
    MeasurableSet (⋃ k : ℕ, {ω | 1 ≤ |partialSum (scalarNoiseStep P Xstar T₀) k ω|}) ∧
      P.μ (⋃ k : ℕ, {ω | 1 ≤ |partialSum (scalarNoiseStep P Xstar T₀) k ω|}) ≤
        ENNReal.ofReal (η / 2) := by
  let _ := P.isProbabilityMeasure; set diam : ℝ := Real.sqrt (2 * (Fintype.card ι : ℝ))
  have hξ_sm (k : ℕ) :
      StronglyMeasurable[shiftFilt P T₀ (k + 1)] (scalarNoiseStep P Xstar T₀ k) := by
    have : IsTopologicalAddGroup (JointMatrix d) := SeminormedAddCommGroup.toIsTopologicalAddGroup
    have hX_sm : StronglyMeasurable[shiftFilt P T₀ (k + 1)]
        (fun ω ↦ P.primalSeq ω (k + T₀) - Xstar) := ((P.primalSeq_stronglyMeasurable (k + T₀)).mono
      (P.ℱ.mono (by omega : k + T₀ ≤ k + 1 + T₀))).sub stronglyMeasurable_const
    have hN_sm : StronglyMeasurable[shiftFilt P T₀ (k + 1)] (stepNoise P (k + T₀)) :=
      (show P.ℱ (k + T₀ + 1) = shiftFilt P T₀ (k + 1) by dsimp only [shiftFilt]; congr 1; omega) ▸
        stepNoise_stronglyMeasurable_succ P (k + T₀)
    refine stronglyMeasurable_const.mul ?_
    simp only [jointReTraceCLM_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Complex.continuous_re.comp_stronglyMeasurable <| Finset.stronglyMeasurable_fun_sum
        Finset.univ fun a _ ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦
          (((continuous_apply_apply a b).comp (PiLp.continuous_apply 2 _ i)).comp_stronglyMeasurable
            hN_sm).mul (((continuous_apply_apply b a).comp
            (PiLp.continuous_apply 2 _ i)).comp_stronglyMeasurable hX_sm)
  have hξ_bdd (k : ℕ) : ∃ C : ℝ, ∀ ω, |scalarNoiseStep P Xstar T₀ k ω| ≤ C := by
    obtain ⟨Cn, hCn⟩ := stepNoise_bounded P (k + T₀)
    exact ⟨P.γ (k + T₀) * (max Cn 0 * diam), fun ω ↦ by
      rw [abs_mul, abs_of_nonneg (hγ_nn _)]
      exact mul_le_mul_of_nonneg_left ((abs_jointReTrace_le _ _).trans <|
        mul_le_mul ((hCn ω).trans (le_max_left _ _))
          (norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex
            (P.primalSeq_mem_jointSpectraplex ω (k + T₀)) hXstar_mem)
          (norm_nonneg _) (le_max_right _ _)) (hγ_nn _)⟩
  have hξ_ce (k : ℕ) : P.μ[scalarNoiseStep P Xstar T₀ k | shiftFilt P T₀ k] =ᵐ[P.μ] 0 := by
    have : IsTopologicalAddGroup (JointMatrix d) := SeminormedAddCommGroup.toIsTopologicalAddGroup
    have hX_sm : StronglyMeasurable[P.ℱ (k + T₀)] (fun ω ↦ P.primalSeq ω (k + T₀) - Xstar) :=
      (P.primalSeq_stronglyMeasurable (k + T₀)).sub stronglyMeasurable_const
    have hce0 := condExp_jointReTraceCLM_stepNoise_ae_eq_zero P (k + T₀) hX_sm
      ⟨diam, fun ω ↦ norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex
        (P.primalSeq_mem_jointSpectraplex ω (k + T₀)) hXstar_mem⟩
    filter_upwards [condExp_smul (m := P.ℱ (k + T₀)) (P.γ (k + T₀))
      (fun ω ↦ jointReTraceCLM (stepNoise P (k + T₀) ω) (P.primalSeq ω (k + T₀) - Xstar)),
      hce0] with ω h1 h2
    change P.μ[P.γ (k + T₀) • fun ω ↦ jointReTraceCLM (stepNoise P (k + T₀) ω)
      (P.primalSeq ω (k + T₀) - Xstar) | P.ℱ (k + T₀)] ω = 0
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hξ_var (k : ℕ) := integral_sq_le_of_stepNoise_bound P (k + T₀) (c := diam ^ 2) hB_obs
    (integrable_sq_real_of_sm_bdd ((hξ_sm k).mono ((shiftFilt P T₀).le (k + 1))) (hξ_bdd k))
    (fun ω ↦ by
      have h1 : |scalarNoiseStep P Xstar T₀ k ω| ≤
          P.γ (k + T₀) * diam * ‖stepNoise P (k + T₀) ω‖ := by
        rw [abs_mul, abs_of_nonneg (hγ_nn _)]
        exact (mul_le_mul_of_nonneg_left ((abs_jointReTrace_le _ _).trans <|
          mul_le_mul_of_nonneg_left (norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex
            (P.primalSeq_mem_jointSpectraplex ω (k + T₀)) hXstar_mem) (norm_nonneg _))
            (hγ_nn _)).trans_eq (by ring)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2; exact h2.trans_eq (by ring)) (sq_nonneg _)
  exact ⟨MeasurableSet.iUnion fun k ↦ measurableSet_le measurable_const
    ((partialSum_stronglyAdapted hξ_sm k).mono ((shiftFilt P T₀).le k)).norm.measurable,
    doob_bad_prob_le_of_tsum hξ_sm hξ_bdd hξ_ce (by positivity) (fun _ ↦ by positivity)
      hγδ2_sum one_pos hξ_var (by simpa [mul_assoc] using hT₀_mart)⟩

end ProcessNoise

end GeneralNoiseMartingale


end Papers.arxiv_2311_02423
