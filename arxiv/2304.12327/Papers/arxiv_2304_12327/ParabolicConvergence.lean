module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12327.GalerkinConvergence
public import Papers.arxiv_2304_12327.MixedEffectsModel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Galerkin Convergence and Verification of Assumptions A1–A3

Establishes uniform-in-parameter convergence of the finite-dimensional Galerkin state and output
trajectories $x_k^N(\mathbf{q}) \to x_k(\mathbf{q})$ in $V$ and
$y_k^N(\mathbf{q}) \to y_k(\mathbf{q})$ in $\mathbb{R}$ over compact parameter spaces $Q$ and
finite time horizons $k \in \{1, \dots, K\}$ under **B1–B3** and **C1**, verifies the Section 5
likelihood continuity, convergence, and boundedness conditions **A1–A3**, and instantiates
Theorems 1 and 3 for abstract parabolic systems.

## Main declarations

* `Papers.arxiv_2304_12327.ParabolicFormFamily.tendsto_galerkinSemigroupVOp_of_tendsto_embed`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.tendsto_galerkinDiscreteB_apply`: pointwise
  convergence of the Galerkin semigroup and sampled-time input operator under **C1**.
* `Papers.arxiv_2304_12327.ParabolicFormFamily.continuous_galerkinDiscreteA_apply`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.continuous_galerkinDiscreteB_apply`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.continuous_galerkinState`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.continuous_galerkinOutput`: parameter continuity
  of the fixed-$N$ Galerkin operators and discrete trajectories.
* `Papers.arxiv_2304_12327.ParabolicFormFamily.tendstoUniformly_galerkinState`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.tendstoUniformly_galerkinOutput`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.tendstoUniformly_galerkinState_and_output_finset`:
  uniform convergence $x_k^N(\mathbf{q}) \to x_k(\mathbf{q})$ in $V$ and
  $y_k^N(\mathbf{q}) \to y_k(\mathbf{q})$ in $\mathbb{R}$ across compact $Q$ and
  $k \in \{1, \dots, K\}$.
* `Papers.arxiv_2304_12327.parabolicObsDensity`,
  `Papers.arxiv_2304_12327.galerkinObsDensity`,
  `Papers.arxiv_2304_12327.parabolic_approxLikelihoodAssumptions`,
  `Papers.arxiv_2304_12327.parabolic_exists_measurable_mle`,
  `Papers.arxiv_2304_12327.parabolic_exists_approx_mle_and_convergence`: verification of **A1–A3**
  and instantiation of Theorems 1 and 3 for abstract parabolic systems.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 6 (lines 513–537): uniform
  Galerkin trajectory convergence (Eqs. (19)–(20)) and verification of **A1–A3**.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Interval NNReal Real

namespace Papers.arxiv_2304_12327

/-! ### Private Arzelà–Ascoli and equicontinuity helpers -/

section Helpers

private lemma tendstoUniformly_of_pointwise_of_equicontinuous {Q E : Type*}
    [MetricSpace Q] [CompactSpace Q] [MetricSpace E]
    {F : ℕ → Q → E} {F_lim : Q → E}
    (hpoint : ∀ q : Q, Tendsto (fun N ↦ F N q) atTop (nhds (F_lim q)))
    (hequi : ∀ q₀ : Q, ∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (q : Q),
      dist q q₀ < δ → dist (F N q) (F N q₀) < ε)
    (hcont : Continuous F_lim) : TendstoUniformly F F_lim atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  choose δ hδ_pos hδ_equi using fun q₀ : Q ↦ hequi q₀ (ε / 3) hε3
  choose δ' hδ'_pos hδ'_cont using fun q₀ : Q ↦
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := q₀)) (ε / 3) hε3
  let r (q₀ : Q) : ℝ := min (δ q₀) (δ' q₀)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun q₀ : Q ↦ Metric.ball q₀ (r q₀)) (fun _ ↦ Metric.isOpen_ball)
    (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (lt_min (hδ_pos q) (hδ'_pos q))⟩)
  have hev : ∀ᶠ N in atTop, ∀ q₀ ∈ s, dist (F_lim q₀) (F N q₀) < ε / 3 := by
    rw [Filter.eventually_all_finset s]; intro q₀ _
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hpoint q₀) (ε / 3) hε3
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ (dist_comm _ _).trans_lt (hN₀ N hN)⟩
  filter_upwards [hev] with N hN q
  obtain ⟨q₀, hq₀s, hq_ball⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q))
  have hdist : dist q q₀ < r q₀ := Metric.mem_ball.mp hq_ball
  have h1 : dist (F_lim q) (F_lim q₀) < ε / 3 := hδ'_cont q₀ (hdist.trans_le (min_le_right _ _))
  have h2 : dist (F_lim q₀) (F N q₀) < ε / 3 := hN q₀ hq₀s
  have h3 : dist (F N q₀) (F N q) < ε / 3 := by
    rw [dist_comm]; exact hδ_equi q₀ N q (hdist.trans_le (min_le_left _ _))
  exact (dist_triangle _ (F_lim q₀) _).trans_lt ((add_lt_add h1
    ((dist_triangle _ (F N q₀) _).trans_lt (add_lt_add h2 h3))).trans_eq (by ring))

private lemma abs_prod_sub_prod_le_of_bound {ι : Type*} (s : Finset ι)
    {a b : ι → ℝ} {M δ : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, |a i| ≤ M) (hb : ∀ i ∈ s, |b i| ≤ M)
    (hdiff : ∀ i ∈ s, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * M ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have ha_k := ha k (Finset.mem_insert_self k t)
    have hd_k := hdiff k (Finset.mem_insert_self k t)
    have ih' := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
    have hprod_b : |∏ i ∈ t, b i| ≤ M ^ t.card := by
      calc |∏ i ∈ t, b i| = ∏ i ∈ t, |b i| := Finset.abs_prod t b
        _ ≤ ∏ _i ∈ t, M := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
        _ = M ^ t.card := by simp
    rw [Finset.card_insert_of_notMem hk, Nat.add_sub_cancel,
      show (∏ i ∈ insert k t, a i) - (∏ i ∈ insert k t, b i) =
        (a k - b k) * (∏ i ∈ t, b i) + a k * ((∏ i ∈ t, a i) - (∏ i ∈ t, b i)) from by
        rw [Finset.prod_insert hk, Finset.prod_insert hk]; ring]
    have h1 : |(a k - b k) * ∏ i ∈ t, b i| ≤ M ^ t.card * δ := by
      rw [abs_mul]
      exact (mul_le_mul hd_k hprod_b (abs_nonneg _)
        ((abs_nonneg (a k - b k)).trans hd_k)).trans_eq (mul_comm _ _)
    have h2 : |a k * ((∏ i ∈ t, a i) - (∏ i ∈ t, b i))| ≤ (t.card : ℝ) * M ^ t.card * δ := by
      rw [abs_mul]
      rcases eq_or_ne t.card 0 with ht0 | ht_ne
      · simp [Finset.card_eq_zero.mp ht0]
      · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero ht_ne
        have hpow : M * M ^ (t.card - 1) = M ^ t.card := by rw [hc, Nat.succ_sub_one, pow_succ']
        calc _ ≤ M * ((t.card : ℝ) * M ^ (t.card - 1) * δ) :=
              mul_le_mul ha_k ih' (abs_nonneg _) hM
          _ = (t.card : ℝ) * (M * M ^ (t.card - 1)) * δ := by ring
          _ = (t.card : ℝ) * M ^ t.card * δ := by rw [hpow]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

private lemma forall_finset_Icc_of_tendstoUniformly {Q E : Type*} [MetricSpace E]
    {F : ℕ → ℕ → Q → E} {F_lim : ℕ → Q → E}
    (hunif : ∀ k : ℕ, 1 ≤ k → TendstoUniformly (fun N q ↦ F N k q) (F_lim k) atTop) (K : ℕ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : Q, ∀ k ∈ Finset.Icc 1 K,
      dist (F N k q) (F_lim k q) < ε := by
  intro ε hε
  have hev : ∀ᶠ N in atTop, ∀ k ∈ Finset.Icc 1 K, ∀ q : Q, dist (F_lim k q) (F N k q) < ε := by
    rw [Filter.eventually_all_finset (Finset.Icc 1 K)]
    exact fun k hk ↦ Metric.tendstoUniformly_iff.mp (hunif k (Finset.mem_Icc.mp hk).1) ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨N₀, fun N hN q k hk ↦ (dist_comm _ _).trans_lt (hN₀ N hN k hk q)⟩

private lemma secondCountable_of_compact_metric_parabolic {Q : Type*} [MetricSpace Q]
    [CompactSpace Q] : SecondCountableTopology Q := by
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ : IsCompact (Set.univ : Set Q)).totallyBounded ε hε
  exact ⟨t, ht_fin.countable, fun x ↦
    let ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    ⟨y, hyt, (Metric.mem_ball.mp hxy).le⟩⟩

private lemma abs_integral_le_compact {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (P : ProbabilityMeasure Q)
    {g : Q → ℝ} (hg : Continuous g) {C : ℝ} (hle : ∀ q, |g q| ≤ C) :
    |∫ q, g q ∂(P : Measure Q)| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [integral_const, probReal_univ] using integral_mono
    (hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (μ := (P : Measure Q)) C)
    (fun q ↦ by simpa [Real.norm_eq_abs] using hle q)

private lemma abs_integral_sub_le_compact {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (P : ProbabilityMeasure Q)
    {g₁ g₂ : Q → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {C : ℝ}
    (hdiff : ∀ q, |g₁ q - g₂ q| ≤ C) :
    |∫ q, g₁ q ∂(P : Measure Q) - ∫ q, g₂ q ∂(P : Measure Q)| ≤ C := by
  rw [← integral_sub (hg₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact abs_integral_le_compact P (hg₁.sub hg₂) hdiff

private lemma continuous_integral_compact {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {g : Q → ℝ} (hg : Continuous g) :
    Continuous fun μ : ProbabilityMeasure Q ↦ ∫ q, g q ∂(μ : Measure Q) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)

end Helpers

/-! ### Uniform-in-Parameter Galerkin Convergence for Abstract Parabolic Systems -/

namespace ParabolicFormFamily

variable {Q : Type*} [MetricSpace Q]
  {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : GelfandTriple V H} {ν : ℕ}

private lemma norm_galerkinSemigroupVOp_coe_le (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_HV > 0, ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {s : ℝ}, 0 < s →
      ∀ v : U, ‖(P.galerkinSemigroupVOp q U s v : V)‖ ≤
        C_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) * ‖G.embed (v : V)‖ := by
  obtain ⟨_, _, C_HV, _, _, hCHV, hbounds⟩ := P.exists_uniform_subspaceSemigroup_bounds
  refine ⟨C_HV, hCHV, fun q U _ s hs v ↦ ?_⟩
  rw [P.galerkinSemigroupVOp_of_pos q U hs, Submodule.coe_smul_of_tower, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((hbounds q U hs).2.2 _) (Real.exp_nonneg _)).trans_eq
    (by ring)

private lemma norm_galerkinSemigroupVOp_sub_param_coe_le
    (P : ParabolicFormFamily Q V H G ν) :
    ∃ L_HV > 0, ∀ (q₁ q₂ : Q) (U : Submodule ℂ V) [CompleteSpace U] {s : ℝ}, 0 < s →
      ∀ v : U,
        ‖(P.galerkinSemigroupVOp q₁ U s v : V) - (P.galerkinSemigroupVOp q₂ U s v : V)‖ ≤
          L_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) * dist q₁ q₂ *
            ‖G.embed (v : V)‖ := by
  obtain ⟨_, L_HV, _, hLHV, hlip⟩ := P.exists_uniform_subspaceSemigroup_param_lip
  refine ⟨L_HV, hLHV, fun q₁ q₂ U _ s hs v ↦ ?_⟩
  rw [P.galerkinSemigroupVOp_of_pos q₁ U hs, P.galerkinSemigroupVOp_of_pos q₂ U hs,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((hlip q₁ q₂ U hs).2 _) (Real.exp_nonneg _)).trans_eq
    (by ring)

private lemma intervalIntegrable_galerkinSemigroupVOp_coe
    (P : ParabolicFormFamily Q V H G ν) (q : Q) (U : Submodule ℂ V) [CompleteSpace U]
    {τ : ℝ} (hτ : 0 < τ) (v : U) :
    IntervalIntegrable (fun s : ℝ ↦ (P.galerkinSemigroupVOp q U s v : V)) volume 0 τ := by
  have hint := P.intervalIntegrable_exp_smul_subspaceSemigroup_pivot q U hτ (G.embed (v : V))
  refine IntervalIntegrable.congr_ae
    ⟨(U.subtypeL.restrictScalars ℝ).integrable_comp hint.1,
     (U.subtypeL.restrictScalars ℝ).integrable_comp hint.2⟩ ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.uIoc_of_le hτ.le] at hs; rw [P.galerkinSemigroupVOp_of_pos q U hs.1]; rfl

private lemma coe_intervalIntegral_galerkinSemigroupVOp
    (P : ParabolicFormFamily Q V H G ν) (q : Q) (U : Submodule ℂ V) [CompleteSpace U]
    (τ : ℝ) (v : U) :
    ((∫ s in (0 : ℝ)..τ, P.galerkinSemigroupVOp q U s v : U) : V) =
      ∫ s in (0 : ℝ)..τ, (P.galerkinSemigroupVOp q U s v : V) :=
  (U.subtypeₗᵢ.intervalIntegral_comp_comm (fun s : ℝ ↦ P.galerkinSemigroupVOp q U s v)).symm

/-- Pointwise convergence of the Galerkin semigroup
$e^{s\mathbf{A}^N(\mathbf{q})} v_N \to e^{s\mathbf{A}(\mathbf{q})} v$ in $V$ for $s > 0$
whenever $v_N \in V^N$ converges to $v$ in the $H$-norm $\iota v_N \to \iota v$. -/
theorem tendsto_galerkinSemigroupVOp_of_tendsto_embed
    (P : ParabolicFormFamily Q V H G ν) (A : ApproxSubspaces V) (q : Q)
    {s : ℝ} (hs : 0 < s) {v_seq : ∀ N : ℕ, A.subspace N} {v : V}
    (hv : Tendsto (fun N : ℕ ↦ G.embed (v_seq N : V)) atTop (nhds (G.embed v))) :
    Tendsto (fun N : ℕ ↦ (P.galerkinSemigroupVOp q (A.subspace N) s (v_seq N) : V))
      atTop (nhds (P.dunfordSemigroupVOp q s v)) := by
  obtain ⟨C_HV, _, hbound⟩ := P.norm_galerkinSemigroupVOp_coe_le
  let M : ℝ := C_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ))
  have hdiff_embed : Tendsto (fun N : ℕ ↦
      ‖G.embed (v_seq N : V) - G.embed (projInitial G (A.subspace N) v : V)‖) atTop (nhds 0) := by
    have hsub := hv.sub (tendsto_embed_projInitial G A v)
    rw [sub_self, tendsto_iff_norm_sub_tendsto_zero] at hsub; simpa only [sub_zero] using hsub
  have hdiscA := P.tendsto_galerkinDiscreteA_projInitial_apply A q hs v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N ↦
      M * ‖G.embed (v_seq N : V) - G.embed (projInitial G (A.subspace N) v : V)‖ +
      ‖(P.galerkinDiscreteA q s (A.subspace N) (projInitial G (A.subspace N) v) : V) -
        P.discreteA q s v‖)
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := M)).mul hdiff_embed).add
          (tendsto_iff_norm_sub_tendsto_zero.mp hdiscA))
  have : FiniteDimensional ℂ (A.subspace N) := A.finiteDim N
  have : CompleteSpace (A.subspace N) := FiniteDimensional.completeSpace ℂ (A.subspace N)
  let diffN : A.subspace N := v_seq N - projInitial G (A.subspace N) v
  rw [show (P.galerkinSemigroupVOp q (A.subspace N) s (v_seq N) : V) - P.dunfordSemigroupVOp q s v =
      (P.galerkinSemigroupVOp q (A.subspace N) s diffN : V) +
      ((P.galerkinDiscreteA q s (A.subspace N) (projInitial G (A.subspace N) v) : V) -
        P.discreteA q s v) from by
    dsimp only [diffN]; rw [map_sub, Submodule.coe_sub, galerkinDiscreteA_apply,
      discreteA_apply]; abel]
  have hcoe : G.embed (diffN : V) =
      G.embed (v_seq N : V) - G.embed (projInitial G (A.subspace N) v : V) := by
    dsimp only [diffN]; rw [Submodule.coe_sub, map_sub]
  exact (norm_add_le _ _).trans
    (add_le_add (by simpa only [M, hcoe] using hbound q (A.subspace N) hs diffN) le_rfl)

private def galerkinAntidualB (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [CompleteSpace U] : Antidual V →L[ℝ] U :=
  ((P.galerkinSemigroupVOp q U τ - ContinuousLinearMap.id ℝ U) -
    P.shiftConst • P.galerkinIntegralSemigroupVOp q U τ).comp (P.subspaceZeroResolvent q U)

private lemma galerkinAntidualB_apply_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (τ : ℝ) (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    P.galerkinAntidualB q τ U f =
      P.galerkinSemigroupVOp q U τ (P.subspaceZeroResolvent q U f) -
        P.subspaceZeroResolvent q U f -
        P.shiftConst • P.galerkinIntegralSemigroupVOp q U τ (P.subspaceZeroResolvent q U f) := by
  simp only [galerkinAntidualB, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply]

private lemma galerkinDiscreteB_eq_antidualB (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (τ : ℝ) (U : Submodule ℂ V) [CompleteSpace U] (u : Fin ν → ℝ) :
    P.galerkinDiscreteB q τ U u = P.galerkinAntidualB q τ U (P.inputOp q u) := rfl

/-- Pointwise convergence of the sampled-time Galerkin input operator
$\hat{\mathbf{B}}^N(\mathbf{q}) u \to \hat{\mathbf{B}}(\mathbf{q}) u$ in $V$ for $\tau > 0$
under **C1**. -/
theorem tendsto_galerkinDiscreteB_apply (P : ParabolicFormFamily Q V H G ν)
    (A : ApproxSubspaces V) (q : Q) {τ : ℝ} (hτ : 0 < τ) (u : Fin ν → ℝ) :
    Tendsto (fun N : ℕ ↦ (P.galerkinDiscreteB q τ (A.subspace N) u : V))
      atTop (nhds (P.discreteB q τ u)) := by
  let wN : ∀ N : ℕ, A.subspace N := fun N ↦ P.subspaceZeroResolvent q (A.subspace N) (P.inputOp q u)
  let w : V := P.zeroResolvent q (P.inputOp q u)
  have hwN_tend : Tendsto (fun N : ℕ ↦ (wN N : V)) atTop (nhds w) := by
    obtain ⟨x_seq, hx_mem, hx_tend⟩ := A.approx w
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N ↦ (P.shiftedBoundConst / P.μ₀) * ‖w - x_seq N‖)
      (fun _ ↦ norm_nonneg _)
      (fun N ↦ by
        rw [norm_sub_rev]
        exact P.cea_subspaceZeroResolvent q (A.subspace N) (P.inputOp q u) ⟨x_seq N, hx_mem N⟩)
      (by
        have hlim : Tendsto (fun N ↦ ‖w - x_seq N‖) atTop (nhds 0) := by
          simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hx_tend
        simpa using (tendsto_const_nhds (x := P.shiftedBoundConst / P.μ₀)).mul hlim)
  have hwN_embed : Tendsto (fun N : ℕ ↦ G.embed (wN N : V)) atTop (nhds (G.embed w)) :=
    (G.embed.continuous.tendsto w).comp hwN_tend
  obtain ⟨C_HV, hCHV, hbound⟩ := P.norm_galerkinSemigroupVOp_coe_le
  let C_dom : ℝ := C_HV * Real.exp (P.shiftConst * τ) *
    (‖G.embed‖ * (P.μ₀⁻¹ * ‖P.inputOp q u‖))
  have hint_tend : Tendsto (fun N : ℕ ↦
      ∫ s in (0 : ℝ)..τ, (P.galerkinSemigroupVOp q (A.subspace N) s (wN N) : V))
      atTop (nhds (∫ s in (0 : ℝ)..τ, P.dunfordSemigroupVOp q s w)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ C_dom * s ^ (-(1 / 2 : ℝ)))
      (Eventually.of_forall fun N ↦ by
        rw [Set.uIoc_of_le hτ.le]
        exact (P.intervalIntegrable_galerkinSemigroupVOp_coe q (A.subspace N) hτ
          (wN N)).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun s hs ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul C_dom)
      (Eventually.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le hτ.le] at hs
        exact P.tendsto_galerkinSemigroupVOp_of_tendsto_embed A q hs.1 hwN_embed)
    rw [Set.uIoc_of_le hτ.le] at hs
    have hwN_norm : ‖G.embed (wN N : V)‖ ≤ ‖G.embed‖ * (P.μ₀⁻¹ * ‖P.inputOp q u‖) :=
      (G.embed.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (P.norm_subspaceZeroResolvent_le q (A.subspace N) _)
          (norm_nonneg _))
    exact (hbound q (A.subspace N) hs.1 (wN N)).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 P.shiftConst_pos.le)) hCHV.le)
        (Real.rpow_nonneg hs.1.le (-(1 / 2 : ℝ)))) hwN_norm (norm_nonneg _)
        (mul_nonneg (mul_nonneg hCHV.le (Real.exp_nonneg _))
          (Real.rpow_nonneg hs.1.le _))).trans_eq (by dsimp only [C_dom]; ring))
  have heqN : ∀ N : ℕ, (P.galerkinDiscreteB q τ (A.subspace N) u : V) =
      (P.galerkinSemigroupVOp q (A.subspace N) τ (wN N) : V) - (wN N : V) -
      P.shiftConst • ∫ s in (0 : ℝ)..τ,
        (P.galerkinSemigroupVOp q (A.subspace N) s (wN N) : V) := fun N ↦ by
    rw [P.galerkinDiscreteB_apply_of_pos q hτ (A.subspace N) u, Submodule.coe_sub,
      Submodule.coe_sub, Submodule.coe_smul_of_tower,
      P.coe_intervalIntegral_galerkinSemigroupVOp q (A.subspace N) τ (wN N)]
  simp_rw [heqN]; rw [P.discreteB_apply_of_pos q hτ u]
  exact ((P.tendsto_galerkinSemigroupVOp_of_tendsto_embed A q hτ hwN_embed).sub hwN_tend).sub
    (tendsto_const_nhds.smul hint_tend)

private lemma equicontinuous_galerkinSemigroupVOp (P : ParabolicFormFamily Q V H G ν)
    {s : ℝ} (hs : 0 < s) (M_v : ℝ) :
    ∀ q₀ : Q, ∀ ε > 0, ∃ δ > 0, ∀ (U : Submodule ℂ V) [CompleteSpace U] (v : U) (q : Q),
      ‖G.embed (v : V)‖ ≤ M_v → dist q q₀ < δ →
      ‖(P.galerkinSemigroupVOp q U s v : V) - (P.galerkinSemigroupVOp q₀ U s v : V)‖ < ε := by
  obtain ⟨L_HV, _, hlip⟩ := P.norm_galerkinSemigroupVOp_sub_param_coe_le
  intro q₀ ε hε
  let L : ℝ := L_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) * max M_v 0 + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun U _ v q hv hq ↦ ?_⟩
  calc ‖(P.galerkinSemigroupVOp q U s v : V) - (P.galerkinSemigroupVOp q₀ U s v : V)‖
      ≤ L_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) * dist q q₀ *
          ‖G.embed (v : V)‖ := hlip q q₀ U hs v
    _ ≤ (L_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) * max M_v 0) * dist q q₀ :=
        (mul_le_mul_of_nonneg_left (hv.trans (le_max_left _ _)) (by positivity)).trans_eq (by ring)
    _ ≤ L * dist q q₀ := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) dist_nonneg
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hq hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma continuous_galerkinSemigroupVOp_apply_of_pos
    (P : ParabolicFormFamily Q V H G ν) (U : Submodule ℂ V) [CompleteSpace U]
    {s : ℝ} (hs : 0 < s) (v : U) :
    Continuous (fun q : Q ↦ P.galerkinSemigroupVOp q U s v) := by
  rw [Metric.continuous_iff]; intro q₀ ε hε
  obtain ⟨δ, hδ, heq⟩ := P.equicontinuous_galerkinSemigroupVOp hs ‖G.embed (v : V)‖ q₀ ε hε
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub]; exact heq U v q le_rfl hq

/-- Continuity of $\mathbf{q} \mapsto \hat{\mathbf{A}}^U(\mathbf{q}) v$ for $\tau > 0$ on any
complete subspace $U \le V$. -/
theorem continuous_galerkinDiscreteA_apply (P : ParabolicFormFamily Q V H G ν)
    (U : Submodule ℂ V) [CompleteSpace U] {τ : ℝ} (hτ : 0 < τ) (v : U) :
    Continuous (fun q : Q ↦ P.galerkinDiscreteA q τ U v) :=
  P.continuous_galerkinSemigroupVOp_apply_of_pos U hτ v

private lemma continuous_galerkinSemigroupVOp_compose (P : ParabolicFormFamily Q V H G ν)
    (U : Submodule ℂ V) [CompleteSpace U] {s : ℝ} (hs : 0 < s)
    {w : Q → U} (hw : Continuous w) :
    Continuous (fun q : Q ↦ P.galerkinSemigroupVOp q U s (w q)) := by
  obtain ⟨M_A, hMA, hbound⟩ := P.exists_norm_galerkinDiscreteA_le hs
  rw [Metric.continuous_iff]; intro q₀ ε hε
  obtain ⟨δ₁, hδ₁, hw_ball⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := q₀))
    (ε / (2 * M_A)) (by positivity)
  obtain ⟨δ₂, hδ₂, hS_ball⟩ := Metric.continuousAt_iff.mp
    ((P.continuous_galerkinSemigroupVOp_apply_of_pos U hs (w q₀)).continuousAt (x := q₀))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, show P.galerkinSemigroupVOp q U s (w q) -
      P.galerkinSemigroupVOp q₀ U s (w q₀) =
      P.galerkinSemigroupVOp q U s (w q - w q₀) +
      (P.galerkinSemigroupVOp q U s (w q₀) - P.galerkinSemigroupVOp q₀ U s (w q₀)) from by
    rw [map_sub]; abel]
  have h1 : ‖P.galerkinSemigroupVOp q U s (w q - w q₀)‖ < ε / 2 := by
    calc _ ≤ ‖P.galerkinSemigroupVOp q U s‖ * ‖w q - w q₀‖ :=
          (P.galerkinSemigroupVOp q U s).le_opNorm _
      _ ≤ M_A * dist (w q) (w q₀) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hbound q U) (norm_nonneg _)
      _ < M_A * (ε / (2 * M_A)) :=
          mul_lt_mul_of_pos_left (hw_ball (hq.trans_le (min_le_left _ _))) hMA
      _ = ε / 2 := by field_simp [hMA.ne']
  have h2 : ‖P.galerkinSemigroupVOp q U s (w q₀) -
      P.galerkinSemigroupVOp q₀ U s (w q₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hS_ball (hq.trans_le (min_le_right _ _))
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma norm_integral_rpow_half_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {τ M : ℝ} (hτ : 0 < τ)
    (hf : ∀ s ∈ Set.Ioc 0 τ, ‖f s‖ ≤ M * s ^ (-(1 / 2 : ℝ))) :
    ‖∫ s in (0 : ℝ)..τ, f s‖ ≤ M * (2 * τ ^ (1 / 2 : ℝ)) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ M * s ^ (-(1 / 2 : ℝ))) volume 0 τ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul M
  have hle := intervalIntegral.norm_integral_le_of_norm_le hτ.le
    (Filter.Eventually.of_forall hf) hint
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
    Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0), sub_zero] at hle
  have hnum : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
  rw [hnum] at hle; exact hle.trans_eq (by ring)

private lemma norm_galerkinIntegralSemigroupVOp_coe_le
    (P : ParabolicFormFamily Q V H G ν) (q : Q) (U : Submodule ℂ V) [CompleteSpace U]
    {τ : ℝ} (hτ : 0 < τ) (v : U) :
    ‖(P.galerkinIntegralSemigroupVOp q U τ v : V)‖ ≤
      (P.norm_galerkinSemigroupVOp_coe_le.choose * ‖G.embed‖ * Real.exp (P.shiftConst * τ) *
        (2 * τ ^ (1 / 2 : ℝ))) * ‖(v : V)‖ := by
  obtain ⟨hCHV, hsem_bound⟩ := P.norm_galerkinSemigroupVOp_coe_le.choose_spec
  set C_HV := P.norm_galerkinSemigroupVOp_coe_le.choose
  rw [P.galerkinIntegralSemigroupVOp_apply_of_pos q U hτ v,
    P.coe_intervalIntegral_galerkinSemigroupVOp q U τ v]
  refine (norm_integral_rpow_half_le
    (M := C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * ‖(v : V)‖) hτ fun s hs ↦
    (hsem_bound q U hs.1 v).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 P.shiftConst_pos.le)) hCHV.le)
        (Real.rpow_nonneg hs.1.le (-(1 / 2 : ℝ)))) (G.embed.le_opNorm _) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hCHV.le (Real.exp_nonneg _))
          (Real.rpow_nonneg hs.1.le _))).trans_eq (by ring))).trans_eq (by ring)

private lemma norm_galerkinAntidualB_le (P : ParabolicFormFamily Q V H G ν)
    (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {τ : ℝ} (hτ : 0 < τ) (f : Antidual V) :
    ‖(P.galerkinAntidualB q τ U f : V)‖ ≤
      (P.norm_galerkinSemigroupVOp_coe_le.choose * Real.exp (P.shiftConst * τ) *
        τ ^ (-(1 / 2 : ℝ)) * ‖G.embed‖ + 1 +
        P.shiftConst * (P.norm_galerkinSemigroupVOp_coe_le.choose * ‖G.embed‖ *
          Real.exp (P.shiftConst * τ) * (2 * τ ^ (1 / 2 : ℝ)))) *
      (P.μ₀⁻¹ * ‖f‖) := by
  obtain ⟨_, hsem_bound⟩ := P.norm_galerkinSemigroupVOp_coe_le.choose_spec
  set C_HV := P.norm_galerkinSemigroupVOp_coe_le.choose
  have hκ := P.shiftConst_pos
  let w : U := P.subspaceZeroResolvent q U f
  rw [P.galerkinAntidualB_apply_of_pos q τ U f, Submodule.coe_sub, Submodule.coe_sub,
    Submodule.coe_smul_of_tower]
  change ‖(P.galerkinSemigroupVOp q U τ w : V) - (w : V) -
      P.shiftConst • (P.galerkinIntegralSemigroupVOp q U τ w : V)‖ ≤ _
  have hsmul : ‖P.shiftConst • (P.galerkinIntegralSemigroupVOp q U τ w : V)‖ =
      P.shiftConst * ‖(P.galerkinIntegralSemigroupVOp q U τ w : V)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hκ.le]
  have h1 : ‖(P.galerkinSemigroupVOp q U τ w : V) - (w : V) -
      P.shiftConst • (P.galerkinIntegralSemigroupVOp q U τ w : V)‖ ≤
      (C_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * ‖G.embed‖ + 1 +
        P.shiftConst * (C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) *
          (2 * τ ^ (1 / 2 : ℝ)))) * ‖(w : V)‖ := by
    calc _ ≤ (‖(P.galerkinSemigroupVOp q U τ w : V)‖ + ‖(w : V)‖) +
            P.shiftConst * ‖(P.galerkinIntegralSemigroupVOp q U τ w : V)‖ := by
          rw [← hsmul]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (C_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * (‖G.embed‖ * ‖(w : V)‖) +
            ‖(w : V)‖) +
          P.shiftConst * ((C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) *
            (2 * τ ^ (1 / 2 : ℝ))) * ‖(w : V)‖) :=
          add_le_add (add_le_add ((hsem_bound q U hτ w).trans
            (mul_le_mul_of_nonneg_left (G.embed.le_opNorm _) (by positivity))) le_rfl)
            (mul_le_mul_of_nonneg_left (P.norm_galerkinIntegralSemigroupVOp_coe_le q U hτ w) hκ.le)
      _ = _ := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left (P.norm_subspaceZeroResolvent_le q U f) (by positivity))

private lemma semigroup_sub_param_bound (P : ParabolicFormFamily Q V H G ν)
    (q q₀ : Q) (U : Submodule ℂ V) [CompleteSpace U] {s : ℝ} (hs : 0 < s)
    (w w₀ : U) {M_w : ℝ} (hw₀ : ‖G.embed (w₀ : V)‖ ≤ M_w) :
    ‖(P.galerkinSemigroupVOp q U s w : V) - (P.galerkinSemigroupVOp q₀ U s w₀ : V)‖ ≤
      (P.norm_galerkinSemigroupVOp_coe_le.choose * Real.exp (P.shiftConst * s) *
        s ^ (-(1 / 2 : ℝ)) * ‖G.embed‖) * ‖(w : V) - (w₀ : V)‖ +
      P.norm_galerkinSemigroupVOp_sub_param_coe_le.choose * Real.exp (P.shiftConst * s) *
        s ^ (-(1 / 2 : ℝ)) * dist q q₀ * M_w := by
  obtain ⟨_, hsem_bound⟩ := P.norm_galerkinSemigroupVOp_coe_le.choose_spec
  obtain ⟨_, hsem_lip⟩ := P.norm_galerkinSemigroupVOp_sub_param_coe_le.choose_spec
  rw [show (P.galerkinSemigroupVOp q U s w : V) - (P.galerkinSemigroupVOp q₀ U s w₀ : V) =
      (P.galerkinSemigroupVOp q U s (w - w₀) : V) +
      ((P.galerkinSemigroupVOp q U s w₀ : V) - (P.galerkinSemigroupVOp q₀ U s w₀ : V)) from by
    rw [map_sub, Submodule.coe_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((hsem_lip q q₀ U hs w₀).trans (mul_le_mul_of_nonneg_left hw₀ (by positivity))))
  refine (hsem_bound q U hs (w - w₀)).trans ?_; rw [Submodule.coe_sub]
  exact (mul_le_mul_of_nonneg_left (G.embed.le_opNorm _) (by positivity)).trans_eq (by ring)

private lemma equicontinuous_galerkinDiscreteB (P : ParabolicFormFamily Q V H G ν)
    (u₀ : Fin ν → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ q₀ : Q, ∀ ε > 0, ∃ δ > 0, ∀ (U : Submodule ℂ V) [CompleteSpace U] (q : Q),
      dist q q₀ < δ →
      ‖(P.galerkinDiscreteB q τ U u₀ : V) - (P.galerkinDiscreteB q₀ τ U u₀ : V)‖ < ε := by
  obtain ⟨hCHV, _⟩ := P.norm_galerkinSemigroupVOp_coe_le.choose_spec
  set C_HV := P.norm_galerkinSemigroupVOp_coe_le.choose
  obtain ⟨hLHV, _⟩ := P.norm_galerkinSemigroupVOp_sub_param_coe_le.choose_spec
  set L_HV := P.norm_galerkinSemigroupVOp_sub_param_coe_le.choose
  have hκ := P.shiftConst_pos; have hμ := P.μ₀_pos
  let K_I : ℝ := C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * (2 * τ ^ (1 / 2 : ℝ))
  let C_op : ℝ := C_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * ‖G.embed‖ + 1 +
    P.shiftConst * K_I
  have hCop : 0 < C_op := by positivity
  intro q₀ ε hε
  obtain ⟨δ₁, hδ₁, hB_ball⟩ := Metric.continuousAt_iff.mp
    (((P.continuous_inputOp).clm_apply (continuous_const : Continuous fun _ : Q ↦ u₀)).continuousAt
      (x := q₀)) (ε / (2 * (C_op * P.μ₀⁻¹ + 1))) (by positivity)
  let f₀ : Antidual V := P.inputOp q₀ u₀
  let M_w : ℝ := ‖G.embed‖ * (P.μ₀⁻¹ * ‖f₀‖)
  let L_R : ℝ := C_op * (P.μ₀⁻¹ ^ 2 * ‖f₀‖) +
    L_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * M_w +
    P.shiftConst * (L_HV * Real.exp (P.shiftConst * τ) * (2 * τ ^ (1 / 2 : ℝ)) * M_w) + 1
  have hLR : 0 < L_R := by positivity
  refine ⟨min δ₁ (ε / (2 * L_R)), lt_min hδ₁ (by positivity), fun U _ q hq ↦ ?_⟩
  simp_rw [P.galerkinDiscreteB_eq_antidualB]
  have h1 : ‖(P.galerkinAntidualB q τ U (P.inputOp q u₀) : V) -
      (P.galerkinAntidualB q τ U f₀ : V)‖ < ε / 2 := by
    rw [← Submodule.coe_sub, ← map_sub]
    calc _ ≤ C_op * (P.μ₀⁻¹ * ‖P.inputOp q u₀ - f₀‖) := P.norm_galerkinAntidualB_le q U hτ _
      _ ≤ (C_op * P.μ₀⁻¹ + 1) * dist (P.inputOp q u₀) f₀ := by
          rw [dist_eq_norm, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C_op * P.μ₀⁻¹ + 1) * (ε / (2 * (C_op * P.μ₀⁻¹ + 1))) :=
          mul_lt_mul_of_pos_left (hB_ball (hq.trans_le (min_le_left _ _))) (by positivity)
      _ = ε / 2 := by
          have hne : C_op * P.μ₀⁻¹ + 1 ≠ 0 := by positivity
          field_simp [hne]
  have h2 : ‖(P.galerkinAntidualB q τ U f₀ : V) - (P.galerkinAntidualB q₀ τ U f₀ : V)‖ < ε / 2 := by
    let w : U := P.subspaceZeroResolvent q U f₀
    let w₀ : U := P.subspaceZeroResolvent q₀ U f₀
    have hw₀_embed : ‖G.embed (w₀ : V)‖ ≤ M_w :=
      (G.embed.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (P.norm_subspaceZeroResolvent_le q₀ U f₀) (norm_nonneg _))
    have htermI : ‖(P.galerkinIntegralSemigroupVOp q U τ w : V) -
        (P.galerkinIntegralSemigroupVOp q₀ U τ w₀ : V)‖ ≤
        K_I * ‖(w : V) - (w₀ : V)‖ +
        L_HV * Real.exp (P.shiftConst * τ) * (2 * τ ^ (1 / 2 : ℝ)) * dist q q₀ * M_w := by
      rw [P.galerkinIntegralSemigroupVOp_apply_of_pos q U hτ w,
        P.galerkinIntegralSemigroupVOp_apply_of_pos q₀ U hτ w₀,
        P.coe_intervalIntegral_galerkinSemigroupVOp q U τ w,
        P.coe_intervalIntegral_galerkinSemigroupVOp q₀ U τ w₀, ← intervalIntegral.integral_sub
        (P.intervalIntegrable_galerkinSemigroupVOp_coe q U hτ w)
        (P.intervalIntegrable_galerkinSemigroupVOp_coe q₀ U hτ w₀)]
      let C_s : ℝ := (C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ)) * ‖(w : V) - (w₀ : V)‖ +
        (L_HV * Real.exp (P.shiftConst * τ) * dist q q₀ * M_w)
      refine (norm_integral_rpow_half_le hτ (M := C_s) fun s hs ↦ ?_).trans_eq
        (by dsimp only [C_s, K_I]; ring)
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hκ.le)
      have hpow := Real.rpow_nonneg hs.1.le (-(1 / 2 : ℝ))
      have h1s : C_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) * ‖G.embed‖ *
          ‖(w : V) - (w₀ : V)‖ ≤
          (C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * ‖(w : V) - (w₀ : V)‖) *
            s ^ (-(1 / 2 : ℝ)) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp hCHV.le) hpow) (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring)
      have h2s : L_HV * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) * dist q q₀ * M_w ≤
          (L_HV * Real.exp (P.shiftConst * τ) * dist q q₀ * M_w) * s ^ (-(1 / 2 : ℝ)) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp hLHV.le) hpow) dist_nonneg)
          (by positivity)).trans_eq (by ring)
      exact (P.semigroup_sub_param_bound q q₀ U hs.1 w w₀ hw₀_embed).trans
        ((add_le_add h1s h2s).trans_eq (by dsimp only [C_s]; ring))
    rw [P.galerkinAntidualB_apply_of_pos q τ U f₀, P.galerkinAntidualB_apply_of_pos q₀ τ U f₀]
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower]
    have hsmul : ‖P.shiftConst • ((P.galerkinIntegralSemigroupVOp q U τ w : V) -
          (P.galerkinIntegralSemigroupVOp q₀ U τ w₀ : V))‖ =
        P.shiftConst * ‖(P.galerkinIntegralSemigroupVOp q U τ w : V) -
          (P.galerkinIntegralSemigroupVOp q₀ U τ w₀ : V)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
    have hnormB : ‖((P.galerkinSemigroupVOp q U τ w : V) - (w : V) -
          P.shiftConst • (P.galerkinIntegralSemigroupVOp q U τ w : V)) -
        ((P.galerkinSemigroupVOp q₀ U τ w₀ : V) - (w₀ : V) -
          P.shiftConst • (P.galerkinIntegralSemigroupVOp q₀ U τ w₀ : V))‖ ≤
        ‖(P.galerkinSemigroupVOp q U τ w : V) - (P.galerkinSemigroupVOp q₀ U τ w₀ : V)‖ +
          ‖(w : V) - (w₀ : V)‖ +
          P.shiftConst * ‖(P.galerkinIntegralSemigroupVOp q U τ w : V) -
            (P.galerkinIntegralSemigroupVOp q₀ U τ w₀ : V)‖ := by
      rw [show ((P.galerkinSemigroupVOp q U τ w : V) - (w : V) -
            P.shiftConst • (P.galerkinIntegralSemigroupVOp q U τ w : V)) -
          ((P.galerkinSemigroupVOp q₀ U τ w₀ : V) - (w₀ : V) -
            P.shiftConst • (P.galerkinIntegralSemigroupVOp q₀ U τ w₀ : V)) =
          ((P.galerkinSemigroupVOp q U τ w : V) - (P.galerkinSemigroupVOp q₀ U τ w₀ : V)) -
          ((w : V) - (w₀ : V)) -
          P.shiftConst • ((P.galerkinIntegralSemigroupVOp q U τ w : V) -
            (P.galerkinIntegralSemigroupVOp q₀ U τ w₀ : V)) from by rw [smul_sub]; abel, ← hsmul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hw_sub : C_op * ‖(w : V) - (w₀ : V)‖ ≤ C_op * (P.μ₀⁻¹ ^ 2 * ‖f₀‖) * dist q q₀ :=
      (mul_le_mul_of_nonneg_left (P.subspaceZeroResolvent_sub_param q q₀ U f₀) hCop.le).trans_eq
        (by ring)
    have hA := P.semigroup_sub_param_bound q q₀ U hτ w w₀ hw₀_embed
    have hmulI := mul_le_mul_of_nonneg_left htermI hκ.le
    have hCeq : (C_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * ‖G.embed‖) *
        ‖(w : V) - (w₀ : V)‖ + ‖(w : V) - (w₀ : V)‖ +
        P.shiftConst * (K_I * ‖(w : V) - (w₀ : V)‖) = C_op * ‖(w : V) - (w₀ : V)‖ := by
      dsimp only [C_op]; ring
    have hDeq : L_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * dist q q₀ * M_w +
        P.shiftConst * (L_HV * Real.exp (P.shiftConst * τ) * (2 * τ ^ (1 / 2 : ℝ)) *
          dist q q₀ * M_w) + dist q q₀ = L_R * dist q q₀ -
        C_op * (P.μ₀⁻¹ ^ 2 * ‖f₀‖) * dist q q₀ := by
      dsimp only [L_R]; ring
    calc _ ≤ L_R * dist q q₀ := by linarith [dist_nonneg (x := q) (y := q₀)]
      _ < L_R * (ε / (2 * L_R)) := mul_lt_mul_of_pos_left (hq.trans_le (min_le_right _ _)) hLR
      _ = ε / 2 := by field_simp [hLR.ne']
  rw [show (P.galerkinAntidualB q τ U (P.inputOp q u₀) : V) -
      (P.galerkinAntidualB q₀ τ U (P.inputOp q₀ u₀) : V) =
      ((P.galerkinAntidualB q τ U (P.inputOp q u₀) : V) - (P.galerkinAntidualB q τ U f₀ : V)) +
      ((P.galerkinAntidualB q τ U f₀ : V) - (P.galerkinAntidualB q₀ τ U f₀ : V)) by
    dsimp only [f₀]; abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Continuity of $\mathbf{q} \mapsto \hat{\mathbf{B}}^U(\mathbf{q}) u$ for $\tau > 0$ on any
complete subspace $U \le V$. -/
theorem continuous_galerkinDiscreteB_apply (P : ParabolicFormFamily Q V H G ν)
    (U : Submodule ℂ V) [CompleteSpace U] {τ : ℝ} (hτ : 0 < τ) (u : Fin ν → ℝ) :
    Continuous (fun q : Q ↦ P.galerkinDiscreteB q τ U u) := by
  rw [Metric.continuous_iff]; intro q₀ ε hε
  obtain ⟨δ, hδ, heq⟩ := P.equicontinuous_galerkinDiscreteB u hτ q₀ ε hε
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub]; exact heq U q hq

/-- Continuity of $\mathbf{q} \mapsto x_k^U(\mathbf{q})$ for every step $k \in \mathbb{N}$ when
$\tau > 0$ on any finite-dimensional subspace $U \le V$. -/
theorem continuous_galerkinState (P : ParabolicFormFamily Q V H G ν)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] {τ : ℝ} (hτ : 0 < τ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    Continuous (fun q : Q ↦ P.galerkinState q τ U x₀ u k) := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  induction k with
  | zero => simp only [galerkinState_zero]; exact continuous_const
  | succ k ih =>
    simp only [galerkinState_succ, galerkinDiscreteA_apply]
    exact (P.continuous_galerkinSemigroupVOp_compose U hτ ih).add
      (P.continuous_galerkinDiscreteB_apply U hτ (u k))

/-- Continuity of $\mathbf{q} \mapsto y_k^U(\mathbf{q})$ for every step $k \in \mathbb{N}$ when
$\tau > 0$ on any finite-dimensional subspace $U \le V$. -/
theorem continuous_galerkinOutput (P : ParabolicFormFamily Q V H G ν)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] {τ : ℝ} (hτ : 0 < τ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    Continuous (fun q : Q ↦ P.galerkinOutput q τ U x₀ u k) := by
  simp only [galerkinOutput_def, galerkinDiscreteC_apply]
  exact P.continuous_outputOp.clm_apply
    (continuous_subtype_val.comp (P.continuous_galerkinState U hτ x₀ u k))

private lemma exists_uniform_norm_galerkinState_le (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] {τ : ℝ} (hτ : 0 < τ) (x₀ : V) (u : ℕ → Fin ν → ℝ) :
    ∀ k : ℕ, 1 ≤ k → ∃ M_x > 0, ∀ (U : Submodule ℂ V) [FiniteDimensional ℂ U] (q : Q),
      ‖(P.galerkinState q τ U x₀ u k : V)‖ ≤ M_x := by
  obtain ⟨M_A, hMA, hA_bound⟩ := P.exists_norm_galerkinDiscreteA_le hτ
  obtain ⟨_, hsem_bound⟩ := P.norm_galerkinSemigroupVOp_coe_le.choose_spec
  set C_HV := P.norm_galerkinSemigroupVOp_coe_le.choose
  have hκ := P.shiftConst_pos; have hμ := P.μ₀_pos
  obtain ⟨C_B, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn P.continuous_inputOp.continuousOn
  let M_B : ℝ := max C_B 1
  let C_op : ℝ := C_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * ‖G.embed‖ + 1 +
    P.shiftConst * (C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * (2 * τ ^ (1 / 2 : ℝ)))
  have hCop : 0 < C_op := by positivity
  have hB_unif : ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U] (u₀ : Fin ν → ℝ),
      ‖(P.galerkinDiscreteB q τ U u₀ : V)‖ ≤ C_op * (P.μ₀⁻¹ * (M_B * ‖u₀‖)) :=
    fun q U _ u₀ ↦ (P.norm_galerkinAntidualB_le q U hτ (P.inputOp q u₀)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (((P.inputOp q).le_opNorm u₀).trans
        (mul_le_mul_of_nonneg_right ((hCB q (Set.mem_univ q)).trans (le_max_left _ _))
          (norm_nonneg u₀))) (inv_nonneg.mpr hμ.le)) hCop.le)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk) with rfl | hk_pos
    · refine ⟨C_HV * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)) * (‖G.embed‖ * ‖x₀‖) +
          C_op * (P.μ₀⁻¹ * (M_B * ‖u 0‖)) + 1, by positivity, fun U _ q ↦ ?_⟩
      have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
      simp only [galerkinState_succ, galerkinState_zero, Submodule.coe_add, galerkinDiscreteA_apply]
      have h1 := (hsem_bound q U hτ (projInitial G U x₀)).trans (mul_le_mul_of_nonneg_left
        ((norm_embed_projH_le G U (G.embed x₀)).trans (G.embed.le_opNorm x₀)) (by positivity))
      exact (norm_add_le _ _).trans ((add_le_add h1 (hB_unif q U (u 0))).trans (by linarith))
    · obtain ⟨M_k, hMk, hk_bound⟩ := ih hk_pos
      refine ⟨M_A * M_k + C_op * (P.μ₀⁻¹ * (M_B * ‖u k‖)) + 1, by positivity, fun U _ q ↦ ?_⟩
      have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
      simp only [galerkinState_succ, galerkinDiscreteA_apply, Submodule.coe_add]
      have h1 : ‖(P.galerkinSemigroupVOp q U τ (P.galerkinState q τ U x₀ u k) : V)‖ ≤
        M_A * M_k := by
        change ‖P.galerkinSemigroupVOp q U τ (P.galerkinState q τ U x₀ u k)‖ ≤ M_A * M_k
        exact ((P.galerkinSemigroupVOp q U τ).le_opNorm _).trans
          (mul_le_mul (hA_bound q U) (hk_bound U q) (norm_nonneg _) hMA.le)
      exact (norm_add_le _ _).trans ((add_le_add h1 (hB_unif q U (u k))).trans (by linarith))

private lemma equicontinuous_galerkinState (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] {τ : ℝ} (hτ : 0 < τ) (x₀ : V) (u : ℕ → Fin ν → ℝ) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ q₀ : Q, ∀ ε > 0, ∃ δ > 0, ∀ (U : Submodule ℂ V) [FiniteDimensional ℂ U] (q : Q),
        dist q q₀ < δ →
        ‖(P.galerkinState q τ U x₀ u k : V) - (P.galerkinState q₀ τ U x₀ u k : V)‖ < ε := by
  obtain ⟨M_A, hMA, hA_bound⟩ := P.exists_norm_galerkinDiscreteA_le hτ
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk) with rfl | hk_pos
    · intro q₀ ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_S⟩ := P.equicontinuous_galerkinSemigroupVOp hτ (‖G.embed‖ * ‖x₀‖)
        q₀ (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hδ₂_B⟩ := P.equicontinuous_galerkinDiscreteB (u 0) hτ q₀ (ε / 2)
        (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun U _ q hq ↦ ?_⟩
      have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
      simp only [galerkinState_succ, galerkinState_zero, Submodule.coe_add, galerkinDiscreteA_apply,
        add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt ((add_lt_add
        (hδ₁_S U (projInitial G U x₀) q ((norm_embed_projH_le G U (G.embed x₀)).trans
          (G.embed.le_opNorm x₀)) (hq.trans_le (min_le_left _ _)))
        (hδ₂_B U q (hq.trans_le (min_le_right _ _)))).trans_eq (add_halves ε))
    · obtain ⟨M_k, _, hk_bound⟩ := P.exists_uniform_norm_galerkinState_le hτ x₀ u k hk_pos
      intro q₀ ε hε
      have hε3 : 0 < ε / 3 := by positivity
      obtain ⟨δ₁, hδ₁, hδ₁_state⟩ := ih hk_pos q₀ (ε / (3 * M_A)) (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂_B⟩ := P.equicontinuous_galerkinDiscreteB (u k) hτ q₀ (ε / 3) hε3
      obtain ⟨δ₃, hδ₃, hδ₃_S⟩ := P.equicontinuous_galerkinSemigroupVOp hτ (‖G.embed‖ * M_k)
        q₀ (ε / 3) hε3
      refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun U _ q hq ↦ ?_⟩
      have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
      let xq : U := P.galerkinState q τ U x₀ u k
      let xq₀ : U := P.galerkinState q₀ τ U x₀ u k
      simp only [galerkinState_succ, Submodule.coe_add, galerkinDiscreteA_apply]
      rw [show ((P.galerkinSemigroupVOp q U τ xq : V) + (P.galerkinDiscreteB q τ U (u k) : V)) -
          ((P.galerkinSemigroupVOp q₀ U τ xq₀ : V) + (P.galerkinDiscreteB q₀ τ U (u k) : V)) =
          (P.galerkinSemigroupVOp q U τ (xq - xq₀) : V) +
          ((P.galerkinSemigroupVOp q U τ xq₀ : V) - (P.galerkinSemigroupVOp q₀ U τ xq₀ : V)) +
          ((P.galerkinDiscreteB q τ U (u k) : V) - (P.galerkinDiscreteB q₀ τ U (u k) : V)) from by
        rw [map_sub, Submodule.coe_sub]; abel]
      have hA_term : ‖(P.galerkinSemigroupVOp q U τ (xq - xq₀) : V)‖ < ε / 3 := by
        change ‖P.galerkinSemigroupVOp q U τ (xq - xq₀)‖ < ε / 3
        calc _ ≤ ‖P.galerkinSemigroupVOp q U τ‖ * ‖xq - xq₀‖ :=
              (P.galerkinSemigroupVOp q U τ).le_opNorm _
          _ ≤ M_A * ‖(xq : V) - (xq₀ : V)‖ := by
              rw [← Submodule.coe_sub, Submodule.norm_coe]
              exact mul_le_mul_of_nonneg_right (hA_bound q U) (norm_nonneg _)
          _ < M_A * (ε / (3 * M_A)) :=
              mul_lt_mul_of_pos_left (hδ₁_state U q (hq.trans_le (min_le_left _ _))) hMA
          _ = ε / 3 := by field_simp [hMA.ne']
      have hS_term := hδ₃_S U xq₀ q ((G.embed.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hk_bound U q₀) (norm_nonneg _)))
        (hq.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hB_term := hδ₂_B U q (hq.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      exact (norm_add_le _ _).trans_lt (add_lt_add ((norm_add_le _ _).trans_lt
        (add_lt_add hA_term hS_term)) hB_term |>.trans_eq (by ring))

private lemma tendsto_galerkinState_apply (P : ParabolicFormFamily Q V H G ν)
    (A : ApproxSubspaces V) (q : Q) {τ : ℝ} (hτ : 0 < τ) (x₀ : V) (u : ℕ → Fin ν → ℝ) :
    ∀ k : ℕ, 1 ≤ k → Tendsto (fun N : ℕ ↦ (P.galerkinState q τ (A.subspace N) x₀ u k : V))
      atTop (nhds (P.discreteState q τ x₀ u k)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk) with rfl | hk_pos
    · simp only [galerkinState_succ, galerkinState_zero, discreteState_succ, discreteState_zero,
        Submodule.coe_add]
      exact (P.tendsto_galerkinDiscreteA_projInitial_apply A q hτ x₀).add
        (P.tendsto_galerkinDiscreteB_apply A q hτ (u 0))
    · have hk_embed : Tendsto (fun N : ℕ ↦
          G.embed (P.galerkinState q τ (A.subspace N) x₀ u k : V))
          atTop (nhds (G.embed (P.discreteState q τ x₀ u k))) :=
        (G.embed.continuous.tendsto _).comp (ih hk_pos)
      simp only [galerkinState_succ, discreteState_succ, Submodule.coe_add,
        galerkinDiscreteA_apply, discreteA_apply]
      exact (P.tendsto_galerkinSemigroupVOp_of_tendsto_embed A q hτ hk_embed).add
        (P.tendsto_galerkinDiscreteB_apply A q hτ (u k))

/-- **Section 6 Uniform State Convergence (`main.tex` line 513)**: for any compact metric
parameter space $Q$, $\tau > 0$, initial state $x_0 \in V$, input sequence $u$, and step $k \ge 1$,
the Galerkin state $x_k^N(\mathbf{q})$ converges in $V$ to $x_k(\mathbf{q})$ uniformly in
$\mathbf{q} \in Q$. -/
theorem tendstoUniformly_galerkinState (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] (A : ApproxSubspaces V) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    TendstoUniformly (fun N (q : Q) ↦ (P.galerkinState q τ (A.subspace N) x₀ u k : V))
      (fun q : Q ↦ P.discreteState q τ x₀ u k) atTop := by
  refine tendstoUniformly_of_pointwise_of_equicontinuous
    (fun q ↦ P.tendsto_galerkinState_apply A q hτ x₀ u k hk)
    (fun q₀ ε hε ↦ ?_) (P.continuous_discreteState hτ x₀ u k)
  obtain ⟨δ, hδ, h_eq⟩ := P.equicontinuous_galerkinState hτ x₀ u k hk q₀ ε hε
  exact ⟨δ, hδ, fun N q hq ↦ by rw [dist_eq_norm]; exact h_eq (A.subspace N) q hq⟩

/-- **Section 6 Uniform Output Convergence (`main.tex` line 513)**: for any compact metric
parameter space $Q$, $\tau > 0$, initial state $x_0 \in V$, input sequence $u$, and step $k \ge 1$,
the Galerkin scalar output $y_k^N(\mathbf{q})$ converges to $y_k(\mathbf{q})$ uniformly in
$\mathbf{q} \in Q$. -/
theorem tendstoUniformly_galerkinOutput (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] (A : ApproxSubspaces V) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    TendstoUniformly (fun N (q : Q) ↦ P.galerkinOutput q τ (A.subspace N) x₀ u k)
      (fun q : Q ↦ P.discreteOutput q τ x₀ u k) atTop := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn P.continuous_outputOp.continuousOn
  let M_C : ℝ := max C 1
  have hMC : 0 < M_C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hunif_state := Metric.tendstoUniformly_iff.mp (P.tendstoUniformly_galerkinState A hτ x₀ u hk)
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif_state (ε / M_C) (div_pos hε hMC))
  refine eventually_atTop.mpr ⟨N₀, fun N hN q ↦ ?_⟩
  rw [galerkinOutput_def, discreteOutput_def, galerkinDiscreteC_apply, discreteC_apply,
    Real.dist_eq, ← map_sub]
  calc _ ≤ ‖P.outputOp q‖ * ‖P.discreteState q τ x₀ u k -
          (P.galerkinState q τ (A.subspace N) x₀ u k : V)‖ := (P.outputOp q).le_opNorm _
    _ ≤ M_C * dist (P.discreteState q τ x₀ u k) (P.galerkinState q τ (A.subspace N) x₀ u k : V)
      := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right
          ((hC q (Set.mem_univ q)).trans (le_max_left _ _)) (norm_nonneg _)
    _ < M_C * (ε / M_C) := mul_lt_mul_of_pos_left (hN₀ N hN q) hMC
    _ = ε := mul_div_cancel₀ ε hMC.ne'

/-- **Section 6 Joint Horizon Uniform Convergence (`main.tex` line 513)**: for any compact metric
parameter space $Q$, $\tau > 0$, initial state $x_0 \in V$, input sequence $u$, and horizon
$K \in \mathbb{N}$, both $\|x_k^N(\mathbf{q}) - x_k(\mathbf{q})\|_V \to 0$ and
$|y_k^N(\mathbf{q}) - y_k(\mathbf{q})| \to 0$ uniformly in $\mathbf{q} \in Q$ and
$k \in \{1, \dots, K\}$. -/
theorem tendstoUniformly_galerkinState_and_output_finset (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] (A : ApproxSubspaces V) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : V) (u : ℕ → Fin ν → ℝ) (K : ℕ) :
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : Q, ∀ k ∈ Finset.Icc 1 K,
      ‖(P.galerkinState q τ (A.subspace N) x₀ u k : V) - P.discreteState q τ x₀ u k‖ < ε) ∧
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : Q, ∀ k ∈ Finset.Icc 1 K,
      |P.galerkinOutput q τ (A.subspace N) x₀ u k - P.discreteOutput q τ x₀ u k| < ε) := by
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · simpa only [dist_eq_norm] using forall_finset_Icc_of_tendstoUniformly
      (fun k hk ↦ P.tendstoUniformly_galerkinState A hτ x₀ u hk) K ε hε
  · simpa only [Real.dist_eq] using forall_finset_Icc_of_tendstoUniformly
      (fun k hk ↦ P.tendstoUniformly_galerkinOutput A hτ x₀ u hk) K ε hε

end ParabolicFormFamily

/-! ### Section 6 Verification of Assumptions A1–A3 and Instantiation of Theorems 1 & 3 -/

section ParabolicLikelihoodVerification

/-- Subject-level observation density
$f_i(\mathbf{v}; \mathbf{q}) = \prod_{k=1}^{n_i} \varphi(v_k - y_{k,i}(\mathbf{q}))$
(`main.tex`, Eq. (8), line 302) for an abstract parabolic system with sampling interval
$\tau > 0$, initial states $x_{0,i}$, and zero-order hold inputs $u_i$. -/
def parabolicObsDensity {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν) (τ : ℝ)
    {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ) (φ : ℝ → ℝ)
    (i : Fin m) (v : Fin (n i) → ℝ) (q : Q) : ℝ :=
  obsDensity φ (fun q k ↦ P.discreteOutput q τ (x₀ i) (u i) (k.1 + 1)) v q

/-- Definitional unfolding of `parabolicObsDensity`. -/
theorem parabolicObsDensity_def {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν) (τ : ℝ)
    {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ) (φ : ℝ → ℝ)
    (i : Fin m) (v : Fin (n i) → ℝ) (q : Q) :
    parabolicObsDensity P τ x₀ u φ i v q =
      ∏ k : Fin (n i), φ (v k - P.discreteOutput q τ (x₀ i) (u i) (k.1 + 1)) :=
  obsDensity_apply φ (fun q k ↦ P.discreteOutput q τ (x₀ i) (u i) (k.1 + 1)) v q

/-- Pointwise evaluation of `parabolicObsDensity`. -/
@[simp, grind =]
theorem parabolicObsDensity_apply {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν) (τ : ℝ)
    {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ) (φ : ℝ → ℝ)
    (i : Fin m) (v : Fin (n i) → ℝ) (q : Q) :
    parabolicObsDensity P τ x₀ u φ i v q =
      ∏ k : Fin (n i), φ (v k - P.discreteOutput q τ (x₀ i) (u i) (k.1 + 1)) :=
  obsDensity_apply φ (fun q k ↦ P.discreteOutput q τ (x₀ i) (u i) (k.1 + 1)) v q

/-- Galerkin-approximated subject-level observation density
$f_i^N(\mathbf{v}; \mathbf{q}) = \prod_{k=1}^{n_i} \varphi(v_k - y_{k,i}^N(\mathbf{q}))$
(`main.tex`, Eq. (13), line 343) on the approximating subspace sequence $V^N$. -/
def galerkinObsDensity {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν) (A : ApproxSubspaces V) (τ : ℝ)
    {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ) (φ : ℝ → ℝ)
    (i : Fin m) (N : ℕ) (v : Fin (n i) → ℝ) (q : Q) : ℝ :=
  obsDensity φ (fun q k ↦ P.galerkinOutput q τ (A.subspace N) (x₀ i) (u i) (k.1 + 1)) v q

/-- Definitional unfolding of `galerkinObsDensity`. -/
theorem galerkinObsDensity_def {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν) (A : ApproxSubspaces V)
    (τ : ℝ) {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ)
    (φ : ℝ → ℝ) (i : Fin m) (N : ℕ) (v : Fin (n i) → ℝ) (q : Q) :
    galerkinObsDensity P A τ x₀ u φ i N v q =
      ∏ k : Fin (n i),
        φ (v k - P.galerkinOutput q τ (A.subspace N) (x₀ i) (u i) (k.1 + 1)) :=
  obsDensity_apply φ (fun q k ↦ P.galerkinOutput q τ (A.subspace N) (x₀ i) (u i) (k.1 + 1)) v q

/-- Pointwise evaluation of `galerkinObsDensity`. -/
@[simp, grind =]
theorem galerkinObsDensity_apply {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν) (A : ApproxSubspaces V)
    (τ : ℝ) {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ)
    (φ : ℝ → ℝ) (i : Fin m) (N : ℕ) (v : Fin (n i) → ℝ) (q : Q) :
    galerkinObsDensity P A τ x₀ u φ i N v q =
      ∏ k : Fin (n i),
        φ (v k - P.galerkinOutput q τ (A.subspace N) (x₀ i) (u i) (k.1 + 1)) :=
  obsDensity_apply φ (fun q k ↦ P.galerkinOutput q τ (A.subspace N) (x₀ i) (u i) (k.1 + 1)) v q

private lemma exists_uniform_output_sub_bound {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν) [CompactSpace Q] (A : ApproxSubspaces V)
    {τ : ℝ} (hτ : 0 < τ) (x₀ : V) (u : ℕ → Fin ν → ℝ) {K : ℕ} (Y_i : Fin K → ℝ) :
    ∃ B > 0, (∀ (N : ℕ) (q : Q) (k : Fin K),
        |Y_i k - P.galerkinOutput q τ (A.subspace N) x₀ u (k.1 + 1)| ≤ B) ∧
      (∀ (q : Q) (k : Fin K), |Y_i k - P.discreteOutput q τ x₀ u (k.1 + 1)| ≤ B) := by
  classical
  have h_each : ∀ k : Fin K, ∃ B_k > 0,
      (∀ (N : ℕ) (q : Q), |Y_i k - P.galerkinOutput q τ (A.subspace N) x₀ u (k.1 + 1)| ≤ B_k) ∧
      (∀ q : Q, |Y_i k - P.discreteOutput q τ x₀ u (k.1 + 1)| ≤ B_k) := by
    intro k
    obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn
      (P.continuous_discreteOutput hτ x₀ u (k.1 + 1)).continuousOn
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp
      (P.tendstoUniformly_galerkinOutput A hτ x₀ u (Nat.succ_pos k.1)) 1 zero_lt_one)
    let N₁ : ℕ := max N₀ 1
    choose C_head hC_head using fun r : Fin N₁ ↦ isCompact_univ.exists_bound_of_continuousOn
      (P.continuous_galerkinOutput (A.subspace r.1) hτ x₀ u (k.1 + 1)).continuousOn
    let M_out : ℝ := max (max C₀ 0 + 1) ((Finset.univ : Finset (Fin N₁)).sup'
      ⟨⟨0, lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩, Finset.mem_univ _⟩ C_head)
    have hM_out : 0 < M_out := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have h0 : ∀ q : Q, |P.discreteOutput q τ x₀ u (k.1 + 1)| ≤ C₀ := fun q ↦ by
      simpa only [Real.norm_eq_abs] using hC₀ q (Set.mem_univ q)
    refine ⟨|Y_i k| + M_out, by positivity, fun N q ↦ (abs_sub _ _).trans (add_le_add le_rfl ?_),
      fun q ↦ (abs_sub _ _).trans (add_le_add le_rfl ((h0 q).trans
        ((by linarith [le_max_left C₀ 0] : C₀ ≤ max C₀ 0 + 1).trans (le_max_left _ _))))⟩
    by_cases hN : N < N₁
    · have h1 := hC_head ⟨N, hN⟩ q (Set.mem_univ q)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((Finset.le_sup' C_head (Finset.mem_univ (⟨N, hN⟩ : Fin N₁))).trans
        (le_max_right _ _))
    · have hdist : |P.galerkinOutput q τ (A.subspace N) x₀ u (k.1 + 1) -
          P.discreteOutput q τ x₀ u (k.1 + 1)| < 1 := by
        simpa only [Real.dist_eq, abs_sub_comm] using
          hN₀ N ((le_max_left N₀ 1).trans (le_of_not_gt hN)) q
      have htri := abs_sub_le (P.galerkinOutput q τ (A.subspace N) x₀ u (k.1 + 1))
        (P.discreteOutput q τ x₀ u (k.1 + 1)) 0
      simp only [sub_zero] at htri
      exact (by linarith [h0 q] : |P.galerkinOutput q τ (A.subspace N) x₀ u (k.1 + 1)| ≤
        C₀ + 1).trans
        ((by linarith [le_max_left C₀ 0] : C₀ + 1 ≤ max C₀ 0 + 1).trans (le_max_left _ _))
  choose B_k hBk_pos hBk_gal hBk_disc using h_each
  rcases isEmpty_or_nonempty (Fin K) with h_empty | h_ne
  · exact ⟨1, zero_lt_one, fun _ _ k ↦ False.elim (h_empty.false k),
      fun _ k ↦ False.elim (h_empty.false k)⟩
  · let B : ℝ := (Finset.univ : Finset (Fin K)).sup' Finset.univ_nonempty B_k
    exact ⟨B, lt_of_lt_of_le (hBk_pos h_ne.some) (Finset.le_sup' B_k (Finset.mem_univ h_ne.some)),
      fun N q k ↦ (hBk_gal k N q).trans (Finset.le_sup' B_k (Finset.mem_univ k)),
      fun q k ↦ (hBk_disc k q).trans (Finset.le_sup' B_k (Finset.mem_univ k))⟩

/-- **Section 6 Verification of Assumptions A1–A3 (`main.tex`, lines 515–537)**: on a compact
metric Borel parameter space $Q$, for any abstract parabolic system (`ParabolicFormFamily`),
Galerkin subspace sequence `A` satisfying **C1**, sampling interval $\tau > 0$, continuous error
density $\varphi : \mathbb{R} \to \mathbb{R}$, initial states $x_{0,i}$, inputs $u_i$, and
observations $Y_i \in \mathbb{R}^{n_i}$, the Galerkin and exact parabolic observation densities
satisfy `ApproxLikelihoodAssumptions` (**A1–A3**). -/
theorem parabolic_approxLikelihoodAssumptions {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (A : ApproxSubspaces V) {τ : ℝ} (hτ : 0 < τ)
    {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    ApproxLikelihoodAssumptions
      (galerkinObsDensity P A τ x₀ u φ) (parabolicObsDensity P τ x₀ u φ) Y := by
  classical
  have hf_cont : ∀ (i : Fin m) (v : Fin (n i) → ℝ),
      Continuous fun q : Q ↦ parabolicObsDensity P τ x₀ u φ i v q := fun i v ↦
    continuous_obsDensity hφ (fun k ↦ P.continuous_discreteOutput hτ (x₀ i) (u i) (k.1 + 1)) v
  have hfN_cont : ∀ (i : Fin m) (N : ℕ) (v : Fin (n i) → ℝ),
      Continuous fun q : Q ↦ galerkinObsDensity P A τ x₀ u φ i N v q := fun i N v ↦
    continuous_obsDensity hφ
      (fun k ↦ P.continuous_galerkinOutput (A.subspace N) hτ (x₀ i) (u i) (k.1 + 1)) v
  have hA1 : ∀ N : ℕ, Continuous fun μ : ProbabilityMeasure Q ↦
      approxJointLikelihood (galerkinObsDensity P A τ x₀ u φ) N μ Y := fun N ↦ by
    simp_rw [approxJointLikelihood_apply, approxSubjectLikelihood_apply]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (continuous_integral_compact (hfN_cont i N (Y i))).mul ih
  choose B _ hB_gal hB_disc using fun i : Fin m ↦
    exists_uniform_output_sub_bound P A hτ (x₀ i) (u i) (Y i)
  choose M_φ hMφ_pos hMφ_le using fun i : Fin m ↦
    show ∃ M_i > 0, ∀ t ∈ Set.Icc (-B i) (B i), |φ t| ≤ M_i from by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
      exact ⟨max C 1, by positivity, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
  have hA2 : ∀ (P_seq : ℕ → ProbabilityMeasure Q) (μ : ProbabilityMeasure Q),
      Tendsto (fun M ↦ prohorovDist (P_seq M) μ) atTop (nhds 0) →
      ∀ i : Fin m,
        Tendsto (fun p : ℕ × ℕ ↦
            approxSubjectLikelihood (galerkinObsDensity P A τ x₀ u φ i) p.1 (P_seq p.2) (Y i))
          (atTop ×ˢ atTop)
            (nhds (mixedSubjectLikelihood (parabolicObsDensity P τ x₀ u φ i) μ (Y i))) := by
    intro P_seq μ hP_lim i
    have : SecondCountableTopology Q := secondCountable_of_compact_metric_parabolic
    have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
    have h_tendsto_M : Tendsto
        (fun M ↦ mixedSubjectLikelihood (parabolicObsDensity P τ x₀ u φ i) (P_seq M) (Y i))
        atTop (nhds (mixedSubjectLikelihood (parabolicObsDensity P τ x₀ u φ i) μ (Y i))) :=
      (continuous_integral_compact (hf_cont i (Y i))).continuousAt.tendsto.comp
        (tendsto_prohorovDist_iff_tendsto.mp hP_lim)
    have h_unif_f : TendstoUniformly
        (fun N (q : Q) ↦ galerkinObsDensity P A τ x₀ u φ i N (Y i) q)
        (fun q : Q ↦ parabolicObsDensity P τ x₀ u φ i (Y i) q) atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      let K_prod : ℝ := ((n i : ℝ) * M_φ i ^ (n i - 1)) + 1
      have hKp : 0 < K_prod := by
        have h1 : 0 ≤ (n i : ℝ) * M_φ i ^ (n i - 1) :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hMφ_pos i).le _)
        linarith
      obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc (a := -B i) (b := B i)).uniformContinuousOn_of_continuous hφ.continuousOn)
        (ε / K_prod) (div_pos hε hKp)
      have hev_out : ∀ᶠ N in atTop, ∀ k : Fin (n i), ∀ q : Q,
          dist (P.discreteOutput q τ (x₀ i) (u i) (k.1 + 1))
            (P.galerkinOutput q τ (A.subspace N) (x₀ i) (u i) (k.1 + 1)) < δ := by
        have hall : ∀ᶠ N in atTop, ∀ k ∈ (Finset.univ : Finset (Fin (n i))), ∀ q : Q,
            dist (P.discreteOutput q τ (x₀ i) (u i) (k.1 + 1))
              (P.galerkinOutput q τ (A.subspace N) (x₀ i) (u i) (k.1 + 1)) < δ := by
          rw [Filter.eventually_all_finset]
          exact fun k _ ↦ Metric.tendstoUniformly_iff.mp
            (P.tendstoUniformly_galerkinOutput A hτ (x₀ i) (u i) (Nat.succ_pos k.1)) δ hδ_pos
        exact hall.mono fun N hN k q ↦ hN k (Finset.mem_univ k) q
      filter_upwards [hev_out] with N hN q
      rw [Real.dist_eq, abs_sub_comm]; simp only [galerkinObsDensity_apply,
        parabolicObsDensity_apply]
      have hprod_le := abs_prod_sub_prod_le_of_bound (Finset.univ : Finset (Fin (n i)))
        (M := M_φ i) (δ := ε / K_prod) (hMφ_pos i).le
        (fun k _ ↦ hMφ_le i _ (abs_le.mp (hB_gal i N q k)))
        (fun k _ ↦ hMφ_le i _ (abs_le.mp (hB_disc i q k)))
        (fun k _ ↦ (Real.dist_eq _ _ ▸ hδ_uc _ (abs_le.mp (hB_gal i N q k))
          _ (abs_le.mp (hB_disc i q k)) (by
            simpa only [Real.dist_eq, sub_sub_sub_cancel_left] using hN k q)).le)
      simp only [Finset.card_univ, Fintype.card_fin] at hprod_le
      calc _ ≤ (n i : ℝ) * M_φ i ^ (n i - 1) * (ε / K_prod) := hprod_le
        _ < K_prod * (ε / K_prod) :=
            mul_lt_mul_of_pos_right (by dsimp only [K_prod]; linarith) (div_pos hε hKp)
        _ = ε := mul_div_cancel₀ ε hKp.ne'
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp h_unif_f (ε / 2) (half_pos hε))
    have h_ev1 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, N₀ ≤ p.1 :=
      (eventually_ge_atTop N₀).filter_mono tendsto_fst
    have h_ev2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
        dist (mixedSubjectLikelihood (parabolicObsDensity P τ x₀ u φ i) (P_seq p.2) (Y i))
          (mixedSubjectLikelihood (parabolicObsDensity P τ x₀ u φ i) μ (Y i)) < ε / 2 :=
      (Metric.tendsto_nhds.mp h_tendsto_M (ε / 2) (half_pos hε)).filter_mono tendsto_snd
    filter_upwards [h_ev1, h_ev2] with p hp1 hp2
    have h_diff_int := abs_integral_sub_le_compact (P_seq p.2) (hfN_cont i p.1 (Y i))
      (hf_cont i (Y i)) fun q ↦ by rw [abs_sub_comm, ← Real.dist_eq]; exact (hN₀ p.1 hp1 q).le
    rw [Real.dist_eq] at hp2 ⊢
    exact (abs_sub_le _
      (mixedSubjectLikelihood (parabolicObsDensity P τ x₀ u φ i) (P_seq p.2) (Y i)) _).trans_lt
      ((add_lt_add_of_le_of_lt h_diff_int hp2).trans_eq (add_halves ε))
  have hA3 : ∃ C : ℝ, ∀ (N : ℕ) (μ : ProbabilityMeasure Q) (i : Fin m),
      |approxSubjectLikelihood (galerkinObsDensity P A τ x₀ u φ i) N μ (Y i)| ≤ C ∧
        |mixedSubjectLikelihood (parabolicObsDensity P τ x₀ u φ i) μ (Y i)| ≤ C := by
    rcases isEmpty_or_nonempty (Fin m) with hm_empty | _
    · exact ⟨1, fun _ _ i ↦ False.elim (hm_empty.false i)⟩
    · refine ⟨(Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty (fun i ↦ M_φ i ^ (n i)),
        fun N μ i ↦ ⟨abs_integral_le_compact μ (hfN_cont i N (Y i)) fun q ↦ ?_,
          abs_integral_le_compact μ (hf_cont i (Y i)) fun q ↦ ?_⟩⟩
      · simp only [galerkinObsDensity_apply, Finset.abs_prod]
        exact ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun k _ ↦ hMφ_le i _ (abs_le.mp (hB_gal i N q k))).trans_eq (by simp)).trans
          (Finset.le_sup' (fun j : Fin m ↦ M_φ j ^ (n j)) (Finset.mem_univ i))
      · simp only [parabolicObsDensity_apply, Finset.abs_prod]
        exact ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun k _ ↦ hMφ_le i _ (abs_le.mp (hB_disc i q k))).trans_eq (by simp)).trans
          (Finset.le_sup' (fun j : Fin m ↦ M_φ j ^ (n j)) (Finset.mem_univ i))
  exact ⟨hA1, hA2, hA3⟩

/-- **Section 4 Theorem 1 Instantiation for Abstract Parabolic Systems (`main.tex`, lines 355–363
and 515–537)**: on a compact nonempty metric Borel parameter space $Q$, for any abstract parabolic
system (`ParabolicFormFamily`), sampling interval $\tau > 0$, initial states $x_{0,i}$, inputs
$u_i$, and continuous error density $\varphi : \mathbb{R} \to \mathbb{R}$, there exists a
measurable nonparametric maximum likelihood estimator
$\hat{P}_{\mathbf{n}, m} : (\prod_{i=1}^m \mathbb{R}^{n_i}) \to \mathcal{P}(Q)$ maximizing
the parabolic mixed-effects likelihood $\mathcal{L}_{\mathbf{n}, m}(\cdot; \hat{\mathbf{y}})$
for every realization $\hat{\mathbf{y}}$. -/
theorem parabolic_exists_measurable_mle {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q]
    {τ : ℝ} (hτ : 0 < τ) {m : ℕ} {n : Fin m → ℕ}
    (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ P_hat : (∀ i : Fin m, Fin (n i) → ℝ) → ProbabilityMeasure Q,
      Measurable P_hat ∧
      ∀ Y : ∀ i : Fin m, Fin (n i) → ℝ,
        IsGlobalMLE (parabolicObsDensity P τ x₀ u φ) Y (P_hat Y) ∧
          mixedJointLikelihood (parabolicObsDensity P τ x₀ u φ) (P_hat Y) Y =
            sSup (Set.range fun μ : ProbabilityMeasure Q ↦
              mixedJointLikelihood (parabolicObsDensity P τ x₀ u φ) μ Y) := by
  refine exists_measurable_mle (parabolicObsDensity P τ x₀ u φ) (fun i v ↦
    continuous_integral_compact (continuous_obsDensity hφ
      (fun k ↦ P.continuous_discreteOutput hτ (x₀ i) (u i) (k.1 + 1)) v)) (fun i _ ↦ ?_)
  have : SecondCountableTopology Q := secondCountable_of_compact_metric_parabolic
  have h_joint : Continuous fun p : (Fin (n i) → ℝ) × Q ↦
      parabolicObsDensity P τ x₀ u φ i p.1 p.2 := by
    simp only [parabolicObsDensity_apply]
    induction (Finset.univ : Finset (Fin (n i))) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp only [Finset.prod_insert hk]
      exact (hφ.comp (((continuous_apply k).comp continuous_fst).sub
        ((P.continuous_discreteOutput hτ (x₀ i) (u i) (k.1 + 1)).comp continuous_snd))).mul ih
  exact h_joint.stronglyMeasurable.integral_prod_right.measurable

/-- **Section 5 Theorem 3 Instantiation for Abstract Parabolic Systems (`main.tex`, lines
399–424 and 515–537)**: on a compact metric Borel parameter space $Q$, for any abstract parabolic
system (`ParabolicFormFamily`), Galerkin subspace sequence `A` satisfying **C1**, sampling
interval $\tau > 0$, continuous error density $\varphi : \mathbb{R} \to \mathbb{R}$, dense
parameter node sequence `q_seq : ℕ → Q`, and observations $Y$:
1. For every Galerkin level $N$ and node count $M \ge 1$, there exists a finite-dimensional
   Dirac-mixture maximizer $\hat{P}_{\mathbf{n}, m, M}^N \in \mathcal{P}_M(Q)$;
2. Any sequence of maximizers $\hat{P}_r$ along $N_r \to \infty$, $M_r \to \infty$ admits a
   subsequence converging in the Lévy–Prokhorov metric to a global nonparametric maximum
   likelihood estimator $P^* \in \mathcal{P}(Q)$ of the infinite-dimensional parabolic system. -/
theorem parabolic_exists_approx_mle_and_convergence {Q : Type*} [MetricSpace Q]
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : GelfandTriple V H} {ν : ℕ}
    (P : ParabolicFormFamily Q V H G ν)
    [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (A : ApproxSubspaces V) {τ : ℝ} (hτ : 0 < τ)
    {m : ℕ} {n : Fin m → ℕ} (x₀ : Fin m → V) (u : Fin m → ℕ → Fin ν → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    (∀ (N : ℕ) {M : ℕ} (_hM : 0 < M) (nodes : Fin M → Q),
      ∃ P_hat : ProbabilityMeasure Q,
        IsApproxMLE (galerkinObsDensity P A τ x₀ u φ) N (diracMixtureSet nodes) Y P_hat) ∧
    (∀ {q_seq : ℕ → Q} (_hq_dense : DenseRange q_seq)
      {N_seq M_seq : ℕ → ℕ}
      (_hN_tendsto : Tendsto N_seq atTop atTop)
      (_hM_tendsto : Tendsto M_seq atTop atTop)
      (_hM_pos : ∀ r : ℕ, 0 < M_seq r)
      {P_hat : ℕ → ProbabilityMeasure Q}
      (_hP_hat : ∀ r : ℕ, IsApproxMLE (galerkinObsDensity P A τ x₀ u φ)
        (N_seq r) (prefixDiracMixtures q_seq (M_seq r)) Y (P_hat r)),
      ∃ (P_star : ProbabilityMeasure Q) (ψ : ℕ → ℕ),
        StrictMono ψ ∧
        IsGlobalMLE (parabolicObsDensity P τ x₀ u φ) Y P_star ∧
        Tendsto (fun j ↦ prohorovDist (P_hat (ψ j)) P_star) atTop (nhds 0)) := by
  have hA := parabolic_approxLikelihoodAssumptions P A hτ x₀ u hφ Y
  exact ⟨fun N {_M} hM nodes ↦ exists_approx_mle hA N hM nodes,
    fun {_q_seq} hq_dense {_N_seq _M_seq} hN hM hM_pos {_P_hat} hP_hat ↦
      exists_subseq_tendsto_mle hA hq_dense hN hM hM_pos hP_hat⟩

end ParabolicLikelihoodVerification

end Papers.arxiv_2304_12327

end
