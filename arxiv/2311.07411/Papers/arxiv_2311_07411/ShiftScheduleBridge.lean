module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.CumulantSchedule
public import Papers.arxiv_2311_07411.ExponentialBound

/-!
# Global PL Superlevel Event, Spectral Threshold, and `-1 < t₀` Shift Bridge

This module provides the global uniform Polyak–Łojasiewicz event infrastructure and Step 0
shift bridge needed for Theorem 1 (`lem:cumulant:LMGF`, `mainVDec9.tex`, lines 460–587) of
Jongeneel, Kuhn, and Li (`arXiv:2311.07411v3`), under standard Lean axioms:

1. **Global PL event API (`plGlobalEvent`)**: measurability and containment inside prefix events.
2. **Hessian spectral threshold (`one_lt_eta_mul_rowCenterHessianEigenvalues_of_prob_pos`)**:
   positive probability of `plGlobalEvent` together with `exp_rowCentered_ball_tail_bound` forces
   $\mu \le \mu(\theta^\star_\tau) \le \rho_i$, hence $1 < \eta \rho_i$ on `rowCenterSubmodule`.
3. **Shift bridge for `-1 < t₀`**: extends the uniform Step 0 dual-vector norm bounds and
   Bajovic et al. (2023) Lemma C.3 Riemann-sum limit from $t_0 \ge 0$ to all $t_0 > -1$.

## Main declarations

- `Papers.arxiv_2311_07411.plGlobalEvent`,
  `Papers.arxiv_2311_07411.measurableSet_plGlobalEvent`.
- `Papers.arxiv_2311_07411.softmaxPlConst_le_rowCenterHessianEigenvalues`,
  `Papers.arxiv_2311_07411.softmaxPlConst_le_at_softmaxOptLogits_of_prob_pos`,
  `Papers.arxiv_2311_07411.one_lt_eta_mul_rowCenterHessianEigenvalues_of_prob_pos`.
- `Papers.arxiv_2311_07411.norm_hessStepDualVec_unif_le`,
  `Papers.arxiv_2311_07411.spgStepSize_mul_norm_hessStepDualVec_succ_unif_le`,
  `Papers.arxiv_2311_07411.tendsto_riemannSum_condLMGF_eq_integral_of_neg_one_lt`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorem 1 (`\label{lem:cumulant:LMGF}`,
  lines 460–587), Step 0 and Lemma C.3 bridge.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Global Uniform PL Event API and Spectral Floor -/

section PLGlobalAndSpectrum

/-- Global uniform Polyak–Łojasiewicz superlevel event
`E_μ = {ω | ∀ n : ℕ, μ ≤ softmaxPlConst ... (spgIterate ... n ω)}`. -/
def plGlobalEvent {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) : Set Ω :=
  {ω | ∀ n : ℕ, μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
    (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)}

lemma plGlobalEvent_def {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) :
    plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ =
      {ω | ∀ n : ℕ, μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)} := by rfl

@[simp, grind =]
lemma mem_plGlobalEvent_iff {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {c : S → A → ℝ} {γ τ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {hτ : 0 < τ} {ρ : PMF S} {ηSeq : ℕ → ℝ}
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {μ : ℝ} {ω : Ω} :
    ω ∈ plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ ↔
      ∀ n : ℕ, μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω) := by rfl

theorem measurableSet_plGlobalEvent {S A Ω : Type*} [MeasurableSpace Ω]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    (hθ₁ : Measurable θ₁) (hZ : ∀ n : ℕ, Measurable (Z n)) (μ : ℝ) :
    MeasurableSet (plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ) := by
  have heq : plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ =
      ⋂ n : ℕ, {ω | μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)} := by
    ext ω; simp [plGlobalEvent_def]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const
    ((continuous_softmaxPlConst P c hγ₀ hγ₁ hτ ρ).measurable.comp
      (measurable_spgIterate P c τ hγ₀ hγ₁ ρ ηSeq hθ₁ hZ n))

private lemma ciInf_eq_univ_inf' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (⨅ i : ι, f i) = Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact le_antisymm (by rw [hi₀]; exact ciInf_le (Set.finite_range f).bddBelow i₀)
    (le_ciInf fun i ↦ Finset.inf'_le f (Finset.mem_univ i))

private lemma finrank_rowCenterSubmodule_eq_zero_of_card_le_one {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] (hA : Fintype.card A ≤ 1) :
    Module.finrank ℝ (rowCenterSubmodule S A) = 0 := by
  have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hA
  have hbot : rowCenterSubmodule S A = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [mem_rowCenterSubmodule_iff] at hv
    ext ⟨s, a⟩
    have hsum := sum_rowCenterLogits_eq_zero v s
    rw [hv, show (Finset.univ : Finset A) = {a} from by ext b; simp [Subsingleton.elim b a],
      Finset.sum_singleton] at hsum
    exact hsum
  simp [hbot]

/-- At `softmaxOptLogits`, whenever `2 ≤ card A`, `softmaxPlConst` bounds every row-centered
Hessian eigenvalue from below. -/
theorem softmaxPlConst_le_rowCenterHessianEigenvalues
    {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hA : 2 ≤ Fintype.card A) (ρ : PMF S)
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ (softmaxOptLogits P c hγ₀ hγ₁ hτ) ≤
      rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := by
  have hle := softmaxPlConst_softmaxOptLogits_le P c hγ₀ hγ₁ hτ hA ρ
  rw [← ciInf_eq_univ_inf', ← ciInf_eq_univ_inf'] at hle
  let v : EuclideanSpace ℝ (S × A) :=
    (rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A)
  have hcoerc := le_inner_softmaxOptHessian_of_rowCenterLogits_eq P c hγ₀ hγ₁ hτ ρ
    (rowCenterLogits_rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i)
  rw [norm_rowCenterHessianEigenBasis, one_pow, mul_one,
    softmaxOptHessian_rowCenterHessianEigenBasis, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_rowCenterHessianEigenBasis, one_pow, mul_one] at hcoerc
  exact hle.trans hcoerc

/-- Positive probability of `plGlobalEvent ... μ` (`0 < μ`) with
`exp_rowCentered_ball_tail_bound` forces `μ ≤ softmaxPlConst ... (softmaxOptLogits ...)`. -/
theorem softmaxPlConst_le_at_softmaxOptLogits_of_prob_pos
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ K c_QG : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤ K)
    (hK_unif : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      (2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤ K)
    (hc_QG_pos : 0 < c_QG)
    (hc_QG : ∀ θ : EuclideanSpace ℝ (S × A), μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ →
      c_QG * ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 ≤
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ)) :
    μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ (softmaxOptLogits P c hγ₀ hγ₁ hτ) := by
  let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
  let ηSeq := spgStepSize η t₀
  let θSeq := spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z
  have hK_pos : 0 < K := by
    have hσ := hSG.pos_sigma
    have : 0 < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (by positivity) hK_B₀
  have hex_near : ∀ δ > 0, ∃ θ : EuclideanSpace ℝ (S × A),
      ‖θ - θ₀‖ < δ ∧ μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ := by
    intro δ hδ
    have htend : Tendsto (fun n : ℕ ↦
        Real.exp (1 - ((n : ℝ) + 1 + t₀) * c_QG * δ ^ 2 / K)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hrate : 0 < c_QG * δ ^ 2 / K := by positivity
      have harg : (fun n : ℕ ↦ 1 - ((n : ℝ) + 1 + t₀) * c_QG * δ ^ 2 / K) =
          fun n : ℕ ↦ 1 + -((c_QG * δ ^ 2 / K) * ((n : ℝ) + (1 + t₀))) := by
        ext n; ring
      rw [harg]
      exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hrate (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hE_pos)).exists
    have htail := (measureReal_mono (Set.inter_subset_inter_left _
      (plGlobalEvent_subset_plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n))
      (measure_ne_top prob _)).trans (exp_rowCentered_ball_tail_bound P c hγ₀ hγ₁ hτ ρ hWarm hZM
        hSG hL₁ hLip hη ht₀_pl hK_B₀ hK_init hK_unif hc_QG_pos hc_QG n hδ.le)
    change prob.real (E_μ ∩ {ω | δ ≤ ‖rowCenterLogits (θSeq n ω) - θ₀‖}) ≤ _ at htail
    have hlt_E : prob.real (E_μ ∩ {ω | δ ≤ ‖rowCenterLogits (θSeq n ω) - θ₀‖}) <
        prob.real E_μ := htail.trans_lt hn
    have hnot_sub : ¬ (E_μ ⊆ E_μ ∩ {ω | δ ≤ ‖rowCenterLogits (θSeq n ω) - θ₀‖}) := fun hs ↦
      hlt_E.not_ge (measureReal_mono hs (measure_ne_top prob _))
    rw [Set.not_subset] at hnot_sub
    obtain ⟨ω, hωE, hωn⟩ := hnot_sub
    have hnorm : ‖rowCenterLogits (θSeq n ω) - θ₀‖ < δ := by
      by_contra hge; exact hωn ⟨hωE, not_lt.mp hge⟩
    refine ⟨rowCenterLogits (θSeq n ω), hnorm, ?_⟩
    rw [softmaxPlConst_rowCenterLogits]
    exact mem_plGlobalEvent_iff.mp hωE n
  have hcont := (continuous_softmaxPlConst P c hγ₀ hγ₁ hτ ρ).continuousAt (x := θ₀)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨θ, hθδ, hθμ⟩ := hex_near δ hδ
  have hdist := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hθδ)
  rw [Real.dist_eq] at hdist
  dsimp only [θ₀] at hdist
  linarith [(abs_lt.mp hdist).2, hθμ]

/-- Under `ht₀_pl` and `0 < prob.real (plGlobalEvent ... μ)`, every row-centered eigenvalue
`ρ_i` of `softmaxOptHessian` satisfies `1 < η * ρ_i`. -/
theorem one_lt_eta_mul_rowCenterHessianEigenvalues_of_prob_pos
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ K c_QG : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤ K)
    (hK_unif : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      (2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤ K)
    (hc_QG_pos : 0 < c_QG)
    (hc_QG : ∀ θ : EuclideanSpace ℝ (S × A), μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ →
      c_QG * ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 ≤
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ)) :
    ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 < η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := by
  rcases le_or_gt 2 (Fintype.card A) with hA | hA1
  · have hμ_opt := softmaxPlConst_le_at_softmaxOptLogits_of_prob_pos P c hγ₀ hγ₁ hτ ρ hWarm
      hZM hSG hL₁ hLip hη ht₀_pl hK_B₀ hK_init hK_unif hc_QG_pos hc_QG hE_pos
    have hσ := hSG.pos_sigma
    have hd : 0 < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hCM_pos : 0 < (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 := by positivity
    have h1_lt : 1 < μ * η := by linarith [ht₀_pl.1, div_pos (sq_pos_of_pos hσ) hCM_pos]
    intro i
    have hi := hμ_opt.trans (softmaxPlConst_le_rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ hA ρ i)
    exact lt_of_lt_of_le (mul_comm μ η ▸ h1_lt) (mul_le_mul_of_nonneg_left hi hη.le)
  · have h0 := finrank_rowCenterSubmodule_eq_zero_of_card_le_one (S := S) (A := A) (by omega)
    intro i; rw [h0] at i; exact Fin.elim0 i

end PLGlobalAndSpectrum

/-! ### 2. Shift Bridge for `-1 < t₀` Dual-Vector Bounds and Riemann-Sum Limit -/

section ShiftBridge
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

private lemma spgStepSize_shift_one (η t₀ : ℝ) (k : ℕ) :
    spgStepSize η t₀ (k + 1) = spgStepSize η (t₀ + 1) k := by
  simp only [spgStepSize_apply]; push_cast; ring

private lemma hessStepDualVec_shift_one (η t₀ : ℝ) {t n : ℕ} (ht : 2 ≤ t) (hn1 : 1 ≤ n)
    (lam : EuclideanSpace ℝ (S × A)) :
    hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam =
      ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) •
        hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) (t - 1) (n - 1) lam := by
  by_cases hnt : n ≤ t
  · have hnt' : n - 1 ≤ t - 1 := by omega
    rw [hessStepDualVec_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ η t₀ hnt lam,
      hessStepDualVec_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) hnt' lam, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    have hprod : ∏ k ∈ Finset.Ico n t,
          (1 - rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i * spgStepSize η t₀ k) =
        ∏ j ∈ Finset.Ico (n - 1) (t - 1),
          (1 - rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i *
            spgStepSize η (t₀ + 1) j) := by
      have hico := Finset.prod_Ico_add'
        (fun k : ℕ ↦ 1 - rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i * spgStepSize η t₀ k)
        (n - 1) (t - 1) 1
      rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel (by omega : 1 ≤ t)] at hico
      rw [← hico]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [spgStepSize_shift_one]
    have ht1_ne : ((t - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ t - 1 := by omega
      exact (Nat.cast_pos.mpr this).ne'
    have hmul_comm : ∀ x y : ℝ, x * y = y * x := mul_comm
    congr 1
    calc ((t : ℝ) * ∏ k ∈ Finset.Ico n t,
            (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) *
          ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A))⟫_ℝ
        = ((t : ℝ) * ∏ k ∈ Finset.Ico n t,
            (1 - rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i * spgStepSize η t₀ k)) *
          ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A))⟫_ℝ := by
            simp_rw [hmul_comm (spgStepSize η t₀ _) _]
      _ = ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * ((((t - 1 : ℕ) : ℝ) *
            ∏ j ∈ Finset.Ico (n - 1) (t - 1),
              (1 - rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i *
                spgStepSize η (t₀ + 1) j)) *
            ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
              EuclideanSpace ℝ (S × A))⟫_ℝ) := by
            rw [hprod, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ht1_ne]
      _ = ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * ((((t - 1 : ℕ) : ℝ) *
            ∏ j ∈ Finset.Ico (n - 1) (t - 1),
              (1 - spgStepSize η (t₀ + 1) j *
                rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) *
            ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
              EuclideanSpace ℝ (S × A))⟫_ℝ) := by
            simp_rw [hmul_comm (rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) _]
  · have hgt : t < n := not_le.mp hnt
    have hgt' : t - 1 < n - 1 := by omega
    rw [hessStepDualVec_of_gt P c hγ₀ hγ₁ hτ ρ η t₀ hgt,
      hessStepDualVec_of_gt P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) hgt', smul_zero]

private lemma norm_sub_spgStepSize_mul_hessian_le {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀_le : η₀ ≤ (L₁ : ℝ)⁻¹) (hL₁ : (0 : ℝ) < L₁)
    (v : EuclideanSpace ℝ (S × A)) (hv : rowCenterLogits v = v) :
    ‖v - η₀ • softmaxOptHessian P c hγ₀ hγ₁ hτ ρ v‖ ≤ ‖v‖ := by
  let b := rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ
  let u₀ : rowCenterSubmodule S A := ⟨v, mem_rowCenterSubmodule_iff.mpr hv⟩
  have hrep : ∑ i, ⟪v, (b i : EuclideanSpace ℝ (S × A))⟫_ℝ • (b i : EuclideanSpace ℝ (S × A)) =
      v := by
    simpa [hv] using (rowCenterLogits_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ v).symm
  have hnorm_v : ‖v‖ ^ 2 = ∑ i, ⟪v, (b i : EuclideanSpace ℝ (S × A))⟫_ℝ ^ 2 := by
    simpa [hv] using norm_sq_rowCenterLogits_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ v
  have hdiff : v - η₀ • softmaxOptHessian P c hγ₀ hγ₁ hτ ρ v = ∑ i,
      ((1 - η₀ * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) *
        ⟪v, (b i : EuclideanSpace ℝ (S × A))⟫_ℝ) • (b i : EuclideanSpace ℝ (S × A)) := by
    conv_lhs => rw [← hrep]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_smul, softmaxOptHessian_rowCenterHessianEigenBasis, smul_smul, ← sub_smul]
    congr 1; ring
  have hnorm_sq : ‖v - η₀ • softmaxOptHessian P c hγ₀ hγ₁ hτ ρ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hdiff, norm_sq_sum_smul_rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ, hnorm_v]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heig_nn := rowCenterHessianEigenvalues_nonneg P c hγ₀ hγ₁ hτ ρ i
    have heig_le := rowCenterHessianEigenvalues_le_lipschitz P c hγ₀ hγ₁ hτ ρ hL i
    have hmul_le : η₀ * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i ≤ 1 :=
      (mul_le_mul hη₀_le heig_le heig_nn (inv_nonneg.mpr hL₁.le)).trans_eq
        (inv_mul_cancel₀ hL₁.ne')
    have hfac : |1 - η₀ * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [mul_nonneg hη₀ heig_nn], by linarith [mul_nonneg hη₀ heig_nn]⟩
    have hfac_sq : (1 - η₀ * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hfac 2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hfac_sq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

/-- Sharp dual-vector norm growth bound for `1 ≤ n`, valid for all `t₀ > -1` and `t ≥ 2`:
`‖ζ_n‖ ≤ 2 * (n + 1 + t₀ + 1) * ‖P₀ lam‖`. -/
theorem norm_hessStepDualVec_unif_of_one_le {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : -1 < t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (lam : EuclideanSpace ℝ (S × A)) :
    ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam‖ ≤
      2 * ((n : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖ := by
  have ht₀' : 0 ≤ t₀ + 1 := by linarith
  have hη₀' : spgStepSize η (t₀ + 1) 0 ≤ (L₁ : ℝ)⁻¹ := by
    refine le_trans ?_ hη₀
    simp only [spgStepSize_apply]
    exact div_le_div_of_nonneg_left hη.le (by linarith) (by linarith)
  have ht_ratio : (t : ℝ) / ((t - 1 : ℕ) : ℝ) ≤ 2 := by
    have ht1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
    have hteq : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
      have : t - 1 + 1 = t := by omega
      exact_mod_cast this.symm
    rw [div_le_iff₀ (by linarith), hteq]; linarith
  have h1 := norm_hessStepDualVec_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀' hη₀' hη_eig (t - 1) (n - 1) lam
  have hshift := hessStepDualVec_shift_one P c hγ₀ hγ₁ hτ ρ η t₀ ht hn lam
  rw [hshift, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 + (t₀ + 1) + 1 = (n : ℝ) + 1 + t₀ + 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hcast] at h1
  calc ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) *
        ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) (t - 1) (n - 1) lam‖
      ≤ 2 * (((n : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖) :=
        mul_le_mul ht_ratio h1 (norm_nonneg _) zero_le_two
    _ = 2 * ((n : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖ := by ring

/-- Uniform dual-vector norm growth bound valid for all `n : ℕ`, `t₀ > -1`, and `t ≥ 2`:
`‖ζ_n‖ ≤ 4 * (n + 1 + t₀ + 1) * ‖P₀ lam‖`. -/
theorem norm_hessStepDualVec_unif_le {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : -1 < t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    {t : ℕ} (ht : 2 ≤ t) (n : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam‖ ≤
      4 * ((n : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzeta1 := norm_hessStepDualVec_unif_of_one_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀ hη_eig
      ht le_rfl lam
    rw [Nat.cast_one] at hzeta1
    have hstep0 : 0 ≤ spgStepSize η t₀ 0 := by
      rw [spgStepSize_apply]; exact div_nonneg hη.le (by linarith)
    have h0_le_1 : ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 0 lam‖ ≤
        ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 1 lam‖ := by
      rw [hessStepDualVec_eq_sub_hessian_succ P c hγ₀ hγ₁ hτ ρ η t₀ (by omega : 0 < t) lam]
      exact norm_sub_spgStepSize_mul_hessian_le P c hγ₀ hγ₁ hτ ρ hL hstep0 hη₀ hL₁ _
        (rowCenterLogits_hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 1 lam)
    refine h0_le_1.trans (hzeta1.trans ?_)
    have hnn : 0 ≤ ‖rowCenterLogits lam‖ := norm_nonneg _
    have hcoef : 2 * ((1 : ℝ) + 1 + t₀ + 1) ≤ 4 * ((0 : ℝ) + 1 + t₀ + 1) := by linarith
    calc 2 * ((1 : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖
        ≤ (4 * ((0 : ℝ) + 1 + t₀ + 1)) * ‖rowCenterLogits lam‖ :=
          mul_le_mul_of_nonneg_right hcoef hnn
      _ = 4 * (((0 : ℕ) : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖ := by
          rw [Nat.cast_zero]
  · have h1 := norm_hessStepDualVec_unif_of_one_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀ hη_eig
      ht hn lam
    have hnn : 0 ≤ ((n : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖ := by
      have : 0 ≤ (n : ℝ) + 1 + t₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_nonneg this (norm_nonneg _)
    nlinarith

/-- Uniform step-scaled dual-vector norm bound valid for all `t₀ > -1`, `t ≥ 2`, `n < t`. -/
theorem spgStepSize_mul_norm_hessStepDualVec_succ_unif_le {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : -1 < t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    {t : ℕ} (ht : 2 ≤ t) (n : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    spgStepSize η t₀ n * ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam‖ ≤
      4 * η * ‖rowCenterLogits lam‖ := by
  have hbd := norm_hessStepDualVec_unif_of_one_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀ hη_eig ht
    (Nat.succ_pos n) lam
  have hden : 0 < (n : ℝ) + 1 + t₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hspg_nn : 0 ≤ spgStepSize η t₀ n := by
    rw [spgStepSize_apply]; exact div_nonneg hη.le hden.le
  have hratio : spgStepSize η t₀ n * (((n + 1 : ℕ) : ℝ) + 1 + t₀ + 1) ≤ 2 * η := by
    rw [spgStepSize_apply, div_mul_eq_mul_div, div_le_iff₀ hden]
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc spgStepSize η t₀ n * ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam‖
      ≤ spgStepSize η t₀ n *
          (2 * (((n + 1 : ℕ) : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖) :=
        mul_le_mul_of_nonneg_left hbd hspg_nn
    _ = 2 * (spgStepSize η t₀ n * (((n + 1 : ℕ) : ℝ) + 1 + t₀ + 1)) * ‖rowCenterLogits lam‖ := by
        ring
    _ ≤ 2 * (2 * η) * ‖rowCenterLogits lam‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio zero_le_two) (norm_nonneg _)
    _ = 4 * η * ‖rowCenterLogits lam‖ := by ring

/-- Bajovic et al. (2023) Lemma C.3 Riemann-sum to integral limit valid for all `t₀ > -1`. -/
theorem tendsto_riemannSum_condLMGF_eq_integral_of_neg_one_lt
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : -1 < t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam θStar : EuclideanSpace ℝ (S × A)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ n ∈ Finset.range t,
        condLMGF κ
          (spgStepSize η t₀ n • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam) θStar)
      atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar)) := by
  have ht₀' : 0 ≤ t₀ + 1 := by linarith
  have hη₀' : spgStepSize η (t₀ + 1) 0 ≤ (L₁ : ℝ)⁻¹ := by
    refine le_trans ?_ hη₀
    simp only [spgStepSize_apply]
    exact div_le_div_of_nonneg_left hη.le (by linarith) (by linarith)
  have hbase := tendsto_riemannSum_condLMGF_eq_integral P c hγ₀ hγ₁ hτ ρ hSG hL hL₁ hη ht₀' hη₀'
    hη_eig lam θStar
  let S₀ : ℕ → ℝ := fun t ↦ (t : ℝ)⁻¹ * ∑ n ∈ Finset.range t,
    condLMGF κ (spgStepSize η (t₀ + 1) n •
      hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) t (n + 1) lam) θStar
  have hbase_shift : Tendsto (fun t : ℕ ↦ S₀ (t - 1)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar)) :=
    hbase.comp (tendsto_sub_atTop_nat 1)
  have hratio_lim : Tendsto (fun t : ℕ ↦ ((t - 1 : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ t : ℕ in atTop, ((t - 1 : ℕ) : ℝ) / (t : ℝ) = 1 - (t : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [Nat.cast_sub ht, Nat.cast_one]
      have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
      field_simp [ht0]
    exact Tendsto.congr' (EventuallyEq.symm heq)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_nhds_zero_nat)
  have hterm0 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ *
      condLMGF κ (spgStepSize η t₀ 0 • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 1 lam) θStar)
      atTop (𝓝 0) := by
    let B : ℝ := 4 * η * ‖rowCenterLogits lam‖
    have hB₀ : 0 ≤ B := by positivity
    obtain ⟨vMax, _, hvMax⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (S × A)) B).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self hB₀⟩ ((continuous_condLMGF_left hSG θStar).norm.continuousOn)
    let M : ℝ := ‖condLMGF κ vMax θStar‖
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const M)
    filter_upwards [eventually_ge_atTop 2] with t ht
    have hspg0 : 0 ≤ spgStepSize η t₀ 0 := by
      rw [spgStepSize_apply]; exact div_nonneg hη.le (by linarith)
    have hnorm_v : ‖spgStepSize η t₀ 0 • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 1 lam‖ ≤ B := by
      rw [norm_smul, Real.norm_of_nonneg hspg0]
      exact spgStepSize_mul_norm_hessStepDualVec_succ_unif_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀
        hη_eig ht 0 lam
    have hbd : |condLMGF κ (spgStepSize η t₀ 0 • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 1 lam)
        θStar| ≤ M := hvMax (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_v)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t))]
    exact mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg t))
  let B' : ℝ := 4 * η * ‖rowCenterLogits lam‖
  have hB' : 0 ≤ B' := by positivity
  have huc :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (S × A)) B').uniformContinuousOn_of_continuous
      (continuous_condLMGF_left hSG θStar).continuousOn
  have hdiff_lim : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ m ∈ Finset.range (t - 1),
      (condLMGF κ (spgStepSize η t₀ (m + 1) •
          hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (m + 2) lam) θStar -
        condLMGF κ (spgStepSize η (t₀ + 1) m •
          hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) (t - 1) (m + 1) lam) θStar))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    have hratio1 : Tendsto (fun t : ℕ ↦ |(t : ℝ) / ((t - 1 : ℕ) : ℝ) - 1|) atTop (𝓝 0) := by
      have heq : ∀ᶠ t : ℕ in atTop, |(t : ℝ) / ((t - 1 : ℕ) : ℝ) - 1| =
          (((t - 1 : ℕ) : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 2] with t ht
        have hpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
        have hteq : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
          have : t - 1 + 1 = t := by omega
          exact_mod_cast this.symm
        rw [hteq, show (((t - 1 : ℕ) : ℝ) + 1) / ((t - 1 : ℕ) : ℝ) - 1 =
          (((t - 1 : ℕ) : ℝ))⁻¹ by field_simp [hpos.ne']; ring, abs_of_pos (inv_pos.mpr hpos)]
      exact Tendsto.congr' (EventuallyEq.symm heq)
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop).comp (tendsto_sub_atTop_nat 1)))
    have hmul_lim : Tendsto (fun t : ℕ ↦
        |(t : ℝ) / ((t - 1 : ℕ) : ℝ) - 1| * (2 * η * ‖rowCenterLogits lam‖ + 1)) atTop (𝓝 0) := by
      simpa using hratio1.mul_const (2 * η * ‖rowCenterLogits lam‖ + 1)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hmul_lim) δ hδ
    refine ⟨max 2 N₁, fun t ht ↦ ?_⟩
    have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have htN₁ : N₁ ≤ t := le_trans (le_max_right _ _) ht
    have hN1_bd := hN₁ t htN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))] at hN1_bd
    have htr_le : (t : ℝ) / ((t - 1 : ℕ) : ℝ) ≤ 2 := by
      have ht1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      have hteq : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
        have : t - 1 + 1 = t := by omega
        exact_mod_cast this.symm
      rw [div_le_iff₀ (by linarith), hteq]; linarith
    have hterm_le : ∀ m ∈ Finset.range (t - 1),
        |condLMGF κ (spgStepSize η t₀ (m + 1) •
            hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (m + 2) lam) θStar -
          condLMGF κ (spgStepSize η (t₀ + 1) m •
            hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) (t - 1) (m + 1) lam) θStar| <
          ε / 2 := fun m hm ↦ by
      let v : EuclideanSpace ℝ (S × A) := spgStepSize η (t₀ + 1) m •
        hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) (t - 1) (m + 1) lam
      let u : EuclideanSpace ℝ (S × A) := spgStepSize η t₀ (m + 1) •
        hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (m + 2) lam
      have hu_eq : u = ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) • v := by
        dsimp only [u, v]
        rw [spgStepSize_shift_one, hessStepDualVec_shift_one P c hγ₀ hγ₁ hτ ρ η t₀ ht2 (by omega),
          show m + 2 - 1 = m + 1 from by omega, smul_smul, smul_smul, mul_comm]
      have hv_norm : ‖v‖ ≤ 2 * η * ‖rowCenterLogits lam‖ := by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (spgStepSize_pos hη ht₀' m).le]
        exact spgStepSize_mul_norm_hessStepDualVec_succ_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀' hη₀'
          hη_eig (Finset.mem_range.mp hm) lam
      have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (S × A)) B' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hv_norm.trans (by
          dsimp only [B']
          linarith [mul_nonneg hη.le (norm_nonneg (rowCenterLogits lam))])
      have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (S × A)) B' := by
        rw [Metric.mem_closedBall, dist_zero_right, hu_eq, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        calc ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * ‖v‖ ≤ 2 * (2 * η * ‖rowCenterLogits lam‖) :=
              mul_le_mul htr_le hv_norm (norm_nonneg v) zero_le_two
          _ = B' := by dsimp only [B']; ring
      have hdist_uv : dist u v < δ := by
        rw [dist_eq_norm, hu_eq, show ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) • v - v =
            ((t : ℝ) / ((t - 1 : ℕ) : ℝ) - 1) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
        calc |(t : ℝ) / ((t - 1 : ℕ) : ℝ) - 1| * ‖v‖
            ≤ |(t : ℝ) / ((t - 1 : ℕ) : ℝ) - 1| * (2 * η * ‖rowCenterLogits lam‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < δ := hN1_bd
      simpa [Real.dist_eq, u, v] using hucδ u hu_mem v hv_mem hdist_uv
    have ht0 : (0 : ℝ) < (t : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    have hsum_abs : |∑ m ∈ Finset.range (t - 1),
          (condLMGF κ (spgStepSize η t₀ (m + 1) •
              hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (m + 2) lam) θStar -
            condLMGF κ (spgStepSize η (t₀ + 1) m •
              hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) (t - 1) (m + 1) lam) θStar)| ≤
        (t : ℝ) * (ε / 2) := by
      have h1 := (Finset.abs_sum_le_sum_abs _ (Finset.range (t - 1))).trans
        (Finset.sum_le_sum fun m hm ↦ (hterm_le m hm).le)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hcast : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
      exact h1.trans (mul_le_mul_of_nonneg_right hcast (half_pos hε).le)
    calc (t : ℝ)⁻¹ * |∑ m ∈ Finset.range (t - 1), _| ≤ (t : ℝ)⁻¹ * ((t : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_pos.mpr ht0).le
      _ = ε / 2 := by field_simp [ht0.ne']
      _ < ε := half_lt_self hε
  have hev_eq : ∀ᶠ t : ℕ in atTop,
      (t : ℝ)⁻¹ * ∑ n ∈ Finset.range t,
        condLMGF κ (spgStepSize η t₀ n • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam)
          θStar =
      (t : ℝ)⁻¹ *
        condLMGF κ (spgStepSize η t₀ 0 • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 1 lam) θStar +
      (t : ℝ)⁻¹ * ∑ m ∈ Finset.range (t - 1),
        (condLMGF κ (spgStepSize η t₀ (m + 1) •
            hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (m + 2) lam) θStar -
          condLMGF κ (spgStepSize η (t₀ + 1) m •
            hessStepDualVec P c hγ₀ hγ₁ hτ ρ η (t₀ + 1) (t - 1) (m + 1) lam) θStar) +
      (((t - 1 : ℕ) : ℝ) / (t : ℝ)) * S₀ (t - 1) := by
    filter_upwards [eventually_ge_atTop 2] with t ht
    have ht1 : 1 ≤ t := by omega
    have hsplit := Finset.sum_range_succ' (fun n ↦ condLMGF κ (spgStepSize η t₀ n •
      hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam) θStar) (t - 1)
    rw [Nat.sub_add_cancel ht1] at hsplit
    have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht1).ne'
    have ht1_ne : ((t - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ t - 1 := by omega
      exact (Nat.cast_pos.mpr this).ne'
    dsimp only [S₀]
    rw [hsplit, Finset.sum_sub_distrib]
    field_simp [ht0, ht1_ne]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
  simpa using ((hterm0.add hdiff_lim).add (hratio_lim.mul hbase_shift))

end ShiftBridge

end Papers.arxiv_2311_07411

end
end
