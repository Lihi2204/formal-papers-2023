module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v1,
   https://arxiv.org/abs/2311.07411v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolyakLojasiewicz
public import Papers.arxiv_2311_07411.SmoothnessAndMGF

import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Uniform Polyak–Łojasiewicz Inequality and High-Probability Trajectory Floor

This module formalizes Lemma 2 (`lem:nu:PL`) of Jongeneel, Kuhn, and Li, *A Large Deviations
Perspective on Policy Gradient Algorithms* (`arXiv:2311.07411v1`, `mainVDec9.tex`,
lines 234–246), under standard Lean axioms:

1. **Part 1 (`softmaxPlConst_pl_ineq_of_warmStart`)**: pointwise non-uniform Polyak–Łojasiewicz
   inequality with `softmaxPlConst` (incorporating the exact `(1 - γ)` factor).
2. **Part 2 (`exists_pos_softmaxPlConst_of_step_bounds`,
   `exists_pos_softmaxPlConst_spgIterate_prob_ge`,
   `exists_pos_softmaxPlConst_spgIterate_prob_ge_of_sched`)**: high-probability (`1 - ε / 6`)
   uniform trajectory floor `inf_n softmaxPlConst ... (θ_n ω) ≥ μLow > 0`, proved via the
   noise-subtracted row-centered barrier and Doob's $L^2$ maximal inequality.

## Main declarations

- `Papers.arxiv_2311_07411.softmaxPlConst_pl_ineq_of_warmStart`.
- `Papers.arxiv_2311_07411.exists_pos_softmaxPlConst_of_step_bounds`,
  `Papers.arxiv_2311_07411.exists_pos_softmaxPlConst_spgIterate_prob_ge`,
  `Papers.arxiv_2311_07411.exists_pos_softmaxPlConst_spgIterate_prob_ge_of_sched`.

## Source correspondence

- `mainVDec9.tex`: Section 3, Lemma 2 (`\label{lem:nu:PL}`,
  lines 234–246).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Lemma 2, Part 1: Pointwise Non-Uniform PL Inequality -/

section Part1
variable {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- **Lemma 2 (`lem:nu:PL`), Part 1**: Under warm-start sufficient exploration (`IsWarmStart`) and
$\tau > 0$, `softmaxPlConst` satisfies the non-uniform Polyak–Łojasiewicz inequality against any
$\theta^\star \in \Theta^\star$. Note that `softmaxPlConst` includes the exact $(1 - \gamma)$
factor needed for horizon sharpness (`exists_softmaxPlConst_one_sub_sharp_fin_two`). -/
theorem softmaxPlConst_pl_ineq_of_warmStart (P : S → A → PMF S) (c : S → A → ℝ)
    {γ τ Δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {θStar : EuclideanSpace ℝ (S × A)} (hθStar : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ)
    (θ : EuclideanSpace ℝ (S × A)) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ *
        (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) ≤
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 := by
  rw [mdpRegCostValue_eq_of_mem_optimalParamSet P c hγ₀ hγ₁ hτ hθStar]
  exact norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub P c hγ₀ hγ₁ hτ hWarm.pos_rho θ

end Part1

/-! ### 2. Lemma 2, Part 2: Doob L^2 Martingale Bound and High-Probability PL Floor -/

section Part2Helpers

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this; linarith
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  rw [← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at hsq
  exact hsq.trans_eq (by norm_num)

private def spgFiltration {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (θ₁ : Ω → E) (Z : ℕ → Ω → E) (hθ₁ : Measurable θ₁) (hZ : ∀ n : ℕ, Measurable (Z n)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := MeasurableSpace.comap (spgHistory θ₁ Z n) inferInstance
  mono' m n hmn := by
    let proj : E × (Fin n → E) → E × (Fin m → E) := fun h ↦ (h.1, fun i ↦ h.2 (Fin.castLE hmn i))
    have hproj : Measurable proj := measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Fin.castLE hmn i)).comp measurable_snd)
    change MeasurableSpace.comap (spgHistory θ₁ Z m) inferInstance ≤
      MeasurableSpace.comap (spgHistory θ₁ Z n) inferInstance
    rw [show spgHistory θ₁ Z m = proj ∘ spgHistory θ₁ Z n from
        funext fun ω ↦ by simp [proj, spgHistory_apply], ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' n := (measurable_spgHistory hθ₁ hZ n).comap_le

private lemma memLp_two_noise_of_isSubGaussianNoise
    {Ω ι : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype ι] [Nonempty ι] {θSeq : ℕ → Ω → EuclideanSpace ℝ ι}
    {θ₁ : Ω → EuclideanSpace ℝ ι} {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)}
    (hZM : IsMarkovZeroMeanNoise prob θSeq θ₁ Z κ)
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) (n : ℕ) :
    MemLp (Z n) 2 prob ∧
      ∫ ω, ‖Z n ω‖ ^ 2 ∂prob ≤ (Fintype.card ι : ℝ) * (16 * σ ^ 2) := by
  have _ := hZM.isMarkovKernel; have hσ := hSG.pos_sigma
  have hd : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ν₀ : ℝ := (4 * (Fintype.card ι : ℝ) * σ ^ 2)⁻¹
  have hν₀ : 0 < ν₀ := by dsimp only [ν₀]; positivity
  have hpow : ∀ z : EuclideanSpace ℝ ι, ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := fun z ↦ by
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg z)]
  let φ : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (‖p.2‖ ^ 2)
  have hφ : Measurable φ :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.comp measurable_snd)
  have hbound : ∫⁻ ω, ‖Z n ω‖ₑ ^ (2 : ℝ) ∂prob ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (16 * σ ^ 2)) := by
    calc ∫⁻ ω, ‖Z n ω‖ₑ ^ (2 : ℝ) ∂prob
      _ = ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z) ∂(κ (θSeq n ω))) ∂prob := by
          simp_rw [hpow]; exact hZM.lintegral_history_cond n hφ
      _ ≤ ∫⁻ _ω, ENNReal.ofReal ((Fintype.card ι : ℝ) * (16 * σ ^ 2)) ∂prob := by
          refine lintegral_mono fun ω ↦ ?_
          obtain ⟨hint_exp, hexp_le⟩ := condNormSqMGF_top_le_exp_one hSG (θSeq n ω)
          have hpt : ∀ z : EuclideanSpace ℝ ι, ‖z‖ ^ 2 ≤ ν₀⁻¹ * Real.exp (ν₀ * ‖z‖ ^ 2) :=
            fun z ↦ (le_inv_mul_iff₀ hν₀).mpr (by linarith [Real.add_one_le_exp (ν₀ * ‖z‖ ^ 2)])
          have hint_sq : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) (κ (θSeq n ω)) :=
            (hint_exp.const_mul ν₀⁻¹).mono'
              (continuous_norm.pow 2).measurable.aestronglyMeasurable
              (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
          have h1 := ((integral_mono hint_sq (hint_exp.const_mul ν₀⁻¹) hpt).trans_eq
            (integral_const_mul _ _)).trans
            (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hν₀.le))
          have hinv : ν₀⁻¹ = 4 * (Fintype.card ι : ℝ) * σ ^ 2 := inv_inv _
          rw [hinv] at h1
          rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun z ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (h1.trans (by
            nlinarith [exp_one_le_four, mul_pos hd (sq_pos_of_pos hσ)]))
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (16 * σ ^ 2)) := by simp
  have hmem : MemLp (Z n) 2 prob :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (hZM.measurable_noise n).aestronglyMeasurable).mpr
      (by simp only [ENNReal.toReal_ofNat]; exact hbound.trans_lt ENNReal.ofReal_lt_top)
  have hl_eq : ∫⁻ ω, ‖Z n ω‖ₑ ^ (2 : ℝ) ∂prob = ENNReal.ofReal (∫ ω, ‖Z n ω‖ ^ 2 ∂prob) := by
    simp_rw [hpow]
    exact (ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  rw [hl_eq] at hbound
  exact ⟨hmem, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound⟩

private lemma martingale_noiseMartingale
    {Ω ι : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype ι] [Nonempty ι] {θSeq : ℕ → Ω → EuclideanSpace ℝ ι}
    {θ₁ : Ω → EuclideanSpace ℝ ι} {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)}
    (hθSeq : ∀ n : ℕ, Measurable (θSeq n))
    (hZM : IsMarkovZeroMeanNoise prob θSeq θ₁ Z κ)
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) (ηSeq : ℕ → ℝ) :
    let ℱ := spgFiltration θ₁ Z hZM.measurable_init hZM.measurable_noise
    Martingale (noiseMartingale ηSeq Z) ℱ prob ∧
      ∀ n : ℕ, MemLp (noiseMartingale ηSeq Z n) 2 prob ∧
        ∫ ω, ‖noiseMartingale ηSeq Z n ω‖ ^ 2 ∂prob ≤
          (∑ k ∈ Finset.range n, (ηSeq k) ^ 2) * ((Fintype.card ι : ℝ) * (16 * σ ^ 2)) := by
  classical
  intro ℱ
  have hZ_mem := fun n ↦ memLp_two_noise_of_isSubGaussianNoise hZM hSG n
  have hZ_int : ∀ n : ℕ, Integrable (Z n) prob := fun n ↦ (hZ_mem n).1.integrable one_le_two
  have hadapt : StronglyAdapted ℱ (noiseMartingale ηSeq Z) := fun n ↦ by
    rw [show noiseMartingale ηSeq Z n = ∑ k ∈ Finset.range n, fun ω ↦ ηSeq k • Z k ω from
      by ext ω sa; simp [noiseMartingale_def]]
    refine Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦ ?_
    rw [show (fun ω ↦ ηSeq k • Z k ω) = fun ω ↦ ηSeq k •
        (fun h : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) ↦
          h.2 ⟨k, Finset.mem_range.mp hk⟩) (spgHistory θ₁ Z n ω) from
      funext fun ω ↦ by simp [spgHistory_apply]]
    exact (((measurable_pi_apply (⟨k, Finset.mem_range.mp hk⟩ : Fin n)).comp measurable_snd).comp
      (Measurable.of_comap_le (le_rfl : ℱ n ≤ ℱ n))).stronglyMeasurable.const_smul (ηSeq k)
  have hW_mem : ∀ n : ℕ, MemLp (noiseMartingale ηSeq Z n) 2 prob := fun n ↦ by
    induction n with
    | zero =>
      rw [funext (noiseMartingale_zero ηSeq Z)]
      exact (MemLp.zero' : MemLp (fun _ : Ω ↦ (0 : EuclideanSpace ℝ ι)) 2 prob)
    | succ n ih =>
      rw [show noiseMartingale ηSeq Z (n + 1) = noiseMartingale ηSeq Z n + ηSeq n • Z n from
        funext fun ω ↦ noiseMartingale_succ ηSeq Z n ω]
      exact ih.add ((hZ_mem n).1.const_smul (ηSeq n))
  have hset_zero : ∀ s k : ℕ, s ≤ k → ∀ E : Set Ω, MeasurableSet[ℱ s] E →
      ∫ ω in E, Z k ω ∂prob = 0 := fun s k hsk E hE ↦ by
    have hE_meas : MeasurableSet E := ℱ.le k E (ℱ.mono hsk E hE)
    rcases ℱ.mono hsk E hE with ⟨B, hB, rfl⟩
    let v : EuclideanSpace ℝ ι := ∫ ω in (spgHistory θ₁ Z k) ⁻¹' B, Z k ω ∂prob
    have hvv : ⟪v, v⟫_ℝ = 0 := by
      rw [show ⟪v, v⟫_ℝ = ∫ ω in (spgHistory θ₁ Z k) ⁻¹' B, ⟪v, Z k ω⟫_ℝ ∂prob from
          by dsimp only [v]; rw [integral_inner (hZ_int k).integrableOn v],
        show ∫ ω in (spgHistory θ₁ Z k) ⁻¹' B, ⟪v, Z k ω⟫_ℝ ∂prob =
          ∫ ω, ⟪(fun h ↦ if h ∈ B then v else 0) (spgHistory θ₁ Z k ω), Z k ω⟫_ℝ ∂prob from by
          rw [← integral_indicator hE_meas]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by
            simp only [Set.indicator_apply, Set.mem_preimage]; split_ifs <;> simp)]
      exact integral_history_mul_inner_zero hZM (hθSeq k)
        (Measurable.ite hB measurable_const measurable_const)
    exact inner_self_eq_zero.mp hvv
  have hmart : Martingale (noiseMartingale ηSeq Z) ℱ prob := by
    refine (hadapt.martingale_iff_setIntegral_eq fun n ↦
      (hW_mem n).integrable one_le_two).mpr fun s t hst E hE ↦ ?_
    induction t, hst using Nat.le_induction with
    | base => rfl
    | succ k hsk ih =>
      simp_rw [noiseMartingale_succ]
      rw [integral_add (f := fun ω ↦ noiseMartingale ηSeq Z k ω)
          (g := fun ω ↦ ηSeq k • Z k ω)
          ((hW_mem k).integrable one_le_two).integrableOn
          ((hZ_int k).smul (ηSeq k)).integrableOn,
        integral_smul, hset_zero s k hsk E hE, smul_zero, add_zero, ih]
  have hl2 : ∀ n : ℕ, ∫ ω, ‖noiseMartingale ηSeq Z n ω‖ ^ 2 ∂prob ≤
      (∑ k ∈ Finset.range n, (ηSeq k) ^ 2) * ((Fintype.card ι : ℝ) * (16 * σ ^ 2)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      let Wn := noiseMartingale ηSeq Z n
      let dW := fun ω ↦ ηSeq n • Z n ω
      have hWn_int : Integrable (fun ω ↦ ‖Wn ω‖ ^ 2) prob := (hW_mem n).norm.integrable_sq
      have hdW_int : Integrable (fun ω ↦ ‖dW ω‖ ^ 2) prob :=
        ((hZ_mem n).1.const_smul (ηSeq n)).norm.integrable_sq
      have hcross_int : Integrable (fun ω ↦ 2 * ⟪Wn ω, dW ω⟫_ℝ) prob :=
        (hWn_int.add hdW_int).mono'
          ((continuous_const.mul continuous_inner).comp_aestronglyMeasurable
            ((hW_mem n).aestronglyMeasurable.prodMk
              ((hZ_mem n).1.const_smul (ηSeq n)).aestronglyMeasurable))
          (ae_of_all _ fun ω ↦ by
            calc ‖2 * ⟪Wn ω, dW ω⟫_ℝ‖ = 2 * |⟪Wn ω, dW ω⟫_ℝ| := by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
              _ ≤ 2 * (‖Wn ω‖ * ‖dW ω‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
              _ ≤ ((fun ω ↦ ‖Wn ω‖ ^ 2) + fun ω ↦ ‖dW ω‖ ^ 2) ω := by
                  rw [Pi.add_apply, ← mul_assoc]; exact two_mul_le_add_sq _ _)
      have hcross_zero : ∫ ω, 2 * ⟪Wn ω, dW ω⟫_ℝ ∂prob = 0 := by
        have hH_meas : Measurable (fun h : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) ↦
            ∑ k : Fin n, ηSeq k.1 • h.2 k) := Finset.measurable_sum Finset.univ fun k _ ↦
          ((measurable_pi_apply k).comp measurable_snd).const_smul (ηSeq k.1)
        have heq : (fun ω ↦ 2 * ⟪Wn ω, dW ω⟫_ℝ) = fun ω ↦ (2 * ηSeq n) *
            ⟪(fun h : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) ↦
              ∑ k : Fin n, ηSeq k.1 • h.2 k) (spgHistory θ₁ Z n ω), Z n ω⟫_ℝ := by
          ext ω
          have hWn : Wn ω = ∑ k : Fin n, ηSeq k.1 • (spgHistory θ₁ Z n ω).2 k := by
            dsimp only [Wn]
            rw [noiseMartingale_def, Finset.sum_range]
            simp only [spgHistory_apply]
          rw [hWn, inner_smul_right]; dsimp only [dW]; ring
        rw [heq, integral_const_mul, integral_history_mul_inner_zero hZM (hθSeq n) hH_meas,
          mul_zero]
      have hdW_le : ∫ ω, ‖dW ω‖ ^ 2 ∂prob ≤
          (ηSeq n) ^ 2 * ((Fintype.card ι : ℝ) * (16 * σ ^ 2)) := by
        rw [show (fun ω ↦ ‖dW ω‖ ^ 2) = fun ω ↦ (ηSeq n) ^ 2 * ‖Z n ω‖ ^ 2 from
          funext fun ω ↦ by dsimp only [dW]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs],
          integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hZ_mem n).2 (sq_nonneg _)
      have heq_sq : (fun ω ↦ ‖noiseMartingale ηSeq Z (n + 1) ω‖ ^ 2) = fun ω ↦
          (‖Wn ω‖ ^ 2 + 2 * ⟪Wn ω, dW ω⟫_ℝ) + ‖dW ω‖ ^ 2 := funext fun ω ↦ by
        rw [noiseMartingale_succ]; exact norm_add_sq_real _ _
      rw [heq_sq, integral_add (f := fun ω ↦ ‖Wn ω‖ ^ 2 + 2 * ⟪Wn ω, dW ω⟫_ℝ)
          (hWn_int.add hcross_int) hdW_int,
        integral_add (f := fun ω ↦ ‖Wn ω‖ ^ 2) hWn_int hcross_int,
        hcross_zero, add_zero, Finset.sum_range_succ, add_mul]
      linarith
  exact ⟨hmart, fun n ↦ ⟨hW_mem n, hl2 n⟩⟩

/-- Telescoping $\ell_2$ sum bound for step-size schedules dominated by $\eta / (n + 1 + c_0)$.
-/
theorem sum_sq_le_of_step_bound {η c₀ : ℝ} (hc₀ : 0 < c₀)
    {ηSeq : ℕ → ℝ} (h0 : ∀ n, 0 ≤ ηSeq n) (hle : ∀ n, ηSeq n ≤ η / ((n : ℝ) + 1 + c₀))
    (N : ℕ) : ∑ k ∈ Finset.range N, (ηSeq k) ^ 2 ≤ η ^ 2 / c₀ := by
  have hterm : ∀ k : ℕ, (ηSeq k) ^ 2 ≤ η ^ 2 * (((k : ℝ) + c₀)⁻¹ - ((k : ℝ) + 1 + c₀)⁻¹) :=
    fun k ↦ by
      have hk1 : 0 < (k : ℝ) + c₀ := by positivity
      have hk2 : 0 < (k : ℝ) + 1 + c₀ := by positivity
      have hdiff : (((k : ℝ) + 1 + c₀) ^ 2)⁻¹ ≤ ((k : ℝ) + c₀)⁻¹ - ((k : ℝ) + 1 + c₀)⁻¹ := by
        rw [show ((k : ℝ) + c₀)⁻¹ - ((k : ℝ) + 1 + c₀)⁻¹ =
            (((k : ℝ) + c₀) * ((k : ℝ) + 1 + c₀))⁻¹ by field_simp; ring]
        exact inv_anti₀ (mul_pos hk1 hk2) (by nlinarith)
      have hsq := pow_le_pow_left₀ (h0 k) (hle k) 2
      rw [div_pow, div_eq_mul_inv] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left hdiff (sq_nonneg η))
  have htele : ∑ k ∈ Finset.range N, (((k : ℝ) + c₀)⁻¹ - ((k : ℝ) + 1 + c₀)⁻¹) =
      c₀⁻¹ - ((N : ℝ) + c₀)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  calc ∑ k ∈ Finset.range N, (ηSeq k) ^ 2
    _ ≤ ∑ k ∈ Finset.range N, η ^ 2 * (((k : ℝ) + c₀)⁻¹ - ((k : ℝ) + 1 + c₀)⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = η ^ 2 * (c₀⁻¹ - ((N : ℝ) + c₀)⁻¹) := by rw [← Finset.mul_sum, htele]
    _ ≤ η ^ 2 / c₀ := (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (by positivity)))
        (sq_nonneg η)).trans_eq (div_eq_mul_inv _ _).symm

private lemma mdp_uniform_bounds {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (ρ : PMF S) :
    ∃ M_Q G_max : ℝ, 0 ≤ M_Q ∧ 0 ≤ G_max ∧
      (∀ θ s a, |mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a -
        mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s| ≤ M_Q) ∧
      (∀ θ s a, |softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ (s, a)| ≤ G_max) := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let cMax : ℝ := ∑ s : S, ∑ a : A, |c s a|
  have hc0 : 0 ≤ cMax := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg (c s a)
  have hc_le : ∀ s a, |c s a| ≤ cMax := fun s a ↦
    (Finset.single_le_sum (fun b _ ↦ abs_nonneg (c s b)) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (c s' b))
        (Finset.mem_univ s))
  let rMax : ℝ := cMax + τ * Real.log (Fintype.card A)
  have hrMax : 0 ≤ rMax := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := A))); positivity
  let BV : ℝ := rMax / (1 - γ)
  have hBV : 0 ≤ BV := div_nonneg hrMax h1mγ.le
  have hsum_P : ∀ s a (f : S → ℝ) (B : ℝ), (∀ s', |f s'| ≤ B) → 0 ≤ B →
      |∑ s' : S, (P s a s').toReal * f s'| ≤ B := fun s a f B hf _ ↦ by
    calc |∑ s' : S, (P s a s').toReal * f s'|
      _ ≤ ∑ s' : S, |(P s a s').toReal * f s'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (P s a s').toReal * B := Finset.sum_le_sum fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hf s') ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (P s a), one_mul]
  have hV_bdd : ∀ θ s, |mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s| ≤ BV := fun θ s ↦ by
    let v := mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ)
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s' : S ↦ |v s'|)
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s' : S ↦ |v s'|)
    have hle_M : ∀ s', |v s'| ≤ M := fun s' ↦ Finset.le_sup' (fun s₁ : S ↦ |v s₁|)
      (Finset.mem_univ s')
    have hM0 : 0 ≤ M := (abs_nonneg (v s)).trans (hle_M s)
    have hfix : v s₀ = randPolicyBellmanOp P
        (fun s' a ↦ c s' a - τ * mdpStateEntropy (softmaxPolicy θ) s') γ
        (softmaxPolicy θ) v s₀ := by
      dsimp only [v]; rw [mdpRegCostVec_def]
      exact congr_fun (randPolicyBellmanOp_randPolicyValue P _ hγ₀ hγ₁ (softmaxPolicy θ)).symm s₀
    have hr_bdd : ∀ s' a, |c s' a - τ * mdpStateEntropy (softmaxPolicy θ) s'| ≤ rMax :=
      fun s' a ↦ (abs_sub _ _).trans (add_le_add (hc_le s' a) (by
        rw [abs_of_nonneg (mul_nonneg hτ.le (mdpStateEntropy_nonneg _ s'))]
        exact mul_le_mul_of_nonneg_left (mdpStateEntropy_le_log_card _ s') hτ.le))
    have hstep : M ≤ rMax + γ * M := by
      calc M = |v s₀| := hs₀
        _ = |∑ a : A, (softmaxPolicy θ s₀ a).toReal *
              bellmanActionVal P (fun s' a ↦ c s' a - τ * mdpStateEntropy (softmaxPolicy θ) s')
                γ v s₀ a| := by rw [hfix, randPolicyBellmanOp_apply]
        _ ≤ ∑ a : A, |(softmaxPolicy θ s₀ a).toReal *
              bellmanActionVal P (fun s' a ↦ c s' a - τ * mdpStateEntropy (softmaxPolicy θ) s')
                γ v s₀ a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : A, (softmaxPolicy θ s₀ a).toReal * (rMax + γ * M) :=
            Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              rw [bellmanActionVal_def]
              refine (abs_add_le _ _).trans (add_le_add (hr_bdd s₀ a) ?_)
              rw [abs_mul, abs_of_nonneg hγ₀]
              exact mul_le_mul_of_nonneg_left (hsum_P s₀ a v M hle_M hM0) hγ₀
        _ = rMax + γ * M := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (softmaxPolicy θ s₀), one_mul]
    exact (hle_M s).trans ((le_div_iff₀ h1mγ).mpr (by linarith))
  let M_Q : ℝ := cMax + γ * BV + BV
  have hQ_sub : ∀ θ s a, |mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a -
      mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s| ≤ M_Q := fun θ s a ↦ by
    rw [mdpRegActionCost_def, bellmanActionVal_def]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hc_le s a) ?_))
      (hV_bdd θ s))
    rw [abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (hsum_P s a _ BV (hV_bdd θ) hBV) hγ₀
  let G_max : ℝ := (1 - γ)⁻¹ * (M_Q + τ)
  refine ⟨M_Q, G_max, by positivity, by positivity, hQ_sub, fun θ s a ↦ ?_⟩
  have hvis_nn : 0 ≤ mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) s :=
    le_trans (by positivity) (mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) s)
  have hvis_le : mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) s ≤ 1 :=
    (Finset.single_le_sum (fun s' _ ↦ le_trans (by positivity)
      (mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) s'))
      (Finset.mem_univ s)).trans_eq (sum_mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ))
  have hp_le := softmaxPolicy_toReal_le_one θ s a
  have hlog_bd : |Real.negMulLog (softmaxPolicy θ s a).toReal| ≤ 1 := by
    have hp0 := ENNReal.toReal_nonneg (a := softmaxPolicy θ s a)
    rw [abs_of_nonneg (Real.negMulLog_nonneg hp0 hp_le), Real.negMulLog_def]
    have hpos := softmaxPolicy_pos θ s a
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have h1 := mul_le_mul_of_nonneg_left hlog hp0
    have h2 : (softmaxPolicy θ s a).toReal * ((softmaxPolicy θ s a).toReal⁻¹ - 1) =
        1 - (softmaxPolicy θ s a).toReal := by field_simp [hpos.ne']
    linarith
  have hpa : |(softmaxPolicy θ s a).toReal *
      mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a| ≤ M_Q + τ := by
    rw [mdpRegAdvantage_def, show (softmaxPolicy θ s a).toReal *
          (mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a +
            τ * Real.log (softmaxPolicy θ s a).toReal -
            mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s) =
        (softmaxPolicy θ s a).toReal *
          (mdpRegActionCost P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a -
            mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s) -
          τ * Real.negMulLog (softmaxPolicy θ s a).toReal by rw [Real.negMulLog_def]; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (mul_le_mul hp_le (hQ_sub θ s a) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_mul, abs_of_nonneg hτ.le]
      exact (mul_le_mul_of_nonneg_left hlog_bd hτ.le).trans_eq (mul_one _)
  rw [softmaxRegGrad_apply, mul_assoc ((1 - γ)⁻¹ * _), abs_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h1mγ.le) hvis_nn)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left hvis_le (inv_nonneg.mpr h1mγ.le)).trans_eq
    (mul_one _)) hpa (abs_nonneg _) (inv_nonneg.mpr h1mγ.le)

end Part2Helpers

/-- **Lemma 2 (`lem:nu:PL`), step-bound version**: Given deterministic upper bounds `B_step` on
step sizes and `B_sum` on squared step-size sums, there exists a deterministic `μLow > 0`
(independent of the specific schedule and probability space) such that `μLow ≤ softmaxPlConst ...
(θ_n ω)` holds uniformly across all `n` with probability at least `1 - ε / 6`. -/
theorem exists_pos_softmaxPlConst_of_step_bounds
    {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ ε B_sum B_step : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (hΔ : 0 < Δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hBsum : 0 ≤ B_sum) (_hBstep : 0 ≤ B_step) :
    ∃ μLow : ℝ, 0 < μLow ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
        {θ₁ : Ω → EuclideanSpace ℝ (S × A)} {ηSeq : ℕ → ℝ}
        {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
        {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))},
        (∀ ω : Ω, ‖rowCenterLogits (θ₁ ω) - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ≤ Δ) →
        (∀ n : ℕ, 0 < ηSeq n) → (∀ n : ℕ, ηSeq n ≤ B_step) →
        (∀ N : ℕ, ∑ k ∈ Finset.range N, (ηSeq k) ^ 2 ≤ B_sum) →
        IsMarkovZeroMeanNoise prob (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z) θ₁ Z κ →
        IsSubGaussianNoise κ σ →
        1 - ε / 6 ≤ prob.real {ω | ∀ n : ℕ,
          μLow ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
            (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)} := by
  classical
  obtain ⟨M_Q, G_max, hMQ, hG, hQ_sub, hg_bdd⟩ := mdp_uniform_bounds P c hγ₀ hγ₁ hτ ρ
  let d : ℕ := Fintype.card (S × A)
  let C_W : ℝ := 4 * B_sum * ((d : ℝ) * (16 * σ ^ 2))
  let M_W : ℝ := max 1 (√(12 * C_W / ε))
  have hCW : 0 ≤ C_W := by positivity
  have hMW_pos : 0 < M_W := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hMW_bd : C_W / M_W ^ 2 ≤ ε / 6 := by
    have hsq : 12 * C_W / ε ≤ M_W ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 (√(12 * C_W / ε))) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [div_le_iff₀ (sq_pos_of_pos hMW_pos)]; linarith [(div_le_iff₀ hε).mp hsq]
  let R₀ : ℝ := ‖softmaxOptLogits P c hγ₀ hγ₁ hτ‖ + Δ
  let L_min : ℝ := max R₀ ((M_Q + 1) / τ + 2 * M_W + B_step * G_max)
  have hLmin : 0 ≤ L_min := le_trans (add_nonneg (norm_nonneg _) hΔ.le) (le_max_left _ _)
  let C_coord : ℝ := (Fintype.card A : ℝ) * L_min + M_W
  let p_low : ℝ := Real.exp (-C_coord) / ((Fintype.card A : ℝ) * Real.exp C_coord)
  have hp_low : 0 < p_low := by positivity
  let μLow : ℝ := 2 * τ * (1 - γ) * (Fintype.card S : ℝ)⁻¹ *
    Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal) * p_low ^ 2 *
    (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)))⁻¹
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcardS : 0 < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hρ_inf : 0 < Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal) := by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal)
    exact hs₀ ▸ hρ s₀
  have hκ_pos := mdpVisitationRatioSup_pos P hγ₀ hγ₁ hρ
    (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ))
  refine ⟨μLow, by dsimp only [μLow]; positivity, ?_⟩
  intro Ω _ prob _ θ₁ ηSeq Z κ hθ₁_rc hη_pos hη_le hη_sum hZM hSG'
  let θSeq := spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z
  obtain ⟨hmart, hW⟩ := martingale_noiseMartingale
    (fun n ↦ measurable_spgIterate P c τ hγ₀ hγ₁ ρ ηSeq hZM.measurable_init hZM.measurable_noise n)
    hZM hSG' ηSeq
  let W := noiseMartingale ηSeq Z
  have hW_meas : ∀ k : ℕ, Measurable (W k) := fun k ↦ by
    rw [show W k = fun ω ↦ ∑ j ∈ Finset.range k, ηSeq j • Z j ω from
      funext fun ω ↦ noiseMartingale_def ηSeq Z k ω]
    exact Finset.measurable_sum _ fun j _ ↦ (hZM.measurable_noise j).const_smul (ηSeq j)
  let B_N : ℕ → Set Ω := fun N ↦ {ω | M_W < partialSups (fun k ω ↦ ‖W k ω‖) N ω}
  have hB_meas : ∀ N : ℕ, MeasurableSet (B_N N) := fun N ↦ by
    refine measurableSet_lt measurable_const ?_
    induction N with
    | zero => exact continuous_norm.measurable.comp (hW_meas 0)
    | succ N ih =>
      rw [show N + 1 = Order.succ N from rfl, partialSups_succ]
      exact ih.sup (continuous_norm.measurable.comp (hW_meas (N + 1)))
  have hB_le : ∀ N : ℕ, prob.real (B_N N) ≤ ε / 6 := fun N ↦ by
    have hM_mem : MemLp (partialSups (fun k ω ↦ ‖W k ω‖) N) 2 prob := by
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ MemLp g 2 prob)
        (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦ (hW k).1.norm
    have hdoob := MeasureTheory.Martingale.integral_sq_partialSups_norm_le hmart N (hW N).1
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := prob)
      (ae_of_all _ fun ω ↦ sq_nonneg (partialSups (fun k ω ↦ ‖W k ω‖) N ω))
      hM_mem.integrable_sq (M_W ^ 2)
    have hmono : B_N N ⊆ {ω | M_W ^ 2 ≤ (partialSups (fun k ω ↦ ‖W k ω‖) N ω) ^ 2} :=
      fun ω (hω : M_W < _) ↦ pow_le_pow_left₀ hMW_pos.le hω.le 2
    have hle1 :
        M_W ^ 2 * prob.real (B_N N) ≤ ∫ ω, (partialSups (fun k ω ↦ ‖W k ω‖) N ω) ^ 2 ∂prob :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hmono (measure_ne_top prob _))
        (sq_nonneg M_W)).trans hmarkov
    have hle3 : 4 * ∫ ω, ‖W N ω‖ ^ 2 ∂prob ≤ C_W := by
      have hmul := mul_le_mul_of_nonneg_right (hη_sum N)
        (show 0 ≤ (d : ℝ) * (16 * σ ^ 2) by positivity)
      linarith [(hW N).2]
    exact ((le_div_iff₀' (sq_pos_of_pos hMW_pos)).mpr (hle1.trans (hdoob.trans hle3))).trans hMW_bd
  have hUnion_le : prob.real (⋃ N : ℕ, B_N N) ≤ ε / 6 :=
    le_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top prob _)).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := prob) fun m n hmn ω hω ↦
        lt_of_lt_of_le hω (partialSups_monotone (fun k ω ↦ ‖W k ω‖) hmn ω)))
      (Eventually.of_forall hB_le)
  have hEW_prob : 1 - ε / 6 ≤ prob.real {ω | ∀ n : ℕ, ‖W n ω‖ ≤ M_W} := by
    have heq : {ω | ∀ n : ℕ, ‖W n ω‖ ≤ M_W} = (⋃ N : ℕ, B_N N)ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, B_N, not_exists,
        not_lt, Pi.partialSups_apply, partialSups_le_iff]
      exact ⟨fun h N k _ ↦ h k, fun h n ↦ h n n le_rfl⟩
    rw [heq, probReal_compl_eq_one_sub (MeasurableSet.iUnion hB_meas)]; linarith
  refine hEW_prob.trans (measureReal_mono (fun ω hW_bd ↦ ?_) (measure_ne_top prob _))
  let u : ℕ → EuclideanSpace ℝ (S × A) := fun n ↦ rowCenterLogits (θSeq n ω - W n ω)
  let w : ℕ → EuclideanSpace ℝ (S × A) := fun n ↦ rowCenterLogits (W n ω)
  have hrc_eq : ∀ n : ℕ, rowCenterLogits (θSeq n ω) = u n + w n := fun n ↦ by
    dsimp only [u, w]; rw [← map_add, sub_add_cancel]
  have hw_bd : ∀ n s a, |w n (s, a)| ≤ M_W := fun n s a ↦
    ((Real.norm_eq_abs (w n (s, a))) ▸ PiLp.norm_apply_le (w n) (s, a)).trans
      ((norm_rowCenterLogits_le (W n ω)).trans (hW_bd n))
  have hu_step : ∀ n : ℕ, u (n + 1) = u n - ηSeq n • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq n ω) :=
    fun n ↦ by
      dsimp only [u, θSeq, W]; rw [spgIterate_succ, noiseMartingale_succ]
      rw [show spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω -
            ηSeq n • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω) +
            ηSeq n • Z n ω - (noiseMartingale ηSeq Z n ω + ηSeq n • Z n ω) =
          (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω - noiseMartingale ηSeq Z n ω) -
            ηSeq n • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)
          by abel, map_sub, map_smul, rowCenterLogits_softmaxRegGrad]
  have hlog_ub : ∀ n s a,
      Real.log (softmaxPolicy (θSeq n ω) s a).toReal ≤ u n (s, a) + 2 * M_W := fun n s a ↦ by
    have hex_pos : ∃ b₀ : A, 0 ≤ u n (s, b₀) := by
      by_contra hneg; push Not at hneg; obtain ⟨b₀⟩ := ‹Nonempty A›
      have hlt : ∑ b : A, u n (s, b) < ∑ _b : A, (0 : ℝ) :=
        Finset.sum_lt_sum (fun b _ ↦ (hneg b).le) ⟨b₀, Finset.mem_univ b₀, hneg b₀⟩
      rw [Finset.sum_const_zero, sum_rowCenterLogits_eq_zero] at hlt; linarith
    obtain ⟨b₀, hb₀⟩ := hex_pos
    have hden : Real.exp (-M_W) ≤ ∑ b : A, Real.exp (rowCenterLogits (θSeq n ω) (s, b)) :=
      (Real.exp_le_exp.mpr (by
        rw [hrc_eq n, PiLp.add_apply]; linarith [(abs_le.mp (hw_bd n s b₀)).1])).trans
        (Finset.single_le_sum (fun b _ ↦ (Real.exp_pos _).le) (Finset.mem_univ b₀))
    have hden_pos : 0 < ∑ b : A, Real.exp (rowCenterLogits (θSeq n ω) (s, b)) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [← softmaxPolicy_rowCenterLogits (θSeq n ω), toReal_softmaxPolicy_eq_exp_div_sum,
      Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp]
    have hlog_den : -M_W ≤ Real.log (∑ b : A, Real.exp (rowCenterLogits (θSeq n ω) (s, b))) := by
      rw [← Real.log_exp (-M_W)]; exact Real.log_le_log (Real.exp_pos _) hden
    have hnum : rowCenterLogits (θSeq n ω) (s, a) ≤ u n (s, a) + M_W := by
      rw [hrc_eq n, PiLp.add_apply]; linarith [(abs_le.mp (hw_bd n s a)).2]
    linarith
  have hu_lower : ∀ n s a, -L_min ≤ u n (s, a) := fun n ↦ by
    induction n with
    | zero =>
      intro s a
      have hnorm : ‖u 0‖ ≤ R₀ := by
        rw [show u 0 = rowCenterLogits (θ₁ ω) by simp [u, θSeq, W],
          show rowCenterLogits (θ₁ ω) = (rowCenterLogits (θ₁ ω) - softmaxOptLogits P c hγ₀ hγ₁ hτ) +
            softmaxOptLogits P c hγ₀ hγ₁ hτ by abel]
        exact (norm_add_le _ _).trans (by linarith [hθ₁_rc ω])
      exact (abs_le.mp (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u 0) (s, a)).trans hnorm).trans
        (le_max_left _ _))).1
    | succ n ih =>
      intro s a
      have hval : u (n + 1) (s, a) =
          u n (s, a) - ηSeq n * softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq n ω) (s, a) := by
        rw [hu_step n]; rfl
      by_cases hlt : u n (s, a) < -((M_Q + 1) / τ + 2 * M_W)
      · have hadv_lt : mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy (θSeq n ω)) s a < 0 := by
          rw [mdpRegAdvantage_def]
          have h1 := (abs_le.mp (hQ_sub (θSeq n ω) s a)).2
          have h2 := mul_le_mul_of_nonneg_left (hlog_ub n s a) hτ.le
          have hlt' : u n (s, a) + 2 * M_W < -((M_Q + 1) / τ) := by linarith
          have h3 : τ * (u n (s, a) + 2 * M_W) < -(M_Q + 1) :=
            (mul_lt_mul_of_pos_left hlt' hτ).trans_eq (by field_simp [hτ.ne'])
          linarith
        have hg_neg : softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq n ω) (s, a) < 0 := by
          rw [softmaxRegGrad_apply]
          exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (inv_pos.mpr h1mγ) (lt_of_lt_of_le
            (mul_pos h1mγ (hρ s)) (mul_toReal_le_mdpStateVisitation P hγ₀ hγ₁ ρ _ s)))
            (softmaxPolicy_pos (θSeq n ω) s a)) hadv_lt
        have hstep_pos : 0 < -ηSeq n * softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq n ω) (s, a) :=
          mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hη_pos n)) hg_neg
        linarith [ih s a]
      · have hge : -((M_Q + 1) / τ + 2 * M_W) ≤ u n (s, a) := not_lt.mp hlt
        have hmul := (mul_le_mul_of_nonneg_left (abs_le.mp (hg_bdd (θSeq n ω) s a)).2
          (hη_pos n).le).trans (mul_le_mul_of_nonneg_right (hη_le n) hG)
        have hL_ge : (M_Q + 1) / τ + 2 * M_W + B_step * G_max ≤ L_min := le_max_right _ _
        linarith
  intro n
  have hcoord_bd : ∀ s a, |rowCenterLogits (θSeq n ω) (s, a)| ≤ C_coord := fun s a ↦ by
    have hs := Finset.add_sum_erase Finset.univ (fun b ↦ u n (s, b)) (Finset.mem_univ a)
    rw [sum_rowCenterLogits_eq_zero] at hs
    have hu_hi : u n (s, a) ≤ (Fintype.card A : ℝ) * L_min :=
      calc u n (s, a) = -∑ b ∈ Finset.univ.erase a, u n (s, b) := by linarith
        _ ≤ ∑ _b ∈ Finset.univ.erase a, L_min := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun b _ ↦ by linarith [hu_lower n s b]
        _ = ((Finset.univ.erase a : Finset A).card : ℝ) * L_min := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card A : ℝ) * L_min :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hLmin
    have hcardA_pos : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
    rw [hrc_eq n, PiLp.add_apply]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_le.mpr ⟨by nlinarith [hu_lower n s a], hu_hi⟩) (hw_bd n s a))
  have hp_ge : ∀ sa : S × A, p_low ≤ (softmaxPolicy (θSeq n ω) sa.1 sa.2).toReal := fun ⟨s, a⟩ ↦ by
    rw [← softmaxPolicy_rowCenterLogits (θSeq n ω), toReal_softmaxPolicy_eq_exp_div_sum]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (abs_le.mp (hcoord_bd s a)).1)
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      ((Finset.sum_le_sum fun b _ ↦ Real.exp_le_exp.mpr (abs_le.mp (hcoord_bd s b)).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  rw [softmaxPlConst_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.le_inf' _ _ fun sa _ ↦ pow_le_pow_left₀ hp_low.le (hp_ge sa) 2) (by positivity))
    (inv_nonneg.mpr hκ_pos.le)

/-- **Lemma 2 (`lem:nu:PL`), Part 2**: Under warm-start initialization (`IsWarmStart`), Markov
zero-mean sub-Gaussian noise, and step-size schedule `spgStepSize η t₀` (`0 < η`, `0 ≤ t₀`),
there exists a deterministic `μLow > 0` such that `μLow ≤ softmaxPlConst ... (θ_n ω)` holds
uniformly across all iterates `n` with probability at least `1 - ε / 6`. -/
theorem exists_pos_softmaxPlConst_spgIterate_prob_ge
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ ε : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hε : 0 < ε)
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) :
    ∃ μLow : ℝ, 0 < μLow ∧
      1 - ε / 6 ≤ prob.real {ω | ∀ n : ℕ,
        μLow ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
          (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)} := by
  obtain ⟨μLow, hμLow, hrun⟩ := exists_pos_softmaxPlConst_of_step_bounds P c hγ₀ hγ₁ hτ
    hWarm.pos_rho hWarm.pos_delta hSG.pos_sigma hε
    (B_sum := η ^ 2 / (t₀ + 1)) (B_step := η / (t₀ + 2)) (by positivity) (by positivity)
  have hstep_le : ∀ n : ℕ, spgStepSize η t₀ n ≤ η / (t₀ + 2) := fun n ↦ by
    rw [spgStepSize_apply]
    exact div_le_div_of_nonneg_left hη.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hstep_eq : ∀ n : ℕ, spgStepSize η t₀ n ≤ η / ((n : ℝ) + 1 + (t₀ + 1)) := fun n ↦ by
    rw [spgStepSize_apply]; exact le_of_eq (by ring)
  exact ⟨μLow, hμLow, hrun (fun ω ↦ hWarm.norm_rowCenterLogits_sub_le hτ ω)
    (fun n ↦ spgStepSize_pos hη ht₀ n) hstep_le
    (fun N ↦ sum_sq_le_of_step_bound (by positivity : 0 < t₀ + 1)
      (fun n ↦ (spgStepSize_pos hη ht₀ n).le) hstep_eq N) hZM hSG⟩

/-- **Lemma 2 (`lem:nu:PL`), Part 2 schedule wrapper**: Accepts the paper's explicit step-size
condition `ht₀_sched : √(3 * σ ^ 2 / (2 * ε * Δ)) - 1 ≤ t₀` (without requiring `0 ≤ t₀`
separately), verifies `spgStepSize η t₀ n ≤ η / (n + 1 + √(3 * σ ^ 2 / (2 * ε * Δ)))` as in
`mainVDec9.tex` line 237, and deduces `∃ μLow > 0` with `1 - ε / 6` probability. -/
theorem exists_pos_softmaxPlConst_spgIterate_prob_ge_of_sched
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ ε : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hη : 0 < η) (hε : 0 < ε)
    (ht₀_sched : √(3 * σ ^ 2 / (2 * ε * Δ)) - 1 ≤ t₀)
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) :
    (∀ n : ℕ, spgStepSize η t₀ n ≤ η / ((n : ℝ) + 1 + √(3 * σ ^ 2 / (2 * ε * Δ)))) ∧
    ∃ μLow : ℝ, 0 < μLow ∧
      1 - ε / 6 ≤ prob.real {ω | ∀ n : ℕ,
        μLow ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
          (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z n ω)} := by
  have hσ := hSG.pos_sigma; have hΔ := hWarm.pos_delta
  let c₀ : ℝ := √(3 * σ ^ 2 / (2 * ε * Δ))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have ht₀_c₀ : c₀ ≤ t₀ + 1 := by dsimp only [c₀]; linarith
  have hsched : ∀ n : ℕ, spgStepSize η t₀ n ≤ η / ((n : ℝ) + 1 + c₀) := fun n ↦ by
    rw [spgStepSize_apply]
    exact div_le_div_of_nonneg_left hη.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpos_step : ∀ n : ℕ, 0 < spgStepSize η t₀ n := fun n ↦ by
    rw [spgStepSize_apply]; exact div_pos hη (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨μLow, hμLow, hrun⟩ := exists_pos_softmaxPlConst_of_step_bounds P c hγ₀ hγ₁ hτ
    hWarm.pos_rho hΔ hσ hε (B_sum := η ^ 2 / c₀) (B_step := η / (1 + c₀))
    (by positivity) (by positivity)
  refine ⟨hsched, μLow, hμLow, hrun (fun ω ↦ hWarm.norm_rowCenterLogits_sub_le hτ ω)
    hpos_step (fun n ↦ (hsched n).trans (div_le_div_of_nonneg_left hη.le (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    (fun N ↦ sum_sq_le_of_step_bound hc₀_pos (fun n ↦ (hpos_step n).le) hsched N) hZM hSG⟩

end Papers.arxiv_2311_07411

end
end
