module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lachlan C. Astfalck, Adam M. Sykulski,
   Edward J. Cripps, "Debiasing Welch's Method for Spectral Density Estimation",
   arXiv:2312.13643 (v1), https://arxiv.org/abs/2312.13643. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13643.DebiasedWelch

/-!
# Empirical Inverse-Variance WLS Consistency (Equation (16) and Theorem 2)

Formalization of empirical inverse-variance weight consistency ($\bar{I}_L(\omega; h_L)^{-2} -
\mathrm{Var}[I_L(\omega; h_L)]^{-1} = \mathcal{O}_p(\cdot)$ via Theorem 2a and Theorem 2b) and
fixed-$L$ $\mathcal{O}_p(M^{-1/2})$ convergence of the Equation (16) empirical weighted
least-squares estimator `empiricalWlsEstimator`, from Section 3.3 of `arXiv:2312.13643v1`, proved
under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2312_13643

/-! ### Empirical inverse-variance weight consistency and fixed-$L$ WLS convergence -/
section EmpiricalWlsAsymptotics

private lemma tendsto_prod_fst_atTop_dw :
    Tendsto (Prod.fst : ℕ × ℕ → ℕ) (Filter.atTop : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.mpr fun N ↦ (eventually_ge_atTop (N, 0)).mono fun _ h ↦ h.1

private lemma tendsto_prod_snd_atTop_dw :
    Tendsto (Prod.snd : ℕ × ℕ → ℕ) (Filter.atTop : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.mpr fun N ↦ (eventually_ge_atTop (0, N)).mono fun _ h ↦ h.2

private lemma isBigOInProb_inv_sq_sub_inv_of_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → ℝ} {W : ℕ × ℕ → Ω → ℝ} {r : ℕ × ℕ → ℝ}
    {fω : ℝ} (hfω : 0 < fω) (hV : Tendsto V atTop (nhds (fω ^ 2)))
    (hr : Tendsto r (Filter.atTop : Filter (ℕ × ℕ)) (nhds 0))
    (hsub : IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ)) (fun p ω' ↦ V p.2 - (W p ω') ^ 2) r) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦ (W p ω') ^ (-2 : ℤ) - (V p.2)⁻¹) r := by
  rw [isBigOInProb_iff] at hsub ⊢; intro ε hε
  rcases hsub ε hε with ⟨C₀, hC₀_pos, hev⟩
  have hfω4 : 0 < fω ^ 4 := pow_pos hfω 4
  let K : ℝ := 8 / fω ^ 4 * C₀
  refine ⟨K, by positivity, ?_⟩
  have hV_ev : ∀ᶠ p : ℕ × ℕ in atTop, fω ^ 2 / 2 ≤ V p.2 :=
    ((hV.comp tendsto_prod_snd_atTop_dw).eventually
      (le_mem_nhds (by linarith [sq_pos_of_pos hfω]))).mono fun _ h ↦ h
  have hr_ev : ∀ᶠ p : ℕ × ℕ in atTop, C₀ * |r p| ≤ fω ^ 2 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (hr.abs.const_mul C₀) (fω ^ 2 / 4)
      (by positivity)] with p hp
    rw [Real.dist_eq, abs_zero, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hC₀_pos.le (abs_nonneg _))] at hp; exact hp.le
  filter_upwards [hev, hV_ev, hr_ev] with p hp_prob hVp hCrp
  refine (measureReal_mono (fun ω' hω' ↦ ?_) (measure_ne_top P _)).trans_lt hp_prob
  simp only [Set.mem_ofPred_eq] at hω' ⊢; by_contra! hlt
  have hW_gt : fω ^ 2 / 4 < W p ω' ^ 2 := by
    have hbd := abs_lt.mp (hlt.trans_le hCrp); linarith
  have hW_pos : 0 < W p ω' ^ 2 := lt_trans (by positivity) hW_gt
  have hV_pos : 0 < V p.2 := lt_of_lt_of_le (by positivity) hVp
  have hinv : |(W p ω') ^ (-2 : ℤ) - (V p.2)⁻¹| =
      |V p.2 - W p ω' ^ 2| / (W p ω' ^ 2 * V p.2) := by
    rw [zpow_neg, zpow_two, ← sq, inv_sub_inv hW_pos.ne' hV_pos.ne', abs_div,
      abs_of_pos (mul_pos hW_pos hV_pos)]
  have hprod : fω ^ 4 / 8 ≤ W p ω' ^ 2 * V p.2 := by
    calc fω ^ 4 / 8 = (fω ^ 2 / 4) * (fω ^ 2 / 2) := by ring
      _ ≤ W p ω' ^ 2 * V p.2 := mul_le_mul hW_gt.le hVp (by positivity) hW_pos.le
  have hle : |V p.2 - W p ω' ^ 2| / (W p ω' ^ 2 * V p.2) ≤
      (8 / fω ^ 4) * |V p.2 - W p ω' ^ 2| := by
    rw [div_eq_mul_inv, mul_comm (8 / fω ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (inv_anti₀ (by positivity) hprod).trans_eq (by rw [inv_div, div_eq_mul_inv])
  have hlt_K : (8 / fω ^ 4) * |V p.2 - W p ω' ^ 2| < K * |r p| := by
    dsimp only [K]; rw [mul_assoc]; exact mul_lt_mul_of_pos_left hlt (by positivity)
  linarith

/-- **Equation (16) empirical inverse-variance weight consistency under vanishing fourth cumulant
(Theorem 2a)**: when $f(\omega) > 0$, $\sin(\omega\Delta) \ne 0$, and $\mathcal{K} \equiv 0$,
$\bar{I}_L(\omega; h_L)^{-2} - \mathrm{Var}[I_L(\omega; h_L)]^{-1} =
\mathcal{O}_p(M^{-1/2} + L^{-2}\log^2 L)$. -/
theorem theorem2a_inv_welchEstimator_sq_sub_inv_variance {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L)
    (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) (hf_pos : 0 < spectralDensity Δ (processAutocov X P) ω) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦ (welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t ω') ω) ^ (-2 : ℤ) -
        (Var[fun u ↦ taperedPeriodogram Δ p.2 (h p.2) (fun t ↦ X t u) ω; P])⁻¹)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2) := by
  have hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|) := by
    simp_rw [hK0, abs_zero]; exact summable_zero
  have h1 : Tendsto (fun M : ℕ ↦ 1 / Real.sqrt (M : ℝ)) atTop (nhds 0) := by
    simp_rw [one_div, ← Real.sqrt_inv]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun L : ℕ ↦ (Real.log (L : ℝ)) ^ 2 / (L : ℝ) ^ 2) atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, div_pow, zero_pow two_ne_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).pow 2
  have hrate : Tendsto
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2)
      (Filter.atTop : Filter (ℕ × ℕ)) (nhds 0) := by
    simpa only [Function.comp_def, add_zero] using
      (h1.comp tendsto_prod_fst_atTop_dw).add (h2.comp tendsto_prod_snd_atTop_dw)
  exact isBigOInProb_inv_sq_sub_inv_of_sub_sq hf_pos
    (tendsto_variance_taperedPeriodogram_boundedVar hX hΔ.le hh hγ hK hsin) hrate
    (theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant_of_boundedVar hX hΔ hκ hS_pos
      hS_ov hh hγ hK0 hsin)

/-- **Equation (16) empirical inverse-variance weight consistency under general summable fourth
cumulant (Theorem 2b)**: when $f(\omega) > 0$ and $\sin(\omega\Delta) \ne 0$,
$\bar{I}_L(\omega; h_L)^{-2} - \mathrm{Var}[I_L(\omega; h_L)]^{-1} =
\mathcal{O}_p(M^{-1/2} + L^{-1})$. -/
theorem theorem2b_inv_welchEstimator_sq_sub_inv_variance {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L)
    (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) (hf_pos : 0 < spectralDensity Δ (processAutocov X P) ω) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦ (welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t ω') ω) ^ (-2 : ℤ) -
        (Var[fun u ↦ taperedPeriodogram Δ p.2 (h p.2) (fun t ↦ X t u) ω; P])⁻¹)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ)) := by
  have h1 : Tendsto (fun M : ℕ ↦ 1 / Real.sqrt (M : ℝ)) atTop (nhds 0) := by
    simp_rw [one_div, ← Real.sqrt_inv]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (nhds 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ))
      (Filter.atTop : Filter (ℕ × ℕ)) (nhds 0) := by
    simpa only [Function.comp_def, add_zero] using
      (h1.comp tendsto_prod_fst_atTop_dw).add (h2.comp tendsto_prod_snd_atTop_dw)
  exact isBigOInProb_inv_sq_sub_inv_of_sub_sq hf_pos
    (tendsto_variance_taperedPeriodogram_boundedVar hX hΔ.le hh hγ hK hsin) hrate
    (theorem2b_variance_sub_welchEstimator_sq_general_cumulant_of_boundedVar hX hΔ hκ hS_pos
      hS_ov hh hγ hK hsin)

private lemma continuousAt_finset_sum_dw {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Fixed-$L$ asymptotic optimality and $O_p(M^{-1/2})$ consistency of the Equation (16)
empirical WLS estimator `empiricalWlsEstimator`**: when $f = \sum_{j=0}^{K-1} a_j B_j$ on
$[-\pi/\Delta, \pi/\Delta]$, the expected periodogram is nonzero on `Ω_grid`, and the limiting
Gram matrix is invertible, `empiricalWlsEstimator` converges to $a_k$ at rate $O_p(M^{-1/2})$. -/
theorem empiricalWlsEstimator_welchEstimator_isBigOInProb {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    {Δ : ℝ} (hΔ : 0 < Δ) (L : ℕ) {S : ℕ} (hS : 0 < S) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|))
    {K : ℕ} (Ω_grid : Finset ℝ) {B : Fin K → ℝ → ℝ}
    (hB_int : ∀ k : Fin K, IntervalIntegrable (B k) volume (-Real.pi / Δ) (Real.pi / Δ))
    {a : Fin K → ℝ}
    (hf : ∀ ω ∈ Set.Icc (-Real.pi / Δ) (Real.pi / Δ),
      spectralDensity Δ (processAutocov X P) ω = basisSpectralExpansion B a ω)
    (hμ_ne : ∀ ω ∈ Ω_grid, (∑ j : Fin K, a j * biasedBasisFFT Δ L h (B j) ω) ≠ 0)
    (hdet : IsUnit (wlsGramMatrix Ω_grid
      (fun ω ↦ (∑ j : Fin K, a j * biasedBasisFFT Δ L h (B j) ω) ^ 2)
      (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω)).det) (k : Fin K) :
    IsBigOInProb P atTop
      (fun (M : ℕ) ω' ↦ empiricalWlsEstimator Ω_grid
        (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω)
        (fun j ω ↦ biasedBasisFFT Δ L h (B j) ω) k - a k)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let B_check : Fin K → ℝ → ℝ := fun j ω ↦ biasedBasisFFT Δ L h (B j) ω
  let μ : ℝ → ℝ := fun ω ↦ ∑ j : Fin K, a j * B_check j ω
  let U := {ω : ℝ // ω ∈ Ω_grid}
  let μ_u : U → ℝ := fun ω ↦ μ ω.1
  let G_sub : (U → ℝ) → Matrix (Fin K) (Fin K) ℝ := fun v ↦
    Matrix.of fun i j ↦ ∑ ω : U, (v ω ^ 2)⁻¹ * B_check i ω.1 * B_check j ω.1
  have hG_eq (W : ℝ → ℝ) : G_sub (fun ω : U ↦ W ω.1) =
      wlsGramMatrix Ω_grid (fun ω ↦ W ω ^ 2) B_check := by
    ext i j; simp only [G_sub, Matrix.of_apply, wlsGramMatrix_apply]
    exact Finset.sum_coe_sort Ω_grid fun ω ↦ (W ω ^ 2)⁻¹ * B_check i ω * B_check j ω
  have hG₀_eq : G_sub μ_u = wlsGramMatrix Ω_grid (fun ω ↦ μ ω ^ 2) B_check := hG_eq μ
  have hdet₀ : (G_sub μ_u).det ≠ 0 := by rw [hG₀_eq]; exact hdet.ne_zero
  have hG_cont : ContinuousAt G_sub μ_u := by
    exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      continuousAt_finset_sum_dw Finset.univ fun ω _ ↦
        (((ContinuousAt.inv₀ (f := fun v : U → ℝ ↦ v ω ^ 2)
          ((continuous_apply ω).continuousAt.pow 2) (pow_ne_zero 2 (hμ_ne ω.1 ω.2))).mul
          continuousAt_const).mul continuousAt_const)
  have hdet_ev : ∀ᶠ v : U → ℝ in nhds μ_u,
      |(G_sub v).det - (G_sub μ_u).det| < |(G_sub μ_u).det| / 2 :=
    Metric.tendsto_nhds.mp ((Continuous.matrix_det (continuous_id :
      Continuous (id : Matrix (Fin K) (Fin K) ℝ → _))).continuousAt.comp hG_cont) _
      (half_pos (abs_pos.mpr hdet₀))
  have hadj_ev : ∀ᶠ v : U → ℝ in nhds μ_u,
      ∀ j : Fin K, |(G_sub v).adjugate k j - (G_sub μ_u).adjugate k j| < 1 :=
    eventually_all.mpr fun j ↦ Metric.tendsto_nhds.mp (((continuous_apply j).comp
      ((continuous_apply k).comp (Continuous.matrix_adjugate (continuous_id :
        Continuous (id : Matrix (Fin K) (Fin K) ℝ → _))))).continuousAt.comp hG_cont) 1 zero_lt_one
  have hinv_ev : ∀ᶠ v : U → ℝ in nhds μ_u,
      ∀ ω : U, |(v ω ^ 2)⁻¹ - (μ_u ω ^ 2)⁻¹| < 1 :=
    eventually_all.mpr fun ω ↦ Metric.tendsto_nhds.mp
      (ContinuousAt.inv₀ (f := fun v : U → ℝ ↦ v ω ^ 2)
        ((continuous_apply ω).continuousAt.pow 2) (pow_ne_zero 2 (hμ_ne ω.1 ω.2))) 1 zero_lt_one
  rcases Metric.eventually_nhds_iff.mp (hdet_ev.and (hadj_ev.and hinv_ev)) with ⟨δ, hδ_pos, hδ⟩
  let M_inv : ℝ := 2 / |(G_sub μ_u).det|
  let M_est : ℝ := M_inv * ∑ j : Fin K, (|(G_sub μ_u).adjugate k j| + 1) *
    ∑ ω : U, (|(μ_u ω ^ 2)⁻¹| + 1) * |B_check j ω.1|
  have hM_inv_nn : 0 ≤ M_inv := div_nonneg zero_le_two (abs_nonneg _)
  have hM_est_nn : 0 ≤ M_est := mul_nonneg hM_inv_nn (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (Finset.sum_nonneg fun ω _ ↦
      mul_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (abs_nonneg _)))
  rw [isBigOInProb_iff]; intro ε hε
  let ε' : ℝ := ε / ((Ω_grid.card : ℝ) + 1)
  have hden_pos : (0 : ℝ) < (Ω_grid.card : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hε' : 0 < ε' := div_pos hε hden_pos
  have h_pt (ω : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop,
      P.real {ω' | C * |(M : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        |welchEstimator Δ M L S h (fun t ↦ X t ω') ω - μ ω|} < ε' := by
    have hbig := theorem1a_welchEstimator_isBigOInProb hX hΔ hS hh hγ hK ω
    rw [← integral_welchEstimator_eq_conv_spectralWindow hX hΔ one_pos S hh hγ ω,
      integral_welchEstimator_eq_basisExpansion_biasedBasisFFT hX hΔ one_pos S hh hγ hB_int hf ω]
      at hbig
    exact isBigOInProb_iff.mp hbig ε' hε'
  choose C_fun hC_pos hC_ev using h_pt
  let C₀ : ℝ := 1 + ∑ ω ∈ Ω_grid, C_fun ω
  have hC₀_pos : 0 < C₀ := by
    have hnn : 0 ≤ ∑ ω ∈ Ω_grid, C_fun ω := Finset.sum_nonneg fun ω _ ↦ (hC_pos ω).le
    linarith
  have hev_all : ∀ᶠ M : ℕ in atTop,
      ∀ ω ∈ Ω_grid, P.real {ω' | C_fun ω * |(M : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        |welchEstimator Δ M L S h (fun t ↦ X t ω') ω - μ ω|} < ε' :=
    (eventually_all_finset Ω_grid).mpr fun ω _ ↦ hC_ev ω
  have hr_lim : Tendsto (fun M : ℕ ↦ C₀ * |(M : ℝ) ^ (-(1 / 2 : ℝ))|) atTop (nhds 0) := by
    have hr0 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
    simpa only [abs_zero, mul_zero] using hr0.abs.const_mul C₀
  have hsmall : ∀ᶠ M : ℕ in atTop, C₀ * |(M : ℝ) ^ (-(1 / 2 : ℝ))| < δ :=
    hr_lim.eventually (gt_mem_nhds hδ_pos)
  refine ⟨M_est * C₀ + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hM_est_nn hC₀_pos.le) zero_lt_one,
    (hev_all.and (hsmall.and (eventually_gt_atTop 0))).mono fun M ⟨hM_ev, hM_sm, hM_pos⟩ ↦ ?_⟩
  let rM : ℝ := (M : ℝ) ^ (-(1 / 2 : ℝ))
  let bad : Set Ω := ⋃ ω ∈ Ω_grid,
    {ω' : Ω | C_fun ω * |rM| ≤ |welchEstimator Δ M L S h (fun t ↦ X t ω') ω - μ ω|}
  have hbad_lt : P.real bad < ε := by
    have hle_sum : P.real bad ≤ ∑ ω ∈ Ω_grid,
        P.real {ω' : Ω | C_fun ω * |rM| ≤ |welchEstimator Δ M L S h (fun t ↦ X t ω') ω - μ ω|} :=
      measureReal_biUnion_finset_le _ _
    have hlt_card : ∑ ω ∈ Ω_grid, P.real {ω' : Ω | C_fun ω * |rM| ≤
        |welchEstimator Δ M L S h (fun t ↦ X t ω') ω - μ ω|} < ((Ω_grid.card : ℝ) + 1) * ε' := by
      by_cases hne : Ω_grid.Nonempty
      · exact (Finset.sum_lt_sum_of_nonempty hne fun ω hω ↦ hM_ev ω hω).trans_le (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hε'.le)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.card_empty,
          Nat.cast_zero, zero_add, one_mul]
        exact hε'
    have hε'_mul : ((Ω_grid.card : ℝ) + 1) * ε' = ε := by
      dsimp only [ε']; exact mul_div_cancel₀ ε hden_pos.ne'
    exact hle_sum.trans_lt (hlt_card.trans_eq hε'_mul)
  refine lt_of_le_of_lt (measureReal_mono (fun ω' hω' ↦ ?_) (measure_ne_top P _)) hbad_lt
  simp only [Set.mem_ofPred_eq] at hω'; by_contra hnbad
  have hpt_lt (ω : Ω_grid) : |welchEstimator Δ M L S h (fun t ↦ X t ω') ω.1 - μ ω.1| <
      C₀ * |rM| := by
    have hnot : ¬ (C_fun ω.1 * |rM| ≤ |welchEstimator Δ M L S h (fun t ↦ X t ω') ω.1 - μ ω.1|) :=
      fun h ↦ hnbad (Set.mem_iUnion₂.mpr ⟨ω.1, ω.2, h⟩)
    have hcle : C_fun ω.1 ≤ C₀ := by
      have := Finset.single_le_sum (fun x _ ↦ (hC_pos x).le) ω.2; linarith
    exact (not_le.mp hnot).trans_le (mul_le_mul_of_nonneg_right hcle (abs_nonneg _))
  let v : U → ℝ := fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω.1
  have hdist : dist v μ_u < δ := (dist_pi_lt_iff hδ_pos).mpr fun ω ↦
    (Real.dist_eq (v ω) (μ_u ω)).symm ▸ (hpt_lt ω).trans hM_sm
  rcases hδ hdist with ⟨hdet_v, hadj_v, hinv_v⟩
  have hdet_gt : |(G_sub μ_u).det| / 2 < |(G_sub v).det| := by
    have hsub := abs_sub_abs_le_abs_sub (G_sub μ_u).det (G_sub v).det
    rw [abs_sub_comm] at hsub; linarith
  have hdet_isUnit : IsUnit (wlsGramMatrix Ω_grid
      (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω ^ 2) B_check).det := by
    rw [← hG_eq]; exact IsUnit.mk0 _ (abs_pos.mp (lt_trans (half_pos (abs_pos.mpr hdet₀)) hdet_gt))
  have hest_eq : empiricalWlsEstimator Ω_grid
      (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω) B_check k - a k =
      ∑ j : Fin K, (G_sub v)⁻¹ k j * ∑ ω : U, (v ω ^ 2)⁻¹ * B_check j ω.1 *
        (welchEstimator Δ M L S h (fun t ↦ X t ω') ω.1 - μ ω.1) := by
    let W : ℝ → ℝ := fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω
    have hG_v : wlsGramMatrix Ω_grid (fun ω ↦ W ω ^ 2) B_check = G_sub v := (hG_eq W).symm
    have ha_eq : a k = Matrix.mulVec (G_sub v)⁻¹ (Matrix.mulVec (G_sub v) a) k := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hG_v ▸ hdet_isUnit), Matrix.one_mulVec]
    rw [empiricalWlsEstimator_apply, wlsEstimator_apply, hG_v, ha_eq]
    dsimp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, wlsRhsVec_apply]
    have hrow : (∑ i : Fin K, G_sub v j i * a i) =
        ∑ ω : U, (v ω ^ 2)⁻¹ * B_check j ω.1 * μ ω.1 := by
      dsimp only [G_sub, Matrix.of_apply, μ]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hrow, ← Finset.sum_coe_sort Ω_grid fun ω ↦ (W ω ^ 2)⁻¹ * B_check j ω * W ω,
      ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun ω _ ↦ by dsimp [v, W]; ring
  have hinv_le (j : Fin K) : |(G_sub v)⁻¹ k j| ≤ M_inv * (|(G_sub μ_u).adjugate k j| + 1) := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, abs_mul, abs_inv]
    have hadj_le : |(G_sub v).adjugate k j| ≤ |(G_sub μ_u).adjugate k j| + 1 := by
      have := abs_sub_abs_le_abs_sub ((G_sub v).adjugate k j) ((G_sub μ_u).adjugate k j)
      linarith [hadj_v j]
    have hdet_inv_le : |(G_sub v).det|⁻¹ ≤ M_inv := by
      dsimp only [M_inv]; rw [inv_eq_one_div, div_le_div_iff₀ (abs_pos.mpr
        (abs_pos.mp (lt_trans (half_pos (abs_pos.mpr hdet₀)) hdet_gt))) (abs_pos.mpr hdet₀)]
      linarith
    exact mul_le_mul hdet_inv_le hadj_le (abs_nonneg _) hM_inv_nn
  have h_bound : |empiricalWlsEstimator Ω_grid
      (fun ω ↦ welchEstimator Δ M L S h (fun t ↦ X t ω') ω) B_check k - a k| ≤
      M_est * (C₀ * |rM|) := by
    rw [hest_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin K, |(G_sub v)⁻¹ k j * ∑ ω : U, (v ω ^ 2)⁻¹ * B_check j ω.1 *
          (welchEstimator Δ M L S h (fun t ↦ X t ω') ω.1 - μ ω.1)|
        ≤ ∑ j : Fin K, (M_inv * (|(G_sub μ_u).adjugate k j| + 1)) *
            ∑ ω : U, (|(μ_u ω ^ 2)⁻¹| + 1) * |B_check j ω.1| * (C₀ * |rM|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
          refine mul_le_mul (hinv_le j) ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun ω _ ↦ ?_)) (abs_nonneg _) (mul_nonneg hM_inv_nn (by positivity))
          rw [abs_mul, abs_mul]
          have hvi : |(v ω ^ 2)⁻¹| ≤ |(μ_u ω ^ 2)⁻¹| + 1 := by
            have := abs_sub_abs_le_abs_sub (v ω ^ 2)⁻¹ (μ_u ω ^ 2)⁻¹; linarith [hinv_v ω]
          exact mul_le_mul (mul_le_mul hvi le_rfl (abs_nonneg _) (by positivity))
            (hpt_lt ω).le (abs_nonneg _) (by positivity)
      _ = (∑ j : Fin K, M_inv * ((|(G_sub μ_u).adjugate k j| + 1) *
            ∑ ω : U, (|(μ_u ω ^ 2)⁻¹| + 1) * |B_check j ω.1|)) * (C₀ * |rM|) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]; ring
      _ = M_est * (C₀ * |rM|) := by dsimp only [M_est]; rw [← Finset.mul_sum]
  have hrM_pos : 0 < |rM| := abs_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM_pos) _).ne'
  change (M_est * C₀ + 1) * |rM| ≤ _ at hω'
  linarith

end EmpiricalWlsAsymptotics

end Papers.arxiv_2312_13643
