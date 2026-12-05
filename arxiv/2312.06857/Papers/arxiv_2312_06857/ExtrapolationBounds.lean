module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv_2312_06857/README.md. -/

public import Papers.arxiv_2312_06857.ExtrapolationAssumptions
public import Papers.arxiv_2312_06857.TruncatedSmoluchowski

/-!
# General Extrapolation Bounds, Exact-Class Simplifications, and Product-Norm Sharpness

Formalizes Appendix B (`\label{thm:exptrapolation:general}`, `\eqref{eq:parameters_bound}`,
`\eqref{eq:accuracy:general}`, `\eqref{eq:accuracy:exact}`) of
`arXiv:2312.06857v1` under standard Lean axioms: `[0, τ]` parameter-distance bounds via `pseudoInv`
and `upperPseudoInv`; unified $L^p$, Euclidean (`p = 2`), additive (`p = 1`), and monotone-modulus
extrapolation bounds; exact-class (`δ_T = 0`), identifiable (`γ_τ = 0`), and domain-monotonicity
simplifications; and a 1D Euclidean counterexample to the literal `max L_x L_θ` coefficient.

## Main declarations

* `Papers.arxiv_2312_06857.infDist_indistinguishableSet_le_pseudoInv`,
  `Papers.arxiv_2312_06857.infDist_indistinguishableSet_le_upperPseudoInv`
* `Papers.arxiv_2312_06857.extrapolation_error_bound_lp`,
  `Papers.arxiv_2312_06857.extrapolation_error_bound_euclid`,
  `Papers.arxiv_2312_06857.extrapolation_error_bound_l1`
* `Papers.arxiv_2312_06857.extrapolation_error_bound_exact_euclid`,
  `Papers.arxiv_2312_06857.extrapolation_error_bound_exact_identifiable_euclid`
* `Papers.arxiv_2312_06857.exists_euclid_counterexample_literal_extrapolation_bound`

## Source correspondence

* `\eqref{eq:parameters_bound}` (`main.tex:635-640, 709-770`): `supNormIcc_paramODEReadout_sub_le`,
  `infDist_indistinguishableSet_le_pseudoInv`, `infDist_indistinguishableSet_le_upperPseudoInv`.
* `\label{thm:exptrapolation:general}`, `\eqref{eq:accuracy:general}` (`main.tex:685-867`):
  `IsLipschitzParamODE.norm_paramODEReadout_sub_le_of_prod_bound`, `extrapolation_error_bound_lp`,
  `extrapolation_error_bound_euclid`, `maxClusterSupErr_extrapolation_bound_euclid`,
  `extrapolation_error_bound_l1`, `extrapolation_error_bound_euclid_monotone`.
* `\label{rem:simple_bound:general}`, `\eqref{eq:accuracy:exact}` (`main.tex:869-886`):
  `isApproxLooseness_zero_exactParamClass`, `extrapolation_error_bound_exact_euclid`,
  `extrapolation_error_bound_exact_l1`, `isIndistinguishableGamma_zero_of_subset`,
  `extrapolation_error_bound_exact_identifiable_euclid`, `isIndistinguishableGamma_mono_domain`,
  `isExtrapolationDelta_mono_subset`.

## Formalization Notes

In `main.tex` (`arXiv:2312.06857v1`, lines 702, 797, and 873), the
integral Gronwall step writes `L_x ‖x̂₀ - x₀*‖ + L_θ ‖θ̂ - θ*‖ ≤ max L_x L_θ * ‖Θ̂ - Θ*‖`. Under the
additive product norm `ParamInitL1` (`‖(x₀, θ)‖ = ‖x₀‖ + ‖θ‖`), `max L_x L_θ` holds as written
(`extrapolation_error_bound_l1`, `extrapolation_error_bound_exact_l1`). Under the Euclidean product
norm `ParamInitEuclid` (`‖(x₀, θ)‖ = √(‖x₀‖² + ‖θ‖²)` specified in the Appendix notation),
Cauchy-Schwarz gives the sharp factor `Real.sqrt (L_x ^ 2 + L_θ ^ 2)`
(`extrapolation_error_bound_euclid`, `extrapolation_error_bound_exact_euclid`), whereas
`exists_euclid_counterexample_literal_extrapolation_bound` constructs a concrete 1D Euclidean
system satisfying all standing assumptions on which the literal `max L_x L_θ` expression is
strictly exceeded. -/

public section

namespace Papers.arxiv_2312_06857

open scoped ENNReal

/-! ### 1. Exact-Class Zero-Looseness and Knowledge-Informed Monotonicity -/

section MonotonicityAndZeroLooseness

variable {ι_x ι_θ ι_p : Type*} [Fintype ι_p] {Ω_x : Set (EuclideanSpace ℝ ι_x)}
  {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
  {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
  {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}

/-- Every `P_T ⊆ exactParamClass p Ω_x Ω_θ h x T` has zero approximation looseness on `[0, τ]`. -/
theorem isApproxLooseness_zero_exactParamClass (p : ℝ≥0∞) {P_T : Set (ℝ → EuclideanSpace ℝ ι_p)}
    {τ T : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hPT : P_T ⊆ exactParamClass p Ω_x Ω_θ h x T) :
    IsApproxLooseness p Ω_x Ω_θ h x P_T τ 0 := by
  refine isApproxLooseness_iff.mpr ⟨le_rfl, fun q hq ↦ ?_⟩
  obtain ⟨_, Θ, hΘ, hq_eq⟩ := mem_exactParamClass_iff.mp (hPT hq)
  exact ⟨Θ, hΘ, by rw [supNormIcc_congr (ψ₂ := fun _ ↦ (0 : EuclideanSpace ℝ ι_p)) fun t ht ↦
    sub_eq_zero.mpr (hq_eq t ⟨ht.1, ht.2.trans hτT⟩), supNormIcc_zero hτ0]⟩

/-- If `ℰ(Θ₁, τ) ⊆ ℰ(Θ₁, T)` across `paramInitSet p Ω_x Ω_θ`, then `γ_τ = 0` is valid. -/
theorem isIndistinguishableGamma_zero_of_subset (p : ℝ≥0∞) {τ T : ℝ} (hT : 0 ≤ T)
    (hident : ∀ Θ₁ ∈ paramInitSet p Ω_x Ω_θ, ∀ Θ₂ ∈ indistinguishableSet p Ω_x Ω_θ h x Θ₁ τ,
      Θ₂ ∈ indistinguishableSet p Ω_x Ω_θ h x Θ₁ T) :
    IsIndistinguishableGamma p Ω_x Ω_θ h x τ T 0 :=
  isIndistinguishableGamma_iff.mpr ⟨le_rfl, fun Θ₁ hΘ₁ Θ₂ hΘ₂ ↦ by
    rw [supNormIcc_congr (ψ₂ := fun _ ↦ (0 : EuclideanSpace ℝ ι_p)) fun t ht ↦
      sub_eq_zero.mpr ((mem_indistinguishableSet_iff.mp (hident Θ₁ hΘ₁ Θ₂ hΘ₂)).2 t ht),
      supNormIcc_zero hT]⟩

/-- Domain restriction `Ω'_x ⊆ Ω_x`, `Ω'_θ ⊆ Ω_θ` preserves any indistinguishability bound `γ_τ`. -/
theorem isIndistinguishableGamma_mono_domain (p : ℝ≥0∞) {Ω'_x : Set (EuclideanSpace ℝ ι_x)}
    {Ω'_θ : Set (EuclideanSpace ℝ ι_θ)} {τ T γ_τ : ℝ} (hΩx : Ω'_x ⊆ Ω_x) (hΩθ : Ω'_θ ⊆ Ω_θ)
    (hγ : IsIndistinguishableGamma p Ω_x Ω_θ h x τ T γ_τ) :
    IsIndistinguishableGamma p Ω'_x Ω'_θ h x τ T γ_τ := by
  obtain ⟨hγ0, hγ_le⟩ := isIndistinguishableGamma_iff.mp hγ
  refine isIndistinguishableGamma_iff.mpr ⟨hγ0, fun Θ₁ hΘ₁ Θ₂ hΘ₂ ↦ ?_⟩
  obtain ⟨hΘ₁x, hΘ₁θ⟩ := mem_paramInitSet_iff.mp hΘ₁
  obtain ⟨hΘ₂_mem, hΘ₂_eq⟩ := mem_indistinguishableSet_iff.mp hΘ₂
  obtain ⟨hΘ₂x, hΘ₂θ⟩ := mem_paramInitSet_iff.mp hΘ₂_mem
  exact hγ_le Θ₁ (mem_paramInitSet_iff.mpr ⟨hΩx hΘ₁x, hΩθ hΘ₁θ⟩) Θ₂
    (mem_indistinguishableSet_iff.mpr ⟨mem_paramInitSet_iff.mpr ⟨hΩx hΘ₂x, hΩθ hΘ₂θ⟩, hΘ₂_eq⟩)

/-- Restricting optimal parametrization sets `P'_τ ⊆ P_τ`, `P'_T ⊆ P_T` preserves `Δ_τ`. -/
theorem isExtrapolationDelta_mono_subset {P'_τ P_τ P'_T P_T : Set (ℝ → EuclideanSpace ℝ ι_p)}
    {τ Δ_τ : ℝ} (hPτ : P'_τ ⊆ P_τ) (hPT : P'_T ⊆ P_T) (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) :
    IsExtrapolationDelta P'_τ P'_T τ Δ_τ := by
  obtain ⟨hΔ0, hΔ_le⟩ := isExtrapolationDelta_iff.mp hΔ
  exact isExtrapolationDelta_iff.mpr ⟨hΔ0, fun q₁ hq₁ q₂ hq₂ ↦ hΔ_le q₁ (hPτ hq₁) q₂ (hPT hq₂)⟩

end MonotonicityAndZeroLooseness

/-! ### 2. Short-Horizon Parameter-Distance Bounds (`\eqref{eq:parameters_bound}`) -/

section ParameterAndGeneralBounds

variable {ι_x ι_θ ι_p : Type*} [Fintype ι_x] [Fintype ι_θ] [Fintype ι_p]
  {Ω_x S_x : Set (EuclideanSpace ℝ ι_x)} {Ω_θ : Set (EuclideanSpace ℝ ι_θ)}
  {P_τ P_T : Set (ℝ → EuclideanSpace ℝ ι_p)} {q_τ q_T : ℝ → EuclideanSpace ℝ ι_p} {N k : ℕ}
  {τ T L_x L_θ L_h L_hθ L_p Δ_τ γ_τ δ_T ε_opt ε_τ K_xθ : ℝ}
  {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_x}
  {h : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → EuclideanSpace ℝ ι_p}
  {x : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_θ → ℝ → EuclideanSpace ℝ ι_x}
  {F : ℕ → EuclideanSpace ℝ ι_p → ℝ} {c : ℝ → ℕ → ℝ} {β : ℝ → ℝ}

/-- Short-horizon readout discrepancy bound `‖h̃(Θ_hat) - h̃(Θ)‖_{∞,[0,τ]} ≤ ε_τ + Δ_τ + δ_T`. -/
theorem supNormIcc_paramODEReadout_sub_le (p : ℝ≥0∞) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) (hq_τ : q_τ ∈ P_τ) (hq_T : q_T ∈ P_T)
    (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ)) (hq_T_cont : ContinuousOn q_T (Set.Icc 0 T))
    {Θ_hat Θ : ParamInitLp p ι_x ι_θ} (hΘ_hat : Θ_hat ∈ paramInitSet p Ω_x Ω_θ)
    (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ)
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout p h x Θ_hat t) ≤ ε_τ)
    (happrox : supNormIcc 0 T (fun t ↦ q_T t - paramODEReadout p h x Θ t) ≤ δ_T) :
    supNormIcc 0 τ (fun t ↦ paramODEReadout p h x Θ_hat t - paramODEReadout p h x Θ t) ≤
      ε_τ + Δ_τ + δ_T := by
  let r := paramODEReadout p h x
  have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hτT
  have hc_Θ := hsys.continuousOn_paramODEReadout p hΘ
  have htri₁ := supNormIcc_sub_le hτ0 ((hsys.continuousOn_paramODEReadout p hΘ_hat).mono hsub)
    hq_τ_cont (hc_Θ.mono hsub)
  have htri₂ := supNormIcc_sub_le hτ0 hq_τ_cont (hq_T_cont.mono hsub) (hc_Θ.mono hsub)
  have hfit' : supNormIcc 0 τ (fun t ↦ r Θ_hat t - q_τ t) ≤ ε_τ := by rwa [supNormIcc_sub_comm]
  have hδ_le : supNormIcc 0 τ (fun t ↦ q_T t - r Θ t) ≤ δ_T :=
    (supNormIcc_mono_right hτ0 hτT (by exact hq_T_cont.sub hc_Θ)).trans happrox
  linarith [(isExtrapolationDelta_iff.mp hΔ).2 q_τ hq_τ q_T hq_T]

/-- Parameter-distance bound under `IsParamInferableAt`, yielding an attained `Θs ∈ ℰ(Θ, τ)`. -/
theorem infDist_indistinguishableSet_le_pseudoInv (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) (hq_τ : q_τ ∈ P_τ) (hq_T : q_T ∈ P_T)
    (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ)) (hq_T_cont : ContinuousOn q_T (Set.Icc 0 T))
    {Θ_hat Θ : ParamInitLp p ι_x ι_θ} (hΘ_hat : Θ_hat ∈ paramInitSet p Ω_x Ω_θ)
    (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ) (hinf : IsParamInferableAt p Ω_x Ω_θ h x τ Θ_hat β)
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout p h x Θ_hat t) ≤ ε_τ)
    (happrox : supNormIcc 0 T (fun t ↦ q_T t - paramODEReadout p h x Θ t) ≤ δ_T)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ + δ_T ≤ β r) :
    Metric.infDist Θ_hat (indistinguishableSet p Ω_x Ω_θ h x Θ τ) ≤ pseudoInv β (ε_τ + Δ_τ + δ_T) ∧
      ∃ Θs ∈ indistinguishableSet p Ω_x Ω_θ h x Θ τ,
        ‖Θ_hat - Θs‖ ≤ pseudoInv β (ε_τ + Δ_τ + δ_T) := by
  obtain ⟨hβ_mono, _, hβ_inf⟩ := isParamInferableAt_iff.mp hinf
  have hdist := le_pseudoInv_of_strictMonoOn hβ_mono Metric.infDist_nonneg ((hβ_inf Θ hΘ).trans
    (supNormIcc_paramODEReadout_sub_le p hτ0 hτT hsys hΔ hq_τ hq_T hq_τ_cont hq_T_cont hΘ_hat hΘ
      hfit happrox)) hrange
  obtain ⟨Θs, hΘs, heq⟩ := exists_mem_indistinguishableSet_dist_eq_infDist p hp hsys hτT Θ_hat hΘ
  exact ⟨hdist, Θs, hΘs, heq.trans_le hdist⟩

/-- Parameter-distance bound for `MonotoneOn β (Set.Ici 0)` via `upperPseudoInv`. -/
theorem infDist_indistinguishableSet_le_upperPseudoInv (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) (hq_τ : q_τ ∈ P_τ) (hq_T : q_T ∈ P_T)
    (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ)) (hq_T_cont : ContinuousOn q_T (Set.Icc 0 T))
    {Θ_hat Θ : ParamInitLp p ι_x ι_θ} (hΘ_hat : Θ_hat ∈ paramInitSet p Ω_x Ω_θ)
    (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ) (hβ_mono : MonotoneOn β (Set.Ici 0))
    (hβ_inf : ∀ Θ' ∈ paramInitSet p Ω_x Ω_θ,
      β (Metric.infDist Θ_hat (indistinguishableSet p Ω_x Ω_θ h x Θ' τ)) ≤
        supNormIcc 0 τ (fun t ↦ paramODEReadout p h x Θ_hat t - paramODEReadout p h x Θ' t))
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout p h x Θ_hat t) ≤ ε_τ)
    (happrox : supNormIcc 0 T (fun t ↦ q_T t - paramODEReadout p h x Θ t) ≤ δ_T)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ + δ_T < β r) :
    Metric.infDist Θ_hat (indistinguishableSet p Ω_x Ω_θ h x Θ τ) ≤
        upperPseudoInv β (ε_τ + Δ_τ + δ_T) ∧ ∃ Θs ∈ indistinguishableSet p Ω_x Ω_θ h x Θ τ,
        ‖Θ_hat - Θs‖ ≤ upperPseudoInv β (ε_τ + Δ_τ + δ_T) := by
  have hdist := le_upperPseudoInv_of_monotoneOn hβ_mono Metric.infDist_nonneg ((hβ_inf Θ hΘ).trans
    (supNormIcc_paramODEReadout_sub_le p hτ0 hτT hsys hΔ hq_τ hq_T hq_τ_cont hq_T_cont hΘ_hat hΘ
      hfit happrox)) hrange
  obtain ⟨Θs, hΘs, heq⟩ := exists_mem_indistinguishableSet_dist_eq_infDist p hp hsys hτT Θ_hat hΘ
  exact ⟨hdist, Θs, hΘs, heq.trans_le hdist⟩

/-! ### 3. General and Exact-Class Extrapolation Bounds -/

/-- Pointwise `[0, T]` readout sensitivity given `L_x ‖ΔΘ.fst‖ + L_θ ‖ΔΘ.snd‖ ≤ K_xθ ‖ΔΘ‖`. -/
theorem IsLipschitzParamODE.norm_paramODEReadout_sub_le_of_prod_bound (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ) (hLx : 0 < L_x)
    (hK_nn : 0 ≤ K_xθ)
    (hK : ∀ ΔΘ : ParamInitLp p ι_x ι_θ, L_x * ‖ΔΘ.fst‖ + L_θ * ‖ΔΘ.snd‖ ≤ K_xθ * ‖ΔΘ‖)
    {Θ₁ Θ₂ : ParamInitLp p ι_x ι_θ} (hΘ₁ : Θ₁ ∈ paramInitSet p Ω_x Ω_θ)
    (hΘ₂ : Θ₂ ∈ paramInitSet p Ω_x Ω_θ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖paramODEReadout p h x Θ₁ t - paramODEReadout p h x Θ₂ t‖ ≤
      (L_h * ((K_xθ / L_x) * (Real.exp (L_x * T) - 1) + 1) + L_hθ) * ‖Θ₁ - Θ₂‖ := by
  obtain ⟨hx₁, hθ₁⟩ := mem_paramInitSet_iff.mp hΘ₁; obtain ⟨hx₂, hθ₂⟩ := mem_paramInitSet_iff.mp hΘ₂
  have htraj := hsys.norm_traj_sub_le hLx hx₁ hx₂ hθ₁ hθ₂ ht
  have hfst : ‖Θ₁.fst - Θ₂.fst‖ ≤ ‖Θ₁ - Θ₂‖ := norm_fst_le_paramInitLp hp (Θ₁ - Θ₂)
  have hsnd : ‖Θ₁.snd - Θ₂.snd‖ ≤ ‖Θ₁ - Θ₂‖ := norm_snd_le_paramInitLp hp (Θ₁ - Θ₂)
  have hdiv : (L_x * ‖Θ₁.fst - Θ₂.fst‖ + L_θ * ‖Θ₁.snd - Θ₂.snd‖) / L_x ≤
      (K_xθ / L_x) * ‖Θ₁ - Θ₂‖ := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hK (Θ₁ - Θ₂)) hLx.le
  have hmul := mul_le_mul hdiv
    (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLx.le)) 1)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hLx.le ht.1))) (by positivity)
  have htraj_le : ‖x Θ₁.fst Θ₁.snd t - x Θ₂.fst Θ₂.snd t‖ ≤
      ((K_xθ / L_x) * (Real.exp (L_x * T) - 1) + 1) * ‖Θ₁ - Θ₂‖ := by linarith
  have hx₁S := (hsys.traj_spec hx₁ hθ₁).2.1 t ht; have hx₂S := (hsys.traj_spec hx₂ hθ₂).2.1 t ht
  rw [paramODEReadout_apply, paramODEReadout_apply]
  linarith [norm_sub_le_norm_sub_add_norm_sub (h (x Θ₁.fst Θ₁.snd t) Θ₁.snd)
      (h (x Θ₂.fst Θ₂.snd t) Θ₁.snd) (h (x Θ₂.fst Θ₂.snd t) Θ₂.snd),
    (hsys.norm_readout_sub_left_le hx₁S hx₂S hθ₁).trans
      (mul_le_mul_of_nonneg_left htraj_le hsys.lipschitz_nonneg.2.2.1),
    (hsys.norm_readout_sub_right_le hx₂S hθ₁ hθ₂).trans
      (mul_le_mul_of_nonneg_left hsnd hsys.lipschitz_nonneg.2.2.2)]

private lemma supNormIcc_cluster_sub_le_of_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {d : ℝ}
    (hLx : 0 < L_x) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hF : IsUniformClusterLipschitz F L_p) (hγ : IsIndistinguishableGamma p Ω_x Ω_θ h x τ T γ_τ)
    (hO : IsOptimalClusterError P_T N T F c ε_opt) (hq_T : q_T ∈ P_T)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hq_T_cont : ContinuousOn q_T (Set.Icc 0 T)) {Θ_hat Θ Θ_star : ParamInitLp p ι_x ι_θ}
    (hΘ_hat : Θ_hat ∈ paramInitSet p Ω_x Ω_θ) (hΘ : Θ ∈ paramInitSet p Ω_x Ω_θ)
    (hΘ_star : Θ_star ∈ indistinguishableSet p Ω_x Ω_θ h x Θ τ) (hK_nn : 0 ≤ K_xθ)
    (happrox : supNormIcc 0 T (fun t ↦ q_T t - paramODEReadout p h x Θ t) ≤ δ_T)
    (hK : ∀ ΔΘ : ParamInitLp p ι_x ι_θ, L_x * ‖ΔΘ.fst‖ + L_θ * ‖ΔΘ.snd‖ ≤ K_xθ * ‖ΔΘ‖)
    (hd : ‖Θ_hat - Θ_star‖ ≤ d) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout p h x Θ_hat t) - c t k) ≤ L_p * d *
      (L_h * ((K_xθ / L_x) * (Real.exp (L_x * T) - 1) + 1) + L_hθ) + L_p * (γ_τ + δ_T) + ε_opt := by
  let r := paramODEReadout p h x; have hΘs := (mem_indistinguishableSet_iff.mp hΘ_star).1
  obtain ⟨hLp_nn, hF_lip⟩ := isUniformClusterLipschitz_iff.mp hF
  have hc_Θ := hsys.continuousOn_paramODEReadout p hΘ
  have hF_hat_c : ContinuousOn (fun t ↦ F k (r Θ_hat t) - c t k) (Set.Icc 0 T) :=
    (hF.continuousOn_comp k (hsys.continuousOn_paramODEReadout p hΘ_hat)).sub (hc k hk)
  have hF_qT_c : ContinuousOn (fun t ↦ F k (q_T t) - c t k) (Set.Icc 0 T) :=
    (hF.continuousOn_comp k hq_T_cont).sub (hc k hk)
  let C_sys : ℝ := L_h * ((K_xθ / L_x) * (Real.exp (L_x * T) - 1) + 1) + L_hθ
  have hC_nn : 0 ≤ C_sys := by
    have hexp := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hLx.le hsys.T_pos.le))
    have hLh := hsys.lipschitz_nonneg.2.2.1; have hLhθ := hsys.lipschitz_nonneg.2.2.2
    dsimp [C_sys]; positivity
  refine (supNormIcc_le_iff hsys.T_pos.le hF_hat_c).mpr fun t ht ↦ ?_
  have h₁ := (hsys.norm_paramODEReadout_sub_le_of_prod_bound p hp hLx hK_nn hK hΘ_hat hΘs ht).trans
    (mul_le_mul_of_nonneg_left hd hC_nn)
  have h₂ : ‖r Θ_star t - r Θ t‖ ≤ γ_τ := by
    rw [norm_sub_rev]; exact (norm_le_supNormIcc (hc_Θ.sub
      (hsys.continuousOn_paramODEReadout p hΘs)) ht).trans
      ((isIndistinguishableGamma_iff.mp hγ).2 Θ hΘ Θ_star hΘ_star)
  have h₃ : ‖r Θ t - q_T t‖ ≤ δ_T := by
    rw [norm_sub_rev]; exact (norm_le_supNormIcc (hq_T_cont.sub hc_Θ) ht).trans happrox
  have hread_qT : ‖r Θ_hat t - q_T t‖ ≤ C_sys * d + γ_τ + δ_T := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (r Θ_hat t) (r Θ_star t) (q_T t),
      norm_sub_le_norm_sub_add_norm_sub (r Θ_star t) (r Θ t) (q_T t)]
  have hqT_err : |F k (q_T t) - c t k| ≤ ε_opt := by
    simpa only [Real.norm_eq_abs] using (norm_le_supNormIcc hF_qT_c ht).trans
      ((supNormIcc_le_maxClusterSupErr hk T F c q_T).trans
        ((isOptimalClusterError_iff.mp hO).2 q_T hq_T).le)
  rw [Real.norm_eq_abs]; linarith [(hF_lip k _ _).trans (mul_le_mul_of_nonneg_left hread_qT hLp_nn),
    abs_sub_le (F k (r Θ_hat t)) (F k (q_T t)) (c t k)]

/-- Unified $L^p$ extrapolation bound on `[0, T]` from a `[0, τ]` fit (`0 ≤ τ ≤ T`, `0 < L_x`). -/
theorem extrapolation_error_bound_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Θ_hat : ParamInitLp p ι_x ι_θ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hLx : 0 < L_x)
    (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hinf : IsParamInferableAt p Ω_x Ω_θ h x τ Θ_hat β) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) (hγ : IsIndistinguishableGamma p Ω_x Ω_θ h x τ T γ_τ)
    (hδ : IsApproxLooseness p Ω_x Ω_θ h x P_T T δ_T) (hO : IsOptimalClusterError P_T N T F c ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hq_T_cont : ∀ q ∈ P_T, ContinuousOn q (Set.Icc 0 T)) (hΘ_hat : Θ_hat ∈ paramInitSet p Ω_x Ω_θ)
    (hq_τ : q_τ ∈ P_τ) (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ))
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout p h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ + δ_T ≤ β r) (hK_nn : 0 ≤ K_xθ)
    (hK : ∀ ΔΘ : ParamInitLp p ι_x ι_θ, L_x * ‖ΔΘ.fst‖ + L_θ * ‖ΔΘ.snd‖ ≤ K_xθ * ‖ΔΘ‖)
    (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout p h x Θ_hat t) - c t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ + δ_T) * (L_h * ((K_xθ / L_x) * (Real.exp (L_x * T) - 1) + 1) +
        L_hθ) + L_p * (γ_τ + δ_T) + ε_opt := by
  obtain ⟨q_T, hq_T⟩ := (isOptimalClusterError_iff.mp hO).1
  obtain ⟨Θ, hΘ, happrox⟩ := (isApproxLooseness_iff.mp hδ).2 q_T hq_T
  obtain ⟨_, Θ_star, hΘ_star, hd⟩ := infDist_indistinguishableSet_le_pseudoInv p hp hτ0 hτT hsys
    hΔ hq_τ hq_T hq_τ_cont (hq_T_cont q_T hq_T) hΘ_hat hΘ hinf hfit happrox hrange
  exact supNormIcc_cluster_sub_le_of_witness p hp hLx hsys hF hγ hO hq_T hc (hq_T_cont q_T hq_T)
    hΘ_hat hΘ hΘ_star hK_nn happrox hK hd hk

/-- Sharp Euclidean (`ParamInitEuclid`, `p = 2`) extrapolation bound on `[0, T]`. -/
theorem extrapolation_error_bound_euclid {Θ_hat : ParamInitEuclid ι_x ι_θ} (hτ0 : 0 ≤ τ)
    (hτT : τ ≤ T) (hLx : 0 < L_x) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hinf : IsParamInferableAt 2 Ω_x Ω_θ h x τ Θ_hat β) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) (hγ : IsIndistinguishableGamma 2 Ω_x Ω_θ h x τ T γ_τ)
    (hδ : IsApproxLooseness 2 Ω_x Ω_θ h x P_T T δ_T) (hO : IsOptimalClusterError P_T N T F c ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hq_T_cont : ∀ q ∈ P_T, ContinuousOn q (Set.Icc 0 T)) (hΘ_hat : Θ_hat ∈ paramInitSet 2 Ω_x Ω_θ)
    (hq_τ : q_τ ∈ P_τ) (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ))
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 2 h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ + δ_T ≤ β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 2 h x Θ_hat t) - c t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ + δ_T) * (L_h * ((Real.sqrt (L_x ^ 2 + L_θ ^ 2) / L_x) *
        (Real.exp (L_x * T) - 1) + 1) + L_hθ) + L_p * (γ_τ + δ_T) + ε_opt :=
  extrapolation_error_bound_lp 2 (by norm_num) hτ0 hτT hLx hsys hinf hF hΔ hγ hδ hO hc hq_T_cont
    hΘ_hat hq_τ hq_τ_cont hfit hrange (Real.sqrt_nonneg _)
    (mul_norm_fst_add_mul_norm_snd_le_euclid hLx.le hsys.lipschitz_nonneg.2.1) hk

/-- Worst-cluster supremum form of `extrapolation_error_bound_euclid` across `1 ≤ k ≤ N`. -/
theorem maxClusterSupErr_extrapolation_bound_euclid {Θ_hat : ParamInitEuclid ι_x ι_θ} (hN : 1 ≤ N)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hLx : 0 < L_x)
    (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hinf : IsParamInferableAt 2 Ω_x Ω_θ h x τ Θ_hat β) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) (hγ : IsIndistinguishableGamma 2 Ω_x Ω_θ h x τ T γ_τ)
    (hδ : IsApproxLooseness 2 Ω_x Ω_θ h x P_T T δ_T) (hO : IsOptimalClusterError P_T N T F c ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hq_T_cont : ∀ q ∈ P_T, ContinuousOn q (Set.Icc 0 T)) (hΘ_hat : Θ_hat ∈ paramInitSet 2 Ω_x Ω_θ)
    (hq_τ : q_τ ∈ P_τ) (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ))
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 2 h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ + δ_T ≤ β r) :
    maxClusterSupErr N T F c (paramODEReadout 2 h x Θ_hat) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ + δ_T) * (L_h * ((Real.sqrt (L_x ^ 2 + L_θ ^ 2) / L_x) *
        (Real.exp (L_x * T) - 1) + 1) + L_hθ) + L_p * (γ_τ + δ_T) + ε_opt :=
  (maxClusterSupErr_le_iff hN F c _).mpr fun _ hk ↦ extrapolation_error_bound_euclid hτ0 hτT hLx
    hsys hinf hF hΔ hγ hδ hO hc hq_T_cont hΘ_hat hq_τ hq_τ_cont hfit hrange hk

/-- Additive-product (`ParamInitL1`, `p = 1`) extrapolation bound realizing `max L_x L_θ`. -/
theorem extrapolation_error_bound_l1 {Θ_hat : ParamInitL1 ι_x ι_θ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hLx : 0 < L_x) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hinf : IsParamInferableAt 1 Ω_x Ω_θ h x τ Θ_hat β) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ) (hγ : IsIndistinguishableGamma 1 Ω_x Ω_θ h x τ T γ_τ)
    (hδ : IsApproxLooseness 1 Ω_x Ω_θ h x P_T T δ_T) (hO : IsOptimalClusterError P_T N T F c ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hq_T_cont : ∀ q ∈ P_T, ContinuousOn q (Set.Icc 0 T)) (hΘ_hat : Θ_hat ∈ paramInitSet 1 Ω_x Ω_θ)
    (hq_τ : q_τ ∈ P_τ) (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ))
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 1 h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ + δ_T ≤ β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 1 h x Θ_hat t) - c t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ + δ_T) * (L_h * ((max L_x L_θ / L_x) *
        (Real.exp (L_x * T) - 1) + 1) + L_hθ) + L_p * (γ_τ + δ_T) + ε_opt :=
  extrapolation_error_bound_lp 1 (by norm_num) hτ0 hτT hLx hsys hinf hF hΔ hγ hδ hO hc hq_T_cont
    hΘ_hat hq_τ hq_τ_cont hfit hrange (hLx.le.trans (le_max_left L_x L_θ))
    mul_norm_fst_add_mul_norm_snd_le_l1 hk

/-- Euclidean extrapolation bound for `MonotoneOn β (Set.Ici 0)` via `upperPseudoInv`. -/
theorem extrapolation_error_bound_euclid_monotone {Θ_hat : ParamInitEuclid ι_x ι_θ} (hτ0 : 0 ≤ τ)
    (hτT : τ ≤ T) (hLx : 0 < L_x) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hβ_mono : MonotoneOn β (Set.Ici 0)) (hβ_inf : ∀ Θ' ∈ paramInitSet 2 Ω_x Ω_θ,
      β (Metric.infDist Θ_hat (indistinguishableSet 2 Ω_x Ω_θ h x Θ' τ)) ≤
        supNormIcc 0 τ (fun t ↦ paramODEReadout 2 h x Θ_hat t - paramODEReadout 2 h x Θ' t))
    (hF : IsUniformClusterLipschitz F L_p) (hΔ : IsExtrapolationDelta P_τ P_T τ Δ_τ)
    (hγ : IsIndistinguishableGamma 2 Ω_x Ω_θ h x τ T γ_τ)
    (hδ : IsApproxLooseness 2 Ω_x Ω_θ h x P_T T δ_T) (hO : IsOptimalClusterError P_T N T F c ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hq_T_cont : ∀ q ∈ P_T, ContinuousOn q (Set.Icc 0 T)) (hΘ_hat : Θ_hat ∈ paramInitSet 2 Ω_x Ω_θ)
    (hq_τ : q_τ ∈ P_τ) (hq_τ_cont : ContinuousOn q_τ (Set.Icc 0 τ))
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 2 h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ + δ_T < β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 2 h x Θ_hat t) - c t k) ≤
      L_p * upperPseudoInv β (ε_τ + Δ_τ + δ_T) * (L_h * ((Real.sqrt (L_x ^ 2 + L_θ ^ 2) / L_x) *
        (Real.exp (L_x * T) - 1) + 1) + L_hθ) + L_p * (γ_τ + δ_T) + ε_opt := by
  obtain ⟨q_T, hq_T⟩ := (isOptimalClusterError_iff.mp hO).1
  obtain ⟨Θ, hΘ, happrox⟩ := (isApproxLooseness_iff.mp hδ).2 q_T hq_T
  obtain ⟨_, Θ_star, hΘ_star, hd⟩ := infDist_indistinguishableSet_le_upperPseudoInv 2 (by norm_num)
    hτ0 hτT hsys hΔ hq_τ hq_T hq_τ_cont (hq_T_cont q_T hq_T) hΘ_hat hΘ hβ_mono hβ_inf hfit happrox
    hrange
  exact supNormIcc_cluster_sub_le_of_witness 2 (by norm_num) hLx hsys hF hγ hO hq_T hc
    (hq_T_cont q_T hq_T) hΘ_hat hΘ hΘ_star (Real.sqrt_nonneg _) happrox
    (mul_norm_fst_add_mul_norm_snd_le_euclid hLx.le hsys.lipschitz_nonneg.2.1) hd hk

/-- Simplified Euclidean extrapolation bound (`δ_T = 0`) for `exactParamClass 2`. -/
theorem extrapolation_error_bound_exact_euclid {Θ_hat : ParamInitEuclid ι_x ι_θ} (hτ0 : 0 ≤ τ)
    (hτT : τ ≤ T) (hLx : 0 < L_x) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hinf : IsParamInferableAt 2 Ω_x Ω_θ h x τ Θ_hat β) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta (bestParamSet (exactParamClass 2 Ω_x Ω_θ h x τ) N τ F c)
      (bestParamSet (exactParamClass 2 Ω_x Ω_θ h x T) N T F c) τ Δ_τ)
    (hγ : IsIndistinguishableGamma 2 Ω_x Ω_θ h x τ T γ_τ)
    (hO : IsOptimalClusterError (bestParamSet (exactParamClass 2 Ω_x Ω_θ h x T) N T F c) N T F c
      ε_opt) (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hΘ_hat : Θ_hat ∈ paramInitSet 2 Ω_x Ω_θ)
    (hq_τ : q_τ ∈ bestParamSet (exactParamClass 2 Ω_x Ω_θ h x τ) N τ F c)
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 2 h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ ≤ β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 2 h x Θ_hat t) - c t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ) * (L_h * ((Real.sqrt (L_x ^ 2 + L_θ ^ 2) / L_x) *
        (Real.exp (L_x * T) - 1) + 1) + L_hθ) + L_p * γ_τ + ε_opt := by
  simpa only [add_zero] using extrapolation_error_bound_euclid hτ0 hτT hLx hsys hinf hF hΔ hγ
    (isApproxLooseness_zero_exactParamClass 2 hsys.T_pos.le le_rfl
      fun _ hq ↦ (mem_bestParamSet_iff.mp hq).1) hO hc
    (fun _ hq ↦ (mem_exactParamClass_iff.mp (mem_bestParamSet_iff.mp hq).1).1) hΘ_hat hq_τ
    (mem_exactParamClass_iff.mp (mem_bestParamSet_iff.mp hq_τ).1).1 hfit
    (by simpa only [add_zero] using hrange) hk

/-- Simplified additive-product (`ParamInitL1`, `p = 1`) bound (`δ_T = 0`) for `exactParamClass`. -/
theorem extrapolation_error_bound_exact_l1 {Θ_hat : ParamInitL1 ι_x ι_θ} (hτ0 : 0 ≤ τ)
    (hτT : τ ≤ T) (hLx : 0 < L_x) (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hinf : IsParamInferableAt 1 Ω_x Ω_θ h x τ Θ_hat β) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta (bestParamSet (exactParamClass 1 Ω_x Ω_θ h x τ) N τ F c)
      (bestParamSet (exactParamClass 1 Ω_x Ω_θ h x T) N T F c) τ Δ_τ)
    (hγ : IsIndistinguishableGamma 1 Ω_x Ω_θ h x τ T γ_τ)
    (hO : IsOptimalClusterError (bestParamSet (exactParamClass 1 Ω_x Ω_θ h x T) N T F c) N T F c
      ε_opt) (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hΘ_hat : Θ_hat ∈ paramInitSet 1 Ω_x Ω_θ)
    (hq_τ : q_τ ∈ bestParamSet (exactParamClass 1 Ω_x Ω_θ h x τ) N τ F c)
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 1 h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ ≤ β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 1 h x Θ_hat t) - c t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ) * (L_h * ((max L_x L_θ / L_x) *
        (Real.exp (L_x * T) - 1) + 1) + L_hθ) + L_p * γ_τ + ε_opt := by
  simpa only [add_zero] using extrapolation_error_bound_l1 hτ0 hτT hLx hsys hinf hF hΔ hγ
    (isApproxLooseness_zero_exactParamClass 1 hsys.T_pos.le le_rfl
      fun _ hq ↦ (mem_bestParamSet_iff.mp hq).1) hO hc
    (fun _ hq ↦ (mem_exactParamClass_iff.mp (mem_bestParamSet_iff.mp hq).1).1) hΘ_hat hq_τ
    (mem_exactParamClass_iff.mp (mem_bestParamSet_iff.mp hq_τ).1).1 hfit
    (by simpa only [add_zero] using hrange) hk

/-- Simplified Euclidean bound (`δ_T = 0`, `γ_τ = 0`) under `[0, τ]`-to-`[0, T]` identifiability. -/
theorem extrapolation_error_bound_exact_identifiable_euclid {Θ_hat : ParamInitEuclid ι_x ι_θ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hLx : 0 < L_x)
    (hsys : IsLipschitzParamODE Ω_x S_x Ω_θ T f h x L_x L_θ L_h L_hθ)
    (hinf : IsParamInferableAt 2 Ω_x Ω_θ h x τ Θ_hat β) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta (bestParamSet (exactParamClass 2 Ω_x Ω_θ h x τ) N τ F c)
      (bestParamSet (exactParamClass 2 Ω_x Ω_θ h x T) N T F c) τ Δ_τ)
    (hident : ∀ Θ₁ ∈ paramInitSet 2 Ω_x Ω_θ, ∀ Θ₂ ∈ indistinguishableSet 2 Ω_x Ω_θ h x Θ₁ τ,
      Θ₂ ∈ indistinguishableSet 2 Ω_x Ω_θ h x Θ₁ T)
    (hO : IsOptimalClusterError (bestParamSet (exactParamClass 2 Ω_x Ω_θ h x T) N T F c) N T F c
      ε_opt) (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ c t k) (Set.Icc 0 T))
    (hΘ_hat : Θ_hat ∈ paramInitSet 2 Ω_x Ω_θ)
    (hq_τ : q_τ ∈ bestParamSet (exactParamClass 2 Ω_x Ω_θ h x τ) N τ F c)
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 2 h x Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ ≤ β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 2 h x Θ_hat t) - c t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ) * (L_h * ((Real.sqrt (L_x ^ 2 + L_θ ^ 2) / L_x) *
        (Real.exp (L_x * T) - 1) + 1) + L_hθ) + ε_opt := by
  simpa only [mul_zero, add_zero] using extrapolation_error_bound_exact_euclid hτ0 hτT hLx hsys
    hinf hF hΔ (isIndistinguishableGamma_zero_of_subset 2 hsys.T_pos.le hident) hO hc hΘ_hat hq_τ
    hfit hrange hk

end ParameterAndGeneralBounds

/-! ### 4. Concrete Euclidean Counterexample to the Literal `max L_x L_θ` Formula -/

private noncomputable def ceField (x θ : EuclideanSpace ℝ (Fin 1)) := x + θ
private noncomputable def ceTraj (x₀ θ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) := Real.exp t • x₀ + (Real.exp t - 1) • θ
private noncomputable def ceReadout (x θ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 else θ 0
private noncomputable def ceScaling (_k : ℕ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖q‖ + 1
private noncomputable def ceHalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
private noncomputable def ceThetaHat : ParamInitEuclid (Fin 1) (Fin 1) :=
  WithLp.toLp 2 (ceHalf, ceHalf)
private noncomputable abbrev ceBall1 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
private noncomputable abbrev ceBestSet (τ : ℝ) : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
  bestParamSet (exactParamClass 2 ceBall1 ceBall1 ceReadout ceTraj τ) 1 τ ceScaling
    (fun _ k ↦ monodisperseInit k)
private lemma norm_euclid_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma norm_sq_euclid_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]
private lemma ceReadout_ceThetaHat (t : ℝ) :
    paramODEReadout 2 ceReadout ceTraj ceThetaHat t 0 = Real.exp t - 1 / 2 ∧
      paramODEReadout 2 ceReadout ceTraj ceThetaHat t 1 = 1 / 2 := by
  rw [paramODEReadout_apply]
  exact ⟨by change Real.exp t * (1 / 2) + (Real.exp t - 1) * (1 / 2) = _; ring, rfl⟩
private lemma exp_one_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 := by
  have hprod : Real.exp (1 / 10) * Real.exp (-1 / 10) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 10), Real.add_one_le_exp (-1 / 10), hprod]
private lemma isUniformClusterLipschitz_ceScaling : IsUniformClusterLipschitz ceScaling 1 :=
  isUniformClusterLipschitz_iff.mpr
    ⟨zero_le_one, fun _ q₁ q₂ ↦ by simpa [ceScaling] using abs_norm_sub_norm_le q₁ q₂⟩
private lemma isLipschitzParamODE_ce : IsLipschitzParamODE ceBall1
    (Metric.closedBall 0 (2 * Real.exp 4)) ceBall1 4 ceField ceReadout ceTraj 1 1 1 1 := by
  rw [isLipschitzParamODE_def]; refine ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall,
    Metric.isClosed_closedBall, Metric.isBounded_closedBall, by norm_num,
    Metric.isClosed_closedBall, fun x₀ hx₀ θ hθ ↦ ⟨by simp [ceTraj], fun t ht ↦ ?_, fun t _ ↦ ?_⟩,
    zero_le_one, zero_le_one, zero_le_one, zero_le_one, fun _ _ _ _ _ _ ↦ by simp [ceField],
    fun _ _ _ _ _ _ ↦ by simp [ceField], ?_, ?_⟩
  · dsimp only [ceTraj]; rw [mem_closedBall_zero_iff] at hx₀ hθ ⊢
    have htri := (norm_add_le (Real.exp t • x₀) ((Real.exp t - 1) • θ)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg t),
              Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht.1))])
    nlinarith [norm_nonneg x₀, norm_nonneg θ, Real.exp_pos t, Real.exp_le_exp.mpr ht.2]
  · exact ((((Real.hasDerivAt_exp t).smul_const x₀).add
      (((Real.hasDerivAt_exp t).sub_const 1).smul_const θ)).hasDerivWithinAt).congr_deriv
      (by ext i; simp [ceField, ceTraj]; ring)
  · intro x₁ _ x₂ _ _ _; rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_euclid_fin2, norm_euclid_fin1, sq_abs]; simp [ceReadout]
  · intro _ _ θ₁ _ θ₂ _; rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_euclid_fin2, norm_euclid_fin1, sq_abs]; simp [ceReadout]
private lemma norm_ceReadout_zero_sub (Θ Θ' : ParamInitEuclid (Fin 1) (Fin 1)) :
    ‖paramODEReadout 2 ceReadout ceTraj Θ 0 - paramODEReadout 2 ceReadout ceTraj Θ' 0‖ =
      ‖Θ - Θ'‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclid_fin2,
    norm_paramInitEuclid_sq (Θ - Θ'), norm_euclid_fin1, norm_euclid_fin1, sq_abs, sq_abs]
  simp [paramODEReadout_apply, ceReadout, ceTraj]
private lemma bestParamSet_ce_eq_zero_on_Icc {τ : ℝ} (hτ0 : 0 ≤ τ) :
    (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ∈ ceBestSet τ ∧
      maxClusterSupErr 1 τ ceScaling (fun _ k ↦ monodisperseInit k) (fun _ ↦ 0) = 0 ∧
      ∀ q ∈ ceBestSet τ, ∀ t ∈ Set.Icc 0 τ, q t = 0 := by
  let cHat : ℝ → ℕ → ℝ := fun _ k ↦ monodisperseInit k
  have hLipF := isUniformClusterLipschitz_ceScaling
  have h0_b : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ceBall1 := Metric.mem_closedBall_self zero_le_one
  have h0_H : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ∈
      exactParamClass 2 ceBall1 ceBall1 ceReadout ceTraj τ :=
    mem_exactParamClass_iff.mpr ⟨continuousOn_const, 0, mem_paramInitSet_iff.mpr ⟨h0_b, h0_b⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp [paramODEReadout_apply, ceReadout, ceTraj]⟩
  have h1 : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  have h0_err : maxClusterSupErr 1 τ ceScaling cHat (fun _ ↦ 0) = 0 := by
    have hs0 : supNormIcc 0 τ (fun t ↦ ceScaling 1 (0 : EuclideanSpace ℝ (Fin 2)) - cHat t 1) = 0 :=
      (supNormIcc_congr (fun _ _ ↦ by simp [ceScaling, cHat])).trans (supNormIcc_zero hτ0)
    refine le_antisymm ((maxClusterSupErr_le_iff le_rfl ceScaling cHat _).mpr fun k hk ↦ ?_)
      (hs0.symm.trans_le (supNormIcc_le_maxClusterSupErr h1 τ ceScaling cHat _))
    have hk1 : k = 1 := Finset.mem_singleton.mp (by rwa [Finset.Icc_self] at hk)
    subst hk1; exact hs0.le
  have h0_P : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ∈ ceBestSet τ :=
    mem_bestParamSet_iff.mpr ⟨h0_H, fun v hv ↦ h0_err.trans_le ((supNormIcc_nonneg hτ0
      ((hLipF.continuousOn_comp 1 (mem_exactParamClass_iff.mp hv).1).sub continuousOn_const)).trans
      (supNormIcc_le_maxClusterSupErr h1 τ ceScaling cHat v))⟩
  refine ⟨h0_P, h0_err, fun q hq t ht ↦ norm_le_zero_iff.mp ?_⟩
  have hcq : ContinuousOn (fun s ↦ ceScaling 1 (q s) - cHat s 1) (Set.Icc 0 τ) :=
    (hLipF.continuousOn_comp 1 (mem_exactParamClass_iff.mp (mem_bestParamSet_iff.mp hq).1).1).sub
      continuousOn_const
  simpa only [Real.norm_eq_abs, ceScaling, cHat, monodisperseInit_one, add_sub_cancel_right,
    abs_norm] using (norm_le_supNormIcc hcq ht).trans ((supNormIcc_le_maxClusterSupErr h1 τ
      ceScaling cHat q).trans ((maxClusterSupErr_eq_of_mem_bestParamSet hq h0_P).trans h0_err).le)

/-- Concrete Euclidean counterexample on `ParamInitEuclid (Fin 1) (Fin 1)` coupled to the exact
`N = 1` monomer-source Smoluchowski solution (`cHat _ k = monodisperseInit k`) satisfying all
standing hypotheses while strictly exceeding the literal `max L_x L_θ` formula. -/
theorem exists_euclid_counterexample_literal_extrapolation_bound :
    let cHat : ℝ → ℕ → ℝ := fun _ k ↦ monodisperseInit k
    ∃ (Ω_x S_x Ω_θ : Set (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (Θ_hat : ParamInitEuclid (Fin 1) (Fin 1))
      (q_τ : ℝ → EuclideanSpace ℝ (Fin 2)) (ε_τ : ℝ),
      let P_τ := bestParamSet (exactParamClass 2 Ω_x Ω_θ h x (1 / 10)) 1 (1 / 10) F cHat
      let P_T := bestParamSet (exactParamClass 2 Ω_x Ω_θ h x 4) 1 4 F cHat
      Ω_x.Nonempty ∧ Ω_θ.Nonempty ∧ (∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)), 0 ≤ F k v) ∧
      IsTruncSourceSmoluchowskiSolOn unitDiscreteKernel 1 cHat 4 ∧
      IsLipschitzParamODE Ω_x S_x Ω_θ 4 f h x 1 1 1 1 ∧
      IsParamInferableOn 2 Ω_x Ω_θ h x (1 / 10) (fun _ r ↦ r) ∧
      IsUniformClusterLipschitz F 1 ∧ IsExtrapolationDelta P_τ P_T (1 / 10) 0 ∧
      IsIndistinguishableGamma 2 Ω_x Ω_θ h x (1 / 10) 4 0 ∧
      IsApproxLooseness 2 Ω_x Ω_θ h x P_T 4 0 ∧ IsOptimalClusterError P_T 1 4 F cHat 0 ∧
      Θ_hat ∈ paramInitSet 2 Ω_x Ω_θ ∧ q_τ ∈ P_τ ∧ 0 < ε_τ ∧
      supNormIcc 0 (1 / 10) (fun t ↦ q_τ t - paramODEReadout 2 h x Θ_hat t) ≤ ε_τ ∧
      pseudoInv (fun r ↦ r) (ε_τ + 0 + 0) = ε_τ ∧ 1 * pseudoInv (fun r ↦ r) (ε_τ + 0 + 0) *
        (1 * ((max (1 : ℝ) 1 / 1) * (Real.exp (1 * 4) - 1) + 1) + 1) + 1 * (0 + 0) + 0 <
        supNormIcc 0 4 (fun t ↦ F 1 (paramODEReadout 2 h x Θ_hat t) - cHat t 1) := by
  intro cHat; let rHat := paramODEReadout 2 ceReadout ceTraj ceThetaHat
  let q_τ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let ε_τ := supNormIcc 0 (1 / 10) fun t ↦ q_τ t - rHat t
  refine ⟨ceBall1, Metric.closedBall 0 (2 * Real.exp 4), ceBall1, ceField, ceReadout, ceTraj,
    ceScaling, ceThetaHat, q_τ, ε_τ, ?_⟩
  dsimp only; have hsys := isLipschitzParamODE_ce; have hLipF := isUniformClusterLipschitz_ceScaling
  have hPτ := bestParamSet_ce_eq_zero_on_Icc (τ := 1 / 10) (by norm_num)
  have hPT := bestParamSet_ce_eq_zero_on_Icc (τ := 4) (by norm_num)
  have hhalf : ceHalf ∈ ceBall1 := by
    rw [mem_closedBall_zero_iff, norm_euclid_fin1]; change |(1 / 2 : ℝ)| ≤ 1; norm_num
  have hΘ_hat_mem : ceThetaHat ∈ paramInitSet 2 ceBall1 ceBall1 :=
    mem_paramInitSet_iff.mpr ⟨hhalf, hhalf⟩
  have hident : ∀ Θ₁ ∈ paramInitSet 2 ceBall1 ceBall1,
      ∀ Θ₂ ∈ indistinguishableSet 2 ceBall1 ceBall1 ceReadout ceTraj Θ₁ (1 / 10),
        Θ₂ ∈ indistinguishableSet 2 ceBall1 ceBall1 ceReadout ceTraj Θ₁ 4 := fun Θ₁ hΘ₁ Θ₂ hΘ₂ ↦ by
    have h0 := (mem_indistinguishableSet_iff.mp hΘ₂).2 0 ⟨le_rfl, by norm_num⟩
    have hn : ‖Θ₁ - Θ₂‖ = 0 := by rw [← norm_ceReadout_zero_sub, h0, sub_self, norm_zero]
    rw [← sub_eq_zero.mp (norm_eq_zero.mp hn)]; exact self_mem_indistinguishableSet hΘ₁ 4
  have hsub_τ : Set.Icc 0 (1 / 10 : ℝ) ⊆ Set.Icc 0 4 := Set.Icc_subset_Icc_right (by norm_num)
  have hinf : IsParamInferableOn 2 ceBall1 ceBall1 ceReadout ceTraj (1 / 10) (fun _ r ↦ r) :=
    isParamInferableOn_iff.mpr fun Θ hΘ ↦ isParamInferableAt_iff.mpr
      ⟨fun _ _ _ _ h ↦ h, fun _ hr ↦ hr, fun Θ' hΘ' ↦
        (Metric.infDist_le_dist_of_mem (self_mem_indistinguishableSet hΘ' (1 / 10))).trans (by
          rw [dist_eq_norm, ← norm_ceReadout_zero_sub]
          exact norm_le_supNormIcc (((hsys.continuousOn_paramODEReadout 2 hΘ).mono hsub_τ).sub
            ((hsys.continuousOn_paramODEReadout 2 hΘ').mono hsub_τ)) ⟨le_rfl, by norm_num⟩)⟩
  have hΔ : IsExtrapolationDelta (ceBestSet (1 / 10)) (ceBestSet 4) (1 / 10) 0 :=
    isExtrapolationDelta_iff.mpr ⟨le_rfl, fun q₁ hq₁ q₂ hq₂ ↦ by
      rw [supNormIcc_congr (ψ₂ := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) fun t ht ↦ by
        dsimp only; rw [hPτ.2.2 q₁ hq₁ t ht, hPT.2.2 q₂ hq₂ t (hsub_τ ht), sub_self],
        supNormIcc_zero (by norm_num)]⟩
  have hopt : IsOptimalClusterError (ceBestSet 4) 1 4 ceScaling cHat 0 :=
    isOptimalClusterError_iff.mpr
      ⟨⟨_, hPT.1⟩, fun q hq ↦ (maxClusterSupErr_eq_of_mem_bestParamSet hq hPT.1).trans hPT.2.1⟩
  have hc_diff : ContinuousOn (fun t ↦ q_τ t - rHat t) (Set.Icc 0 (1 / 10)) :=
    continuousOn_const.sub ((hsys.continuousOn_paramODEReadout 2 hΘ_hat_mem).mono hsub_τ)
  have hε_pos : 0 < ε_τ := by
    have hle := PiLp.norm_apply_le (q_τ 0 - rHat 0) 0
    simp only [Real.norm_eq_abs, q_τ, rHat, PiLp.sub_apply, PiLp.zero_apply,
      (ceReadout_ceThetaHat 0).1, Real.exp_zero] at hle
    linarith [abs_neg (1 / 2 : ℝ), hle.trans (norm_le_supNormIcc hc_diff ⟨le_rfl, by norm_num⟩)]
  have hε_le : ε_τ ≤ 8 / 9 := (supNormIcc_le_iff (by norm_num) hc_diff).mpr fun t ht ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_euclid_fin2]
    simp only [q_τ, rHat, PiLp.sub_apply, PiLp.zero_apply, (ceReadout_ceThetaHat t).1,
      (ceReadout_ceThetaHat t).2]
    nlinarith [Real.one_le_exp ht.1, (Real.exp_le_exp.mpr ht.2).trans exp_one_tenth_le]
  have hpseudo : pseudoInv (fun r ↦ r) (ε_τ + 0 + 0) = ε_τ := by
    rw [add_zero, add_zero]
    exact pseudoInv_apply_of_strictMonoOn (β := fun r ↦ r) (fun _ _ _ _ h ↦ h) hε_pos.le
  have herr_ge : Real.exp 4 - 1 / 2 ≤ supNormIcc 0 4 (fun t ↦ ceScaling 1 (rHat t) - cHat t 1) := by
    have hc4 : ContinuousOn (fun t ↦ ceScaling 1 (rHat t) - cHat t 1) (Set.Icc 0 4) :=
      (hLipF.continuousOn_comp 1 (hsys.continuousOn_paramODEReadout 2 hΘ_hat_mem)).sub
        continuousOn_const
    have h4 := norm_le_supNormIcc hc4 ⟨by norm_num, le_rfl⟩
    have h4_eq : ‖ceScaling 1 (rHat 4) - cHat 4 1‖ = ‖rHat 4‖ := by simp [ceScaling, cHat]
    rw [h4_eq] at h4; have h4_ge := PiLp.norm_apply_le (rHat 4) 0
    simp only [Real.norm_eq_abs, rHat, (ceReadout_ceThetaHat 4).1] at h4_ge
    exact (le_abs_self _).trans (h4_ge.trans h4)
  have hstrict : 1 * pseudoInv (fun r ↦ r) (ε_τ + 0 + 0) *
      (1 * ((max (1 : ℝ) 1 / 1) * (Real.exp (1 * 4) - 1) + 1) + 1) + 1 * (0 + 0) + 0 <
      supNormIcc 0 4 (fun t ↦ ceScaling 1 (rHat t) - cHat t 1) := by
    have hp := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) 4
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; rw [hpseudo, max_self]
    have hsimp : 1 * ε_τ * (1 * ((1 / 1) * (Real.exp (1 * 4) - 1) + 1) + 1) + 1 * (0 + 0) + 0 =
        ε_τ * (Real.exp 4 + 1) := by rw [one_mul (4 : ℝ)]; ring
    linarith [mul_le_mul_of_nonneg_right hε_le (by linarith [Real.exp_pos 4] : 0 ≤ Real.exp 4 + 1)]
  exact ⟨Metric.nonempty_closedBall.mpr zero_le_one, Metric.nonempty_closedBall.mpr zero_le_one,
    fun _ _ ↦ by dsimp [ceScaling]; positivity,
    isTruncSourceSmoluchowskiSolOn_unit_monodisperseInit 4, hsys, hinf, hLipF, hΔ,
    isIndistinguishableGamma_zero_of_subset 2 (by norm_num) hident,
    isApproxLooseness_zero_exactParamClass 2 (by norm_num) le_rfl
      (fun _ hq ↦ (mem_bestParamSet_iff.mp hq).1),
    hopt, hΘ_hat_mem, hPτ.1, hε_pos, le_rfl, hpseudo, hstrict⟩

end Papers.arxiv_2312_06857
