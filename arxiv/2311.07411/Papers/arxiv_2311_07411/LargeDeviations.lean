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

public import Papers.arxiv_2311_07411.LimitingLMGF

/-!
# Large Deviation Upper Bound, Contraction Principle, and Policy Parametrizations

This module formalizes Section 4 (Theorem 2) and Section 5 (Theorem 3, Corollary 1, and the
power-$p$ escort specialization) of Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on
Policy Gradient Algorithms* (`arXiv:2311.07411v1`, `mainVDec9.tex`, lines 588–648), under
standard Lean axioms:

1. **Fenchel–Legendre rate function (`limitingRateFn`)**: defines $I = \Psi^\star$ for the
   limiting LMGF functional $\Psi = \mathrm{limitingLMGF}$ and proves lower semicontinuity,
   convexity, good rate function status (`IsGoodRateFunction`), $I(0) = 0$, and strict positivity
   $I(x) > 0$ for all $x \ne 0$.
2. **Theorem 2 (`spg_conditioned_ldp_upper_bound`, `spg_highProb_ldp_upper_bound`)**: combines
   Theorem 1 (`limitingLMGF_upper_bound`) with `EuclideanGartnerEllis` to obtain exponential
   tightness and the large deviation principle upper bound for the row-centered iterates
   $\Delta_t = P_0 \theta_t - \theta^\star_\tau$ (and shifted $P_0 \theta_t$) conditioned on the
   global uniform Polyak–Łojasiewicz event $E_\mu$, with positive exponential decay rate off closed
   sets missing $\theta^\star_\tau$.
3. **Theorem 3 (`contraction_goodRateFunction`, `contraction_goodRateFunction_subset`,
   `contractedRate_eq_zero_iff_of_unique_zero`)**: contraction principle preserving goodness and
   unique-zero uniqueness under continuous maps.
4. **Corollary 1 (`spg_contraction_ldp_upper_bound`, `spg_escort_contraction_ldp_upper_bound`)**:
   pushes the LDP upper bound forward through any continuous map $f$, and specializes to the
   power-$p$ ($p \ge 1$) escort parametrization $\omega_t = \exp(P_0 \theta_t / p)$ preserving
   softmax policies.

## Main declarations

- `Papers.arxiv_2311_07411.limitingRateFn`,
  `Papers.arxiv_2311_07411.isGoodRateFunction_limitingRateFn`,
  `Papers.arxiv_2311_07411.limitingRateFn_eq_zero_iff`.
- `Papers.arxiv_2311_07411.spg_conditioned_ldp_upper_bound`,
  `Papers.arxiv_2311_07411.spg_highProb_ldp_upper_bound`.
- `Papers.arxiv_2311_07411.contraction_goodRateFunction`,
  `Papers.arxiv_2311_07411.contraction_goodRateFunction_subset`,
  `Papers.arxiv_2311_07411.contractedRate_eq_zero_iff_of_unique_zero`.
- `Papers.arxiv_2311_07411.spg_contraction_ldp_upper_bound`,
  `Papers.arxiv_2311_07411.spg_contraction_shift_ldp_upper_bound`,
  `Papers.arxiv_2311_07411.escortParamFromResidual`,
  `Papers.arxiv_2311_07411.spg_escort_contraction_ldp_upper_bound`.

## Source correspondence

- `mainVDec9.tex`: Section 4 (`\label{thm:LDP:bound}`, lines
  588–608) and Section 5 (`\label{thm:contraction}`, lines 623–634; escort transformation, lines
  635–639; `\label{cor:beyond}`, lines 640–648).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Limiting Rate Function `I = fenchelLegendre Ψ` -/

section LimitingRateFunction

variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

/-- Fenchel–Legendre conjugate rate function
$I(x) = \sup_{\lambda} \bigl(\langle \lambda, x \rangle - \Psi(\lambda)\bigr)$
associated with the limiting LMGF functional `limitingLMGF` (`mainVDec9.tex`, lines 588, 623–624).
-/
def limitingRateFn {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar x : EuclideanSpace ℝ (S × A)) : ℝ≥0∞ :=
  fenchelLegendre (limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar) x

lemma limitingRateFn_def {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar : EuclideanSpace ℝ (S × A)) :
    limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar =
      fenchelLegendre (limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar) := by
  rfl

@[simp, grind =]
lemma limitingRateFn_apply {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar x : EuclideanSpace ℝ (S × A)) :
    limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar x =
      fenchelLegendre (limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar) x := by
  rfl

/-- Lower semicontinuity of `limitingRateFn`. -/
theorem lowerSemicontinuous_limitingRateFn {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar : EuclideanSpace ℝ (S × A)) :
    LowerSemicontinuous (limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar) :=
  lowerSemicontinuous_fenchelLegendre _

/-- Convexity of `limitingRateFn` over `ℝ≥0`. -/
theorem convexOn_limitingRateFn {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar : EuclideanSpace ℝ (S × A)) :
    ConvexOn ℝ≥0 univ (limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar) :=
  convexOn_fenchelLegendre _

/-- `limitingRateFn` has compact sublevel sets and is therefore a good rate function on
`EuclideanSpace ℝ (S × A)`. -/
theorem isGoodRateFunction_limitingRateFn {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A)))
    (σ η t₀ L₁ L_Λ Δ : ℝ) (θStar : EuclideanSpace ℝ (S × A)) :
    IsGoodRateFunction (limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar) :=
  isGoodRateFunction_fenchelLegendre _

/-- Under standing assumptions, `limitingRateFn` vanishes at the origin. -/
theorem limitingRateFn_zero {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))} [IsMarkovKernel κ]
    {σ η t₀ L₁ L_Λ Δ : ℝ} (hη : 0 ≤ η) (ht₀ : -1 < t₀) (hL₁ : 0 ≤ L₁) (hL_Λ : 0 ≤ L_Λ)
    (hSG : IsSubGaussianNoise κ σ)
    (hzm : ∀ θ : EuclideanSpace ℝ (S × A), Integrable id (κ θ) ∧ ∫ z, z ∂(κ θ) = 0)
    (θStar : EuclideanSpace ℝ (S × A)) :
    limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar 0 = 0 :=
  fenchelLegendre_zero_of_nonneg (limitingLMGF_nonneg P c hγ₀ hγ₁ hτ ρ hρ hμ hη ht₀ hL₁ hL_Λ hSG
    hzm θStar)

/-- Under `IsSubGaussianNoise` and `1 ≤ η * ρ_i` on `rowCenterSubmodule`, `limitingRateFn` is
strictly positive away from `0`. -/
theorem limitingRateFn_pos_of_ne_zero {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ η t₀ L₁ L_Λ Δ : ℝ} (hSG : IsSubGaussianNoise κ σ) (hη : 0 < η)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (θStar : EuclideanSpace ℝ (S × A)) {x : EuclideanSpace ℝ (S × A)} (hx : x ≠ 0) :
    0 < limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar x := by
  obtain ⟨C, hC, hquad⟩ := limitingLMGF_le_sq_of_norm_le_one P c hγ₀ hγ₁ hτ ρ hρ hμ hSG hη
    hη_eig θStar
  exact fenchelLegendre_pos_of_ne_zero ⟨C, hC, 1, zero_lt_one, hquad⟩ hx

/-- Under standing assumptions, `0` is the unique zero of `limitingRateFn`. -/
theorem limitingRateFn_eq_zero_iff {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))} [IsMarkovKernel κ]
    {σ η t₀ L₁ L_Λ Δ : ℝ} (ht₀ : -1 < t₀) (hL₁ : 0 ≤ L₁) (hL_Λ : 0 ≤ L_Λ)
    (hSG : IsSubGaussianNoise κ σ)
    (hzm : ∀ θ : EuclideanSpace ℝ (S × A), Integrable id (κ θ) ∧ ∫ z, z ∂(κ θ) = 0)
    (hη : 0 < η)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (θStar x : EuclideanSpace ℝ (S × A)) :
    limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ κ σ η t₀ L₁ L_Λ Δ θStar x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (limitingRateFn_pos_of_ne_zero P c hγ₀ hγ₁ hτ ρ hρ hμ hSG hη
    hη_eig θStar hx).ne' h,
   fun h ↦ h ▸ limitingRateFn_zero P c hγ₀ hγ₁ hτ ρ hρ hμ hη.le ht₀ hL₁ hL_Λ hSG hzm θStar⟩

end LimitingRateFunction

/-! ### 2. Shared Shift, Infimum, and Set-Closure Helpers -/

section Helpers

private lemma ereal_inv_nat_nonneg (t : ℕ) :
    (0 : EReal) ≤ (((t : ℝ≥0))⁻¹ : EReal) :=
  EReal.inv_nonneg_of_nonneg (EReal.coe_ennreal_nonneg _)

private lemma limsup_shift_nat_ereal (g : ℕ → EReal) :
    limsup (fun t : ℕ ↦ g t) atTop = limsup (fun n : ℕ ↦ g (n + 1)) atTop := by
  have h := congrArg (Filter.limsup g) (Filter.map_add_atTop_eq_nat 1)
  simpa only [Filter.limsup_eq, Filter.eventually_map, Function.comp_def] using h.symm

private lemma limsup_nat_add_one_mul_log (m : ℕ → ℝ≥0∞) :
    limsup (fun t : ℕ ↦ (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (m t)) atTop =
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (m (n + 1))) atTop := by
  rw [limsup_shift_nat_ereal (fun t : ℕ ↦ (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (m t))]
  congr 1
  funext n
  simp only [Nat.cast_add, Nat.cast_one]

private lemma sInf_image_shift_pos_of_unique_zero {E : Type*} [PseudoMetricSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] {I : E → ℝ≥0∞} (hI : IsGoodRateFunction I)
    (hzero : ∀ x, I x = 0 ↔ x = 0) {v₀ : E} {S : Set E} (hv₀ : v₀ ∉ closure S) :
    0 < sInf (I '' {x | x + v₀ ∈ closure S}) := by
  let F : Set E := (fun x ↦ x + v₀) ⁻¹' closure S
  have hF_closed : IsClosed F := isClosed_closure.preimage (continuous_add_const v₀)
  have h0F : (0 : E) ∉ F := by simpa [F, zero_add] using hv₀
  have h0_open : IsOpen Fᶜ := hF_closed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp h0_open 0 h0F
  have hsub : F ⊆ (Metric.ball (0 : E) δ)ᶜ := fun x hx hmem ↦ hball hmem hx
  exact (TauCeti.Probability.sInf_compl_ball_pos_of_unique_zero hI hzero hδ).trans_le
    (sInf_le_sInf (image_mono hsub))

private lemma measure_map_shift_le_closure {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Add E] [ContinuousAdd E]
    {μ : Measure Ω} {Y : Ω → E} (hY : Measurable Y) (v₀ : E) {Θ : Set E}
    (hΘ : MeasurableSet Θ) :
    (μ.map (fun ω ↦ Y ω + v₀)) Θ ≤ (μ.map Y) ((fun x ↦ x + v₀) ⁻¹' closure Θ) := by
  have hshift_cont : Continuous (fun x : E ↦ x + v₀) := continuous_add_const v₀
  have hYshift : Measurable (fun ω ↦ Y ω + v₀) := hshift_cont.measurable.comp hY
  have hF_closed : IsClosed ((fun x ↦ x + v₀) ⁻¹' closure Θ) :=
    isClosed_closure.preimage hshift_cont
  rw [Measure.map_apply hYshift hΘ, Measure.map_apply hY hF_closed.measurableSet]
  exact measure_mono fun ω hω ↦ subset_closure hω

private lemma limsup_map_shift_borel_le {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Add E] [ContinuousAdd E]
    {μ : Measure Ω} {Y : ℕ → Ω → E} (hY : ∀ n, Measurable (Y n)) (v₀ : E)
    {I : E → ℝ≥0∞}
    (hclosed : ∀ F : Set E, IsClosed F →
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y (n + 1))) F))
        atTop ≤ -(↑(sInf (I '' F)) : EReal))
    {Θ : Set E} (hΘ : MeasurableSet Θ) :
    limsup (fun n : ℕ ↦
      (((n + 1 : ℝ≥0))⁻¹ : EReal) *
        ENNReal.log ((μ.map (fun ω ↦ Y (n + 1) ω + v₀)) Θ)) atTop ≤
      -(↑(sInf (I '' {x | x + v₀ ∈ closure Θ})) : EReal) ∧
      limsup (fun t : ℕ ↦
        (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (fun ω ↦ Y t ω + v₀)) Θ))
          atTop ≤ -(↑(sInf (I '' {x | x + v₀ ∈ closure Θ})) : EReal) := by
  let F : Set E := (fun x ↦ x + v₀) ⁻¹' closure Θ
  have hF_closed : IsClosed F := isClosed_closure.preimage (continuous_add_const v₀)
  have hpt : ∀ n : ℕ,
      (((n + 1 : ℝ≥0))⁻¹ : EReal) *
        ENNReal.log ((μ.map (fun ω ↦ Y (n + 1) ω + v₀)) Θ) ≤
        (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y (n + 1))) F) := fun n ↦
    mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_map_shift_le_closure (hY (n + 1)) v₀ hΘ))
      (by simpa only [Nat.cast_add, Nat.cast_one] using ereal_inv_nat_nonneg (n + 1))
  have hbd : limsup (fun n : ℕ ↦
      (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (fun ω ↦ Y (n + 1) ω + v₀)) Θ))
        atTop ≤ -(↑(sInf (I '' F)) : EReal) :=
    (limsup_le_limsup (Eventually.of_forall hpt)).trans (hclosed F hF_closed)
  refine ⟨hbd, ?_⟩
  rw [limsup_nat_add_one_mul_log (fun t ↦ (μ.map (fun ω ↦ Y t ω + v₀)) Θ)]
  exact hbd

private lemma limsup_map_borel_le {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {Y : ℕ → Ω → E} (hY : ∀ n, Measurable (Y n))
    {I : E → ℝ≥0∞}
    (hclosed : ∀ F : Set E, IsClosed F →
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y (n + 1))) F))
        atTop ≤ -(↑(sInf (I '' F)) : EReal))
    {Θ : Set E} (hΘ : MeasurableSet Θ) :
    limsup (fun n : ℕ ↦
      (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y (n + 1))) Θ))
        atTop ≤ -(↑(sInf (I '' closure Θ)) : EReal) ∧
      limsup (fun t : ℕ ↦
        (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y t)) Θ))
          atTop ≤ -(↑(sInf (I '' closure Θ)) : EReal) := by
  have hpt : ∀ n : ℕ,
      (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y (n + 1))) Θ) ≤
        (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y (n + 1))) (closure Θ)) := by
    intro n
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (by simpa only [Nat.cast_add, Nat.cast_one] using ereal_inv_nat_nonneg (n + 1))
    rw [Measure.map_apply (hY (n + 1)) hΘ,
      Measure.map_apply (hY (n + 1)) isClosed_closure.measurableSet]
    exact measure_mono (Set.preimage_mono subset_closure)
  have hbd : limsup (fun n : ℕ ↦
      (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log ((μ.map (Y (n + 1))) Θ))
        atTop ≤ -(↑(sInf (I '' closure Θ)) : EReal) :=
    (limsup_le_limsup (Eventually.of_forall hpt)).trans (hclosed (closure Θ) isClosed_closure)
  refine ⟨hbd, ?_⟩
  rw [limsup_nat_add_one_mul_log (fun t ↦ (μ.map (Y t)) Θ)]
  exact hbd

end Helpers

/-! ### 3. Theorem 2: Large Deviation Upper Bound for Softmax Policy Gradient -/

section Theorem2LDP

private lemma cond_map_spg_ge_data
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ)) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    let ν : ℕ → Measure (EuclideanSpace ℝ (S × A)) := fun n ↦ (prob[|E_μ]).map (ΔSeq (n + 1))
    ∃ (hμ_pos : 0 < μ) (_ : ∀ n : ℕ, IsProbabilityMeasure (ν n)),
      (∀ (n : ℕ) (lam : EuclideanSpace ℝ (S × A)),
        Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (ν n)) ∧
      (∀ lam : EuclideanSpace ℝ (S × A), IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(ν n)))) ∧
      (∀ lam : EuclideanSpace ℝ (S × A), limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(ν n))) atTop ≤
          limitingLMGF P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀ lam) ∧
      IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) ν ∧
      (∀ x : EuclideanSpace ℝ (S × A),
        limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀ x = 0 ↔
          x = 0) := by
  intro θ₀ E_μ ΔSeq ν
  have _ := hZM.isMarkovKernel
  have hE_ne0 : prob E_μ ≠ 0 := fun h0 ↦ by
    have h1 := hE_pos; rw [Measure.real, h0, ENNReal.toReal_zero] at h1; exact lt_irrefl 0 h1
  have _ : IsProbabilityMeasure (prob[|E_μ]) := ProbabilityTheory.cond_isProbabilityMeasure hE_ne0
  have hΔ_meas : ∀ n : ℕ, Measurable (ΔSeq n) := fun n ↦
    measurable_rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ hZM.measurable_init
      hZM.measurable_noise n
  have hprob_ν : ∀ n : ℕ, IsProbabilityMeasure (ν n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hΔ_meas (n + 1)).aemeasurable).mpr inferInstance
  obtain ⟨hμ_pos, ht₀_gt, hη_eig, _, _, _, _, _, _, _, hlimsup_succ⟩ :=
    limitingLMGF_upper_bound P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip hCLMGF hκ_shift hη
      ht₀_pl hE_pos
  have hint_cond : ∀ (n : ℕ) (lam : EuclideanSpace ℝ (S × A)),
      Integrable (fun ω ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, ΔSeq (n + 1) ω⟫_ℝ) (prob[|E_μ]) :=
    fun n lam ↦ integrable_exp_inner_rowCentered_cond P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip
      hη ht₀_pl hE_pos (n + 1) (((n + 1 : ℝ)) • lam)
  have hint_ν : ∀ (n : ℕ) (lam : EuclideanSpace ℝ (S × A)),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (ν n) := fun n lam ↦ by
    refine (integrable_map_measure ?_ (hΔ_meas (n + 1)).aemeasurable).mpr (hint_cond n lam)
    exact (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  have hint_eq : ∀ (n : ℕ) (lam : EuclideanSpace ℝ (S × A)),
      ∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(ν n) =
        ∫ ω, Real.exp ⟪((n + 1 : ℝ)) • lam, ΔSeq (n + 1) ω⟫_ℝ ∂(prob[|E_μ]) := fun n lam ↦
    integral_map (hΔ_meas (n + 1)).aemeasurable
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  have hbdd_ν : ∀ lam : EuclideanSpace ℝ (S × A), IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(ν n))) := by
    intro lam; simp_rw [hint_eq]
    exact isBoundedUnder_cgf_rowCentered_cond P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip hCLMGF
      hκ_shift hη ht₀_pl hE_pos lam
  have hcgf_ν : ∀ lam : EuclideanSpace ℝ (S × A), limsup (fun n : ℕ ↦
      ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(ν n))) atTop ≤
        limitingLMGF P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀ lam := by
    intro lam; simp_rw [hint_eq]; exact hlimsup_succ lam
  refine ⟨hμ_pos, hprob_ν, hint_ν, hbdd_ν, hcgf_ν,
    isExponentiallyTight_of_limsup_cgf_le hint_ν hbdd_ν hcgf_ν, ?_⟩
  exact limitingRateFn_eq_zero_iff P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos ht₀_gt hL₁.le
    hCLMGF.nonneg hSG (fun θ ↦ ⟨hZM.integrable_id θ, hZM.integral_eq_zero θ⟩) hη
    (fun i ↦ (hη_eig i).le) θ₀

/-- **Theorem 2 (`thm:LDP:bound`)**: Conditioned on the global uniform PL event `E_μ`
(`0 < prob.real E_μ`), under Assumptions 1–4 and the step-size threshold `ht₀_pl`, the
row-centered residual sequence `Δ_t = P_0 θ_t - θ^⋆_τ` (and shifted row-centered iterates
`P_0 θ_t`) satisfies an exponential tightness and large deviation principle upper bound with good
rate function `I = limitingRateFn ... θ₀` having unique zero `0`. In particular, for every Borel
set `Θ` with `θ₀ ∉ closure Θ`, the conditioned probability `(prob[|E_μ]) {ω | P_0 (θ_t ω) ∈ Θ}`
decays exponentially with positive rate `0 < sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ})`. -/
theorem spg_conditioned_ldp_upper_bound
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ)) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let ηSeq := spgStepSize η t₀
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    let θProjSeq : ℕ → Ω → EuclideanSpace ℝ (S × A) :=
      fun n ω ↦ rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)
    ∃ hμ_pos : 0 < μ,
      let I := limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
      IsGoodRateFunction I ∧ (∀ x, I x = 0 ↔ x = 0) ∧
      IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (prob[|E_μ]).map (ΔSeq (n + 1))) ∧
      (∀ F : Set (EuclideanSpace ℝ (S × A)), IsClosed F →
        limsup (fun n : ℕ ↦
          (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (ΔSeq (n + 1))) F))
          atTop ≤ -(↑(sInf (I '' F)) : EReal)) ∧
      (∀ Θ : Set (EuclideanSpace ℝ (S × A)), MeasurableSet Θ →
        limsup (fun n : ℕ ↦
          (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (ΔSeq (n + 1))) Θ))
          atTop ≤ -(↑(sInf (I '' closure Θ)) : EReal) ∧
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (ΔSeq t)) Θ))
          atTop ≤ -(↑(sInf (I '' closure Θ)) : EReal) ∧
        limsup (fun n : ℕ ↦
          (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (θProjSeq (n + 1))) Θ))
          atTop ≤ -(↑(sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ})) : EReal) ∧
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (θProjSeq t)) Θ))
          atTop ≤ -(↑(sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ})) : EReal) ∧
        (θ₀ ∉ closure Θ → 0 < sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ}))) := by
  intro θ₀ ηSeq E_μ ΔSeq θProjSeq
  obtain ⟨hμ_pos, hprob_ν, hint_ν, hbdd_ν, hcgf_ν, htight, hzero⟩ :=
    cond_map_spg_ge_data P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip hCLMGF hκ_shift hη ht₀_pl
      hE_pos
  have hI_good : IsGoodRateFunction
      (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀) :=
    isGoodRateFunction_limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ
      θ₀
  have hclosed : ∀ F : Set (EuclideanSpace ℝ (S × A)), IsClosed F →
      limsup (fun n : ℕ ↦
        (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (ΔSeq (n + 1))) F))
        atTop ≤ -(↑(sInf (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁
          L_Λ Δ θ₀ '' F)) : EReal) :=
    fun F hF ↦ limsup_measureReal_isClosed_le_of_isExponentiallyTight hint_ν hbdd_ν hcgf_ν
      htight hF
  have hΔ_meas : ∀ n : ℕ, Measurable (ΔSeq n) := fun n ↦
    measurable_rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ hZM.measurable_init
      hZM.measurable_noise n
  have hproj_eq : ∀ n : ℕ, θProjSeq n = fun ω ↦ ΔSeq n ω + θ₀ := fun n ↦
    funext fun ω ↦ by
      dsimp only [θProjSeq, ΔSeq]
      rw [rowCenteredSpgResidual_apply, sub_add_cancel]
  refine ⟨hμ_pos, hI_good, hzero, htight, hclosed, fun Θ hΘ ↦ ?_⟩
  obtain ⟨hΔ_succ, hΔ_t⟩ := limsup_map_borel_le hΔ_meas hclosed hΘ
  obtain ⟨hP_succ, hP_t⟩ := limsup_map_shift_borel_le hΔ_meas θ₀ hclosed hΘ
  simp_rw [← hproj_eq] at hP_succ hP_t
  exact ⟨hΔ_succ, hΔ_t, hP_succ, hP_t, fun hnot ↦
    sInf_image_shift_pos_of_unique_zero hI_good hzero hnot⟩

/-- **Theorem 2 (`thm:LDP:bound`), high-probability schedule form**: Whenever `0 < ε < 6` and the
global uniform PL event `E_μ` holds with probability at least `1 - ε / 6` (as supplied by Lemma 2
under `√(3 * σ ^ 2 / (2 * ε * Δ)) - 1 ≤ t₀`), `0 < prob.real E_μ` holds automatically and
Theorem 2 applies conditioned on `E_μ`. -/
theorem spg_highProb_ldp_upper_bound
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ ε : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η) (hε₀ : 0 < ε) (hε₆ : ε < 6)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_prob : 1 - ε / 6 ≤ prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ)) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let ηSeq := spgStepSize η t₀
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    let θProjSeq : ℕ → Ω → EuclideanSpace ℝ (S × A) :=
      fun n ω ↦ rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)
    0 < ε ∧ 1 - ε / 6 ≤ prob.real E_μ ∧
    ∃ hμ_pos : 0 < μ,
      let I := limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
      IsGoodRateFunction I ∧ (∀ x, I x = 0 ↔ x = 0) ∧
      IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (prob[|E_μ]).map (ΔSeq (n + 1))) ∧
      (∀ Θ : Set (EuclideanSpace ℝ (S × A)), MeasurableSet Θ →
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (ΔSeq t)) Θ))
          atTop ≤ -(↑(sInf (I '' closure Θ)) : EReal) ∧
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (θProjSeq t)) Θ))
          atTop ≤ -(↑(sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ})) : EReal) ∧
        (θ₀ ∉ closure Θ → 0 < sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ}))) := by
  have hE_pos : 0 < prob.real (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ) := by
    linarith
  obtain ⟨hμ_pos, hI, hzero, htight, _, hborel⟩ := spg_conditioned_ldp_upper_bound P c hγ₀ hγ₁ hτ
    ρ hWarm hZM hSG hL₁ hLip hCLMGF hκ_shift hη ht₀_pl hE_pos
  refine ⟨hε₀, hE_prob, hμ_pos, hI, hzero, htight, fun Θ hΘ ↦ ?_⟩
  obtain ⟨_, hΔ_t, _, hP_t, hpos⟩ := hborel Θ hΘ
  exact ⟨hΔ_t, hP_t, hpos⟩

end Theorem2LDP

/-! ### 4. Theorem 3 (Contraction Principle) and Corollary 1 (Beyond Softmax) -/

section Theorem3AndCorollary1

/-- **Theorem 3 (`thm:contraction`)**: Continuous pushforward `contractedRate f I` of a good rate
function `I : X → ℝ≥0∞` into a Hausdorff space `Y` is a good rate function. -/
theorem contraction_goodRateFunction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f) :
    IsGoodRateFunction (contractedRate f I) :=
  hI.contractedRate hf

/-- **Theorem 3 (`thm:contraction`) on Euclidean subsets**: Exact subset version matching
`mainVDec9.tex`, lines 626–634, for `U ⊆ EuclideanSpace ℝ ι`, `W ⊆ EuclideanSpace ℝ κ`, and
continuous `f : U → W`. -/
theorem contraction_goodRateFunction_subset {ι κ : Type*}
    {U : Set (EuclideanSpace ℝ ι)} {W : Set (EuclideanSpace ℝ κ)}
    {f : U → W} {I : U → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f) :
    IsGoodRateFunction (contractedRate f I) :=
  hI.contractedRate hf

/-- Unique-zero preservation under `contractedRate`: if `I` is a good rate function with unique
zero `u₀` and `f` is continuous into a `T1Space Y`, then `f u₀` is the unique zero of
`contractedRate f I`. -/
theorem contractedRate_eq_zero_iff_of_unique_zero {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {f : X → Y} {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    (hf : Continuous f) {u₀ : X} (hzero : ∀ u : X, I u = 0 ↔ u = u₀) (w : Y) :
    contractedRate f I w = 0 ↔ w = f u₀ := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hne : contractedRate f I w ≠ ∞ := ne_of_eq_of_ne hw ENNReal.zero_ne_top
    obtain ⟨u, rfl, hu⟩ := hI.exists_eq_contractedRate hf hne
    rw [(hzero u).mp (hu.trans hw)]
  · rw [hw, ← le_zero_iff]
    exact (contractedRate_le).trans_eq ((hzero u₀).mpr rfl)

/-- **Corollary 1 (`cor:beyond`)**: Pushing the conditioned row-centered iterates `Δ_t` forward
through any continuous map `f` into a Hausdorff Borel space `Y` yields a good contracted rate
function `I' = contractedRate f I` with unique zero `f 0` and an LDP upper bound `equ:cor` on
every closed set `F ⊆ Y`. -/
theorem spg_contraction_ldp_upper_bound
    {S A Ω Y : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ))
    {f : EuclideanSpace ℝ (S × A) → Y} (hf : Continuous f) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    ∃ hμ_pos : 0 < μ,
      let I := limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
      IsGoodRateFunction (contractedRate f I) ∧
      (∀ y : Y, contractedRate f I y = 0 ↔ y = f 0) ∧
      ∀ F : Set Y, IsClosed F →
        limsup (fun n : ℕ ↦
          (((n + 1 : ℝ≥0))⁻¹ : EReal) *
            ENNReal.log (((prob[|E_μ]).map (fun ω ↦ f (ΔSeq (n + 1) ω))) F)) atTop ≤
          -(↑(sInf (contractedRate f I '' F)) : EReal) ∧
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) *
            ENNReal.log (((prob[|E_μ]).map (fun ω ↦ f (ΔSeq t ω))) F)) atTop ≤
          -(↑(sInf (contractedRate f I '' F)) : EReal) := by
  intro θ₀ E_μ ΔSeq
  obtain ⟨hμ_pos, _, hint_ν, hbdd_ν, hcgf_ν, htight, hzero⟩ :=
    cond_map_spg_ge_data P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip hCLMGF hκ_shift hη ht₀_pl
      hE_pos
  have hI_good : IsGoodRateFunction
      (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀) :=
    isGoodRateFunction_limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ
      θ₀
  have hΔ_meas : ∀ n : ℕ, Measurable (ΔSeq n) := fun n ↦
    measurable_rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ hZM.measurable_init
      hZM.measurable_noise n
  obtain ⟨hgood', hclosed'⟩ :=
    limsup_map_isClosed_le_contractedRate_of_isExponentiallyTight hint_ν hbdd_ν hcgf_ν htight hf
  refine ⟨hμ_pos, hgood', contractedRate_eq_zero_iff_of_unique_zero hI_good hf hzero, fun F hF ↦ ?_⟩
  have hF_succ : limsup (fun n : ℕ ↦
      (((n + 1 : ℝ≥0))⁻¹ : EReal) *
        ENNReal.log (((prob[|E_μ]).map (fun ω ↦ f (ΔSeq (n + 1) ω))) F)) atTop ≤
      -(↑(sInf (contractedRate f (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀
        L₁ L_Λ Δ θ₀) '' F)) : EReal) := by
    have hmap_rev (n : ℕ) :
        (prob[|E_μ]).map (fun ω ↦ f (ΔSeq (n + 1) ω)) =
          ((prob[|E_μ]).map (ΔSeq (n + 1))).map f :=
      (Measure.map_map hf.measurable (hΔ_meas (n + 1))).symm
    simp_rw [hmap_rev]
    exact hclosed' F hF
  refine ⟨hF_succ, ?_⟩
  rw [limsup_nat_add_one_mul_log (fun t ↦ ((prob[|E_μ]).map (fun ω ↦ f (ΔSeq t ω))) F)]
  exact hF_succ

/-- **Corollary 1 (`cor:beyond`), shifted Euclidean form**: For any continuous map
`f : EuclideanSpace ℝ (S × A) → EuclideanSpace ℝ ι` and sequence `ωSeq` satisfying
`ωSeq t ω - ωStar = f (Δ_t ω)`, `ωSeq` satisfies the contracted LDP upper bound on every Borel
set `Ωset`, with positive exponential decay rate off any Borel set whose closure avoids
`ωStar + f 0`. -/
theorem spg_contraction_shift_ldp_upper_bound
    {S A Ω ι : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Finite ι]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ))
    {f : EuclideanSpace ℝ (S × A) → EuclideanSpace ℝ ι} (hf : Continuous f)
    (ωStar : EuclideanSpace ℝ ι) (ωSeq : ℕ → Ω → EuclideanSpace ℝ ι)
    (hω_rel : ∀ t ω,
      ωSeq t ω - ωStar = f (rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z t ω)) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ
    ∃ hμ_pos : 0 < μ,
      let I := limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
      IsGoodRateFunction (contractedRate f I) ∧
      (∀ w : EuclideanSpace ℝ ι, contractedRate f I w = 0 ↔ w = f 0) ∧
      ∀ Ωset : Set (EuclideanSpace ℝ ι), MeasurableSet Ωset →
        limsup (fun n : ℕ ↦
          (((n + 1 : ℝ≥0))⁻¹ : EReal) *
            ENNReal.log (((prob[|E_μ]).map (ωSeq (n + 1))) Ωset)) atTop ≤
          -(↑(sInf (contractedRate f I '' {ω' | ω' + ωStar ∈ closure Ωset})) : EReal) ∧
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) *
            ENNReal.log (((prob[|E_μ]).map (ωSeq t)) Ωset)) atTop ≤
          -(↑(sInf (contractedRate f I '' {ω' | ω' + ωStar ∈ closure Ωset})) : EReal) ∧
        (ωStar + f 0 ∉ closure Ωset →
          0 < sInf (contractedRate f I '' {ω' | ω' + ωStar ∈ closure Ωset})) := by
  have := Fintype.ofFinite ι
  intro θ₀ E_μ
  let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
  obtain ⟨hμ_pos, hgood', hzero', hclosed⟩ := spg_contraction_ldp_upper_bound P c hγ₀ hγ₁ hτ ρ
    hWarm hZM hSG hL₁ hLip hCLMGF hκ_shift hη ht₀_pl hE_pos hf
  have hΔ_meas : ∀ n : ℕ, Measurable (ΔSeq n) := fun n ↦
    measurable_rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ hZM.measurable_init
      hZM.measurable_noise n
  have hfΔ_meas : ∀ n : ℕ, Measurable (fun ω ↦ f (ΔSeq n ω)) :=
    fun n ↦ hf.measurable.comp (hΔ_meas n)
  have hclosed_succ : ∀ F : Set (EuclideanSpace ℝ ι), IsClosed F →
      limsup (fun n : ℕ ↦
        (((n + 1 : ℝ≥0))⁻¹ : EReal) *
          ENNReal.log (((prob[|E_μ]).map (fun ω ↦ f (ΔSeq (n + 1) ω))) F)) atTop ≤
        -(↑(sInf (contractedRate f (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η
          t₀ L₁ L_Λ Δ θ₀) '' F)) : EReal) :=
    fun F hF ↦ (hclosed F hF).1
  have hω_eq : ∀ t : ℕ, ωSeq t = fun ω ↦ f (ΔSeq t ω) + ωStar := fun t ↦
    funext fun ω ↦ by rw [← hω_rel t ω, sub_add_cancel]
  refine ⟨hμ_pos, hgood', hzero', fun Ωset hΩ ↦ ?_⟩
  obtain ⟨hΩ_succ, hΩ_t⟩ := limsup_map_shift_borel_le hfΔ_meas ωStar hclosed_succ hΩ
  simp_rw [← hω_eq] at hΩ_succ hΩ_t
  refine ⟨hΩ_succ, hΩ_t, fun hnot ↦ ?_⟩
  have hgood_shift : IsGoodRateFunction
      (fun z : EuclideanSpace ℝ ι ↦ contractedRate f
        (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀)
        (z + f 0)) :=
    ⟨hgood'.lowerSemicontinuous.comp (continuous_add_const (f 0)), fun α hα ↦ by
      have hcomp := hgood'.isCompact_sublevel α hα
      have himg : {z : EuclideanSpace ℝ ι | contractedRate f
          (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀)
          (z + f 0) ≤ α} =
          (Homeomorph.addRight (f 0)).symm '' {w | contractedRate f
            (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀) w ≤
            α} := by
        ext z; simp [Homeomorph.addRight]
      rw [himg]
      exact hcomp.image (Homeomorph.addRight (f 0)).symm.continuous⟩
  have hzero_shift : ∀ z : EuclideanSpace ℝ ι,
      contractedRate f (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ
        θ₀) (z + f 0) = 0 ↔ z = 0 := fun z ↦ by
    rw [hzero', add_eq_right]
  have hpos := sInf_image_shift_pos_of_unique_zero hgood_shift hzero_shift hnot
  have heq_set : (fun z ↦ contractedRate f (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ
      σ η t₀ L₁ L_Λ Δ θ₀) (z + f 0)) '' {z | z + (ωStar + f 0) ∈ closure Ωset} =
      contractedRate f (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ
        θ₀) '' {ω' | ω' + ωStar ∈ closure Ωset} := by
    ext r; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z + f 0, ?_, rfl⟩
      have hmem : z + f 0 + ωStar = z + (ωStar + f 0) := by abel
      simpa only [Set.mem_ofPred_eq, hmem] using hz
    · rintro ⟨ω', hω', rfl⟩
      refine ⟨ω' - f 0, ?_, by simp only [sub_add_cancel]⟩
      have hmem : ω' - f 0 + (ωStar + f 0) = ω' + ωStar := by abel
      simpa only [Set.mem_ofPred_eq, hmem] using hω'
  rwa [heq_set] at hpos

/-! ### 5. Power-`p` Escort Policy Parametrization Specialization (`p ≥ 1`) -/

/-- Continuous escort parameter displacement
$f_p(\delta) = \exp((\delta + \theta^\star_\tau)/p) - \exp(\theta^\star_\tau/p)$ (`mainVDec9.tex`,
lines 635–639). -/
def escortParamFromResidual {S A : Type*} (p : ℝ) (θ₀ δ : EuclideanSpace ℝ (S × A)) :
    EuclideanSpace ℝ (S × A) :=
  escortFromLogits p (δ + θ₀) - escortFromLogits p θ₀

lemma escortParamFromResidual_def {S A : Type*} (p : ℝ) (θ₀ δ : EuclideanSpace ℝ (S × A)) :
    escortParamFromResidual p θ₀ δ = escortFromLogits p (δ + θ₀) - escortFromLogits p θ₀ := by
  rfl

@[simp, grind =]
lemma escortParamFromResidual_zero {S A : Type*} (p : ℝ) (θ₀ : EuclideanSpace ℝ (S × A)) :
    escortParamFromResidual p θ₀ 0 = 0 := by
  simp [escortParamFromResidual_def]

theorem continuous_escortParamFromResidual {S A : Type*} [Finite S] [Finite A] (p : ℝ)
    (θ₀ : EuclideanSpace ℝ (S × A)) :
    Continuous (escortParamFromResidual p θ₀) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  exact ((continuous_escortFromLogits p).comp (continuous_id.add continuous_const)).sub
    continuous_const

/-- **Corollary 1 (`cor:beyond`), power-`p` escort specialization (`1 ≤ p`)**: Pushing the
row-centered SPG iterates forward via `ω_t = escortFromLogits p (P_0 θ_t)` preserves the exact
softmax policies (`softmaxPolicy (escortLogits p (ω_t ω)) = softmaxPolicy (θ_t ω)`, with
`toReal` ratios `|ω_t(s, a)|^p / ∑ b |ω_t(s, b)|^p`), yields a good contracted rate function
`I'` vanishing solely at `0`, and satisfies the Corollary 1 LDP upper bound off any Borel set
`Ωset` (with exponential decay whenever `escortFromLogits p θ₀ ∉ closure Ωset`). -/
theorem spg_escort_contraction_ldp_upper_bound
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ p : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η) (hp : 1 ≤ p)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hE_pos : 0 < prob.real
      (plGlobalEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ)) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let ηSeq := spgStepSize η t₀
    let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ
    let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
    let ωStar := escortFromLogits p θ₀
    let fEsc := escortParamFromResidual p θ₀
    let ωSeq : ℕ → Ω → EuclideanSpace ℝ (S × A) :=
      fun t ω ↦ escortFromLogits p (rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z t ω))
    ∃ hμ_pos : 0 < μ,
      let I := limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
      let I' := contractedRate fEsc I
      Continuous fEsc ∧ fEsc 0 = 0 ∧
      (∀ t ω, ωSeq t ω - ωStar = fEsc (ΔSeq t ω)) ∧
      (∀ t ω, softmaxPolicy (escortLogits p (ωSeq t ω)) =
        softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z t ω)) ∧
      (∀ t ω s a, (softmaxPolicy (escortLogits p (ωSeq t ω)) s a).toReal =
        |ωSeq t ω (s, a)| ^ p / ∑ b : A, |ωSeq t ω (s, b)| ^ p) ∧
      IsGoodRateFunction I' ∧ (∀ w, I' w = 0 ↔ w = 0) ∧
      ∀ Ωset : Set (EuclideanSpace ℝ (S × A)), MeasurableSet Ωset →
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((prob[|E_μ]).map (ωSeq t)) Ωset)) atTop ≤
          -(↑(sInf (I' '' {ω' | ω' + ωStar ∈ closure Ωset})) : EReal) ∧
        (ωStar ∉ closure Ωset → 0 < sInf (I' '' {ω' | ω' + ωStar ∈ closure Ωset})) := by
  intro θ₀ ηSeq E_μ ΔSeq ωStar fEsc ωSeq
  have hp_ne : p ≠ 0 := by linarith
  have hf_cont : Continuous fEsc := continuous_escortParamFromResidual p θ₀
  have hω_rel : ∀ t ω, ωSeq t ω - ωStar = fEsc (ΔSeq t ω) := fun t ω ↦ by
    have hadd : ΔSeq t ω + θ₀ =
        rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z t ω) := by
      dsimp only [ΔSeq]
      rw [rowCenteredSpgResidual_apply, sub_add_cancel]
    dsimp only [ωSeq, ωStar, fEsc, escortParamFromResidual]
    rw [hadd]
  obtain ⟨hμ_pos, hgood', hzero', hldp⟩ := spg_contraction_shift_ldp_upper_bound P c hγ₀ hγ₁ hτ ρ
    hWarm hZM hSG hL₁ hLip hCLMGF hκ_shift hη ht₀_pl hE_pos hf_cont ωStar ωSeq hω_rel
  have hzero0 : ∀ w : EuclideanSpace ℝ (S × A),
      contractedRate fEsc (limitingRateFn P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos κ σ η t₀ L₁
        L_Λ Δ θ₀) w = 0 ↔ w = 0 := by
    intro w
    rw [hzero', show fEsc 0 = 0 from escortParamFromResidual_zero p θ₀]
  refine ⟨hμ_pos, hf_cont, escortParamFromResidual_zero p θ₀, hω_rel, ?_, ?_, hgood', hzero0, ?_⟩
  · intro t ω
    dsimp only [ωSeq]
    rw [softmaxPolicy_escortLogits_escortFromLogits hp_ne, softmaxPolicy_rowCenterLogits]
  · intro t ω s a
    exact toReal_softmaxPolicy_escortLogits p
      (fun s' a' ↦ escortFromLogits_ne_zero p _ s' a') s a
  · intro Ωset hΩ
    obtain ⟨_, h_t, hpos⟩ := hldp Ωset hΩ
    refine ⟨h_t, fun hnot ↦ hpos ?_⟩
    rwa [show fEsc 0 = 0 from escortParamFromResidual_zero p θ₀, add_zero]

end Theorem3AndCorollary1

end Papers.arxiv_2311_07411

end
end
