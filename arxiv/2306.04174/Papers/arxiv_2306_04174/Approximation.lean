module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Rychener, Daniel Kuhn, Tobias Sutter,
   "End-to-End Learning for Stochastic Optimization: A Bayesian Perspective", arXiv:2306.04174,
   https://arxiv.org/abs/2306.04174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Cybenko
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_04174.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# End-to-End Learning for Stochastic Optimization: Universal Approximation Capabilities

Formalization of the universal approximation results for composite decision maps $m = p \circ f$
and their expected losses from Section 3 and Appendix A of Rychener, Kuhn, and Sutter,
*End-to-End Learning for Stochastic Optimization: A Bayesian Perspective* (`arXiv:2306.04174`),
proved under standard Lean axioms on canonical `ShallowNetwork` and `MeasureTheory` carriers.

## Main declarations

* `Papers.arxiv_2306_04174.prop_universal_approximation_pointwise`,
  `Papers.arxiv_2306_04174.prop_universal_approximation_sup_on`,
  `Papers.arxiv_2306_04174.prop_universal_approximation_sup`,
  `Papers.arxiv_2306_04174.prop_universal_approximation_Lp`:
  pointwise, supremum-norm (global and subset), and $L^q$ ($q \ge 1$) universal approximation
  transfer through an $L_p$-Lipschitz prescriptor $p$.
* `Papers.arxiv_2306_04174.cor_universal_approx_loss_of_isBounded`:
  expected-loss universal approximation of $m = p \circ f$ by multi-output shallow sigmoid neural
  networks on an arbitrary bounded measurable domain `X_dom ⊆ ℝ^d` with continuous $f$ on
  `X_dom`, proved without compactness or uniform boundedness of $\ell$.
* `Papers.arxiv_2306_04174.cor_universal_approx_loss_of_isBounded_closure`,
  `Papers.arxiv_2306_04174.cor_universal_approx_loss_of_isCompact`:
  uniform pointwise and expected-loss approximation of $m = p \circ f$ by multi-output shallow
  sigmoid neural networks (`ShallowNetwork.evalMulti Real.sigmoid`) on bounded domains with
  continuous closure extension and on compact domains.
* `Papers.arxiv_2306_04174.cor_universal_approx_loss_of_measurable_boundedLoss`:
  expected-loss universal approximation on an arbitrary measurable support set `X_dom ⊆ ℝ^d`
  with continuous $f$ on `X_dom` (without boundedness, compactness, or closure continuity) under
  a uniform loss bound `IsBoundedLoss ℓ B_ℓ`, via inner regularity of finite Borel measures.
* `Papers.arxiv_2306_04174.cor_universal_approx_loss_upper_bounds`:
  both one-sided expected-loss suboptimality bounds deduced from the absolute expected-loss gap.
* `Papers.arxiv_2306_04174.cor_universal_approx_loss_noncompact_uniform_step_counterexample`:
  sharpness counterexample showing that continuity on a bounded noncompact domain $(0, 1)$ does
  not suffice for the uniform-approximation proof step.
* `Papers.arxiv_2306_04174.witness_cor_universal_approx_loss_fin2`,
  `Papers.arxiv_2306_04174.witness_cor_universal_approx_loss_noncompact_fin1`,
  `Papers.arxiv_2306_04174.witness_cor_universal_approx_loss_unbounded_fin1`:
  non-degenerate intended-domain instantiations confirming joint satisfiability of the compact,
  bounded-loss, and unbounded expected-loss theorems.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2306.04174`).
* `\label{prop:universal_approximation}` (Proposition 3.1, proof in Appendix A) —
  `prop_universal_approximation_pointwise`, `prop_universal_approximation_sup_on`,
  `prop_universal_approximation_sup`, `prop_universal_approximation_Lp`.
* `\label{cor:universal-approx-loss}` (Corollary 3.2, proof in Appendix A) —
  `cor_universal_approx_loss_of_isBounded`, `cor_universal_approx_loss_of_isBounded_closure`,
  `cor_universal_approx_loss_of_isCompact`, `cor_universal_approx_loss_of_measurable_boundedLoss`.
* One-sided consequences following Corollary 3.2 — `cor_universal_approx_loss_upper_bounds`.

## Formalization Notes

* In the Appendix A proof of Corollary 3.2 (`main.tex`,
  lines 871–878), Cybenko's uniform approximation theorem is invoked on a bounded domain
  $\mathcal{X}$ where $f$ is assumed merely continuous on $\mathcal{X}$. When $\mathcal{X}$ is
  noncompact and $f$ does not extend continuously to $\overline{\mathcal{X}}$, uniform
  approximation on all of $\mathcal{X}$ does not hold in general (illustrated by
  `cor_universal_approx_loss_noncompact_uniform_step_counterexample` on $(0, 1) \subset
  \mathbb{R}$), whereas the exact expected-loss statement of Corollary 3.2 remains true under
  the natural integrability hypotheses via inner regularity, outer regularity, and
  Tietze–Urysohn truncation (`cor_universal_approx_loss_of_isBounded`). Uniform pointwise
  approximation additionally holds when $f$ extends continuously to $\overline{\mathcal{X}}$
  (`cor_universal_approx_loss_of_isBounded_closure`) or when $\mathcal{X}$ is compact
  (`cor_universal_approx_loss_of_isCompact`), while
  `cor_universal_approx_loss_of_measurable_boundedLoss` extends expected-loss approximation to
  unbounded measurable domains under a uniform loss bound.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_04174

open MeasureTheory Metric Set Topology
open scoped ENNReal

/-! ### Private auxiliary lemmas -/

section Helpers

private theorem continuous_of_norm_sub_le {ℛ 𝒜 : Type*} [NormedAddCommGroup ℛ]
    [NormedAddCommGroup 𝒜] {p : ℛ → 𝒜} {L_p : ℝ} (hLp : 0 ≤ L_p)
    (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖) : Continuous p :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L_p, hLp⟩) fun r₁ r₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hp r₁ r₂).continuous

private theorem measurable_indicator_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [Zero β] [mβ : MeasurableSpace β] [BorelSpace β]
    {s : Set α} (hs : MeasurableSet s) {f : α → β} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  rw [@BorelSpace.measurable_eq β _ mβ _]
  refine measurable_generateFrom fun U (hU : IsOpen U) ↦ ?_
  obtain ⟨V, hV, hVeq⟩ :=
    isOpen_induced_iff.mp (hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf))
  have hinter : s ∩ f ⁻¹' U = s ∩ V := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      have hmem : (⟨x, hx⟩ : s) ∈ ((↑) : s → α) ⁻¹' V := by
        rw [hVeq]; exact hfx
      exact ⟨hx, hmem⟩
    · rintro ⟨hx, hxV⟩
      have hmem : (⟨x, hx⟩ : s) ∈ (s.domRestrict f) ⁻¹' U := by
        rw [← hVeq]; exact hxV
      exact ⟨hx, hmem⟩
  by_cases h0 : (0 : β) ∈ U
  · have hpre : s.indicator f ⁻¹' U = (s ∩ V) ∪ sᶜ := by
      rw [← hinter]
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, h0]
    rw [hpre]
    exact (hs.inter hV.measurableSet).union hs.compl
  · have hpre : s.indicator f ⁻¹' U = s ∩ V := by
      rw [← hinter]
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, h0]
    rw [hpre]
    exact hs.inter hV.measurableSet

private theorem abs_div_one_add_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u / (1 + u) - v / (1 + v)| ≤ |u - v| := by
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hprod_ge : 1 ≤ (1 + u) * (1 + v) := by nlinarith
  have hdiff : u / (1 + u) - v / (1 + v) = (u - v) / ((1 + u) * (1 + v)) := by
    field_simp [hu1.ne', hv1.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hu1 hv1)]
  exact div_le_self (abs_nonneg _) hprod_ge

private theorem abs_boundedMetricLoss_sub_le {E : Type*} [NormedAddCommGroup E] (y a₁ a₂ : E) :
    |‖a₁ - y‖ / (1 + ‖a₁ - y‖) - ‖a₂ - y‖ / (1 + ‖a₂ - y‖)| ≤ ‖a₁ - a₂‖ := by
  calc |‖a₁ - y‖ / (1 + ‖a₁ - y‖) - ‖a₂ - y‖ / (1 + ‖a₂ - y‖)|
      ≤ |‖a₁ - y‖ - ‖a₂ - y‖| := abs_div_one_add_sub_le (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖(a₁ - y) - (a₂ - y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖a₁ - a₂‖ := by rw [sub_sub_sub_cancel_right]

private theorem isBoundedLoss_boundedMetricLoss {E : Type*} [NormedAddCommGroup E] :
    IsBoundedLoss (fun (y a : E) ↦ ‖a - y‖ / (1 + ‖a - y‖)) 1 := by
  rw [isBoundedLoss_iff]
  refine ⟨zero_le_one, fun y a ↦ ?_⟩
  have hnn : 0 ≤ ‖a - y‖ := norm_nonneg _
  have hpos : 0 < 1 + ‖a - y‖ := by linarith
  rw [abs_of_nonneg (div_nonneg hnn hpos.le), div_le_one hpos]
  linarith

private theorem stronglyMeasurable_boundedMetricLoss {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] :
    StronglyMeasurable (Function.uncurry fun (y a : E) ↦ ‖a - y‖ / (1 + ‖a - y‖)) := by
  have hcont : Continuous (fun p : E × E ↦ ‖p.2 - p.1‖ / (1 + ‖p.2 - p.1‖)) :=
    (continuous_snd.sub continuous_fst).norm.div
      (continuous_const.add (continuous_snd.sub continuous_fst).norm)
      fun p ↦ by linarith [norm_nonneg (p.2 - p.1)]
  exact hcont.stronglyMeasurable

private theorem exists_isCompact_subset_setIntegral_lt
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {X_dom : Set (EuclideanSpace ℝ (Fin d))}
    (hX_meas : MeasurableSet X_dom) (hX_mem : ∀ᵐ ω ∂P, X ω ∈ X_dom)
    {Δ : Ω → ℝ} (hΔ_nonneg : ∀ ω, 0 ≤ Δ ω) (hΔ_int : Integrable Δ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ⊆ X_dom, IsCompact K ∧ ∫ ω, (X ⁻¹' K)ᶜ.indicator Δ ω ∂P < δ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P.map X
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcomp_seq : ∀ n : ℕ, ∃ K ⊆ X_dom, IsCompact K ∧ μ (X_dom \ K) < (2⁻¹ : ℝ≥0∞) ^ n :=
    fun n ↦ hX_meas.exists_isCompact_sdiff_lt (measure_ne_top μ X_dom)
      (pow_ne_zero n (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0))
  choose K_seq hK_sub hK_comp hK_meas using hcomp_seq
  let F : ℕ → Ω → ℝ := fun n ω ↦ (X ⁻¹' K_seq n)ᶜ.indicator Δ ω
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) P := fun n ↦
    hΔ_int.aestronglyMeasurable.indicator (hX (hK_comp n).isClosed.measurableSet).compl
  have hF_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ Δ ω := fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hΔ_nonneg _) _)]
    by_cases h : ω ∈ (X ⁻¹' K_seq n)ᶜ
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h, hΔ_nonneg ω]
  have hsum_ne_top : (∑' n : ℕ, P (X ⁻¹' (X_dom \ K_seq n))) ≠ ∞ := by
    have hle : ∀ n : ℕ, P (X ⁻¹' (X_dom \ K_seq n)) ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
      have hm : MeasurableSet (X_dom \ K_seq n) := hX_meas.diff (hK_comp n).isClosed.measurableSet
      rw [← Measure.map_apply hX hm]
      exact (hK_meas n).le
    have htsum : (∑' n : ℕ, P (X ⁻¹' (X_dom \ K_seq n))) ≤ 2 := by
      calc ∑' n : ℕ, P (X ⁻¹' (X_dom \ K_seq n))
          ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := tsum_le_tsum hle
        _ = 2 := ENNReal.tsum_geometric_two
    exact (lt_of_le_of_lt htsum (by norm_num)).ne
  have hae_mem : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, X ω ∈ K_seq n := by
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum_ne_top, hX_mem] with ω hω hωX
    filter_upwards [hω] with n hn
    by_contra hnot
    exact hn ⟨hωX, hnot⟩
  have hF_lim : ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ F n ω) Filter.atTop (𝓝 0) := by
    filter_upwards [hae_mem] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    dsimp only [F]
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show ω ∈ X ⁻¹' K_seq n from hn))]
  have htend : Filter.Tendsto (fun n ↦ ∫ ω, F n ω ∂P) Filter.atTop (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence Δ hF_meas hΔ_int hF_bound hF_lim
  obtain ⟨n, hn_all⟩ := Metric.tendsto_atTop.mp htend δ hδ
  have hn := hn_all n le_rfl
  have hnn : 0 ≤ ∫ ω, F n ω ∂P :=
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hΔ_nonneg _) _
  refine ⟨K_seq n, hK_sub n, hK_comp n, ?_⟩
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn

private theorem exists_continuous_eqOn_compact_zero_compl
    {d r : ℕ} {K U : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f K) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x ∈ K, ‖f x‖ ≤ M) :
    ∃ f_tilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r),
      Continuous f_tilde ∧
      (∀ x ∈ K, f_tilde x = f x) ∧
      (∀ x ∈ Uᶜ, f_tilde x = 0) ∧
      (∀ x, ‖f_tilde x‖ ≤ Real.sqrt r * M) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fi : ∀ i : Fin r, BoundedContinuousFunction K ℝ := fun i ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨K.domRestrict (fun x ↦ (f x).ofLp i),
        continuousOn_iff_continuous_domRestrict.mp
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn.comp hf
            (fun _ _ ↦ Set.mem_univ _))⟩
  have hfi_norm : ∀ i : Fin r, ‖fi i‖ ≤ M := fun i ↦
    (BoundedContinuousFunction.norm_le hM).mpr fun x ↦ by
      rw [Real.norm_eq_abs, BoundedContinuousFunction.mkOfCompact_apply]
      exact (PiLp.norm_apply_le (f x.1) i).trans (hfM x.1 x.2)
  have hti : ∀ i : Fin r,
      ∃ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
        ‖g‖ = ‖fi i‖ ∧ g.domRestrict K = fi i :=
    fun i ↦ BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed (fi i) hK.isClosed
  choose g_ext hg_norm hg_res using hti
  obtain ⟨χ, hχ0, hχ1, hχ_mem⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    hK.isClosed (Set.disjoint_compl_left_iff_subset.mpr hKU)
  let f_tilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ χ x * g_ext i x)
  refine ⟨f_tilde, ?_, ?_, ?_, ?_⟩
  · let L := (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearEquiv
    have hfeq : f_tilde = L ∘ fun x i ↦ χ x * g_ext i x := rfl
    rw [hfeq]
    exact L.continuous.comp (continuous_pi fun i ↦ χ.continuous.mul (g_ext i).continuous)
  · intro x hx
    ext i
    have hgi : g_ext i x = (f x).ofLp i := by
      have h1 : (g_ext i).domRestrict K ⟨x, hx⟩ = fi i ⟨x, hx⟩ := by rw [hg_res i]
      exact h1
    have hχx : χ x = 1 := hχ1 hx
    simp only [f_tilde, hχx, one_mul, hgi]
  · intro x hx
    ext i
    have hχx : χ x = 0 := hχ0 hx
    simp only [f_tilde, hχx, zero_mul, PiLp.zero_apply]
  · intro x
    have hsq : ‖f_tilde x‖ ^ 2 ≤ (Real.sqrt r * M) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin r, (χ x * g_ext i x) ^ 2
          ≤ ∑ _i : Fin r, M ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hχ_abs : |χ x| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_mem x).1], (hχ_mem x).2⟩
            have hg_abs : |g_ext i x| ≤ M := by
              rw [← Real.norm_eq_abs]
              exact ((g_ext i).norm_coe_le_norm x).trans ((hg_norm i).symm ▸ hfi_norm i)
            have hmul : |χ x * g_ext i x| ≤ M := by
              rw [abs_mul]
              calc |χ x| * |g_ext i x| ≤ 1 * M :=
                    mul_le_mul hχ_abs hg_abs (abs_nonneg _) zero_le_one
                _ = M := one_mul M
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hmul 2
        _ = (r : ℝ) * M ^ 2 := by simp
        _ = (Real.sqrt r * M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hM) hsq

end Helpers

/-! ### Universal approximation of composite decision maps -/

section CompositeApproximation

/-- Pointwise approximation transfer through an $L_p$-Lipschitz prescriptor $p : \mathcal{R} \to
\mathcal{A}$: if $\|f(x) - f_w(x)\| \le \varepsilon$ for all $x$, then
$\|p(f(x)) - p(f_w(x))\| \le L_p \varepsilon$ for all $x$. -/
theorem prop_universal_approximation_pointwise
    {𝒳 ℛ 𝒜 : Type*} [NormedAddCommGroup ℛ] [NormedAddCommGroup 𝒜]
    {f f_w : 𝒳 → ℛ} {p : ℛ → 𝒜} {L_p ε : ℝ}
    (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    (happrox : ∀ x : 𝒳, ‖f x - f_w x‖ ≤ ε) :
    ∀ x : 𝒳, ‖p (f x) - p (f_w x)‖ ≤ L_p * ε := fun x ↦
  calc ‖p (f x) - p (f_w x)‖
      ≤ L_p * ‖f x - f_w x‖ := hp (f x) (f_w x)
    _ ≤ L_p * ε := mul_le_mul_of_nonneg_left (happrox x) hLp

/-- Subset supremum-norm approximation transfer through an $L_p$-Lipschitz prescriptor $p$ over a
nonempty domain $S \subseteq \mathcal{X}$. -/
theorem prop_universal_approximation_sup_on
    {𝒳 ℛ 𝒜 : Type*} [NormedAddCommGroup ℛ] [NormedAddCommGroup 𝒜]
    {S : Set 𝒳} (hS : S.Nonempty)
    {f f_w : 𝒳 → ℛ} {p : ℛ → 𝒜} {L_p ε : ℝ}
    (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    (hbdd : BddAbove ((fun x ↦ ‖f x - f_w x‖) '' S))
    (happrox : sSup ((fun x ↦ ‖f x - f_w x‖) '' S) ≤ ε) :
    sSup ((fun x ↦ ‖p (f x) - p (f_w x)‖) '' S) ≤ L_p * ε := by
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hfx : ‖f x - f_w x‖ ≤ ε := (le_csSup hbdd ⟨x, hx, rfl⟩).trans happrox
  exact (hp (f x) (f_w x)).trans (mul_le_mul_of_nonneg_left hfx hLp)

/-- Global supremum-norm approximation transfer through an $L_p$-Lipschitz prescriptor $p$ on a
nonempty observation space $\mathcal{X}$. -/
theorem prop_universal_approximation_sup
    {𝒳 ℛ 𝒜 : Type*} [Nonempty 𝒳] [NormedAddCommGroup ℛ] [NormedAddCommGroup 𝒜]
    {f f_w : 𝒳 → ℛ} {p : ℛ → 𝒜} {L_p ε : ℝ}
    (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    (hbdd : BddAbove (Set.range (fun x ↦ ‖f x - f_w x‖)))
    (happrox : sSup (Set.range (fun x ↦ ‖f x - f_w x‖)) ≤ ε) :
    sSup (Set.range (fun x ↦ ‖p (f x) - p (f_w x)‖)) ≤ L_p * ε := by
  rw [← Set.image_univ] at hbdd happrox ⊢
  exact prop_universal_approximation_sup_on Set.univ_nonempty hLp hp hbdd happrox

/-- $L^q$-moment ($q \ge 1$) approximation transfer through an $L_p$-Lipschitz prescriptor $p$:
if $\mathbb{E}[\|f(X) - f_w(X)\|^q] \le \varepsilon$, then $\|p(f(X)) - p(f_w(X))\|^q$ is
integrable and satisfies $\mathbb{E}[\|p(f(X)) - p(f_w(X))\|^q] \le L_p^q \varepsilon$. -/
theorem prop_universal_approximation_Lp
    {Ω 𝒳 ℛ 𝒜 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup ℛ] [NormedAddCommGroup 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {f f_w : 𝒳 → ℛ} {p : ℛ → 𝒜} {L_p q ε : ℝ}
    (hq : 1 ≤ q) (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    (hf_meas : AEStronglyMeasurable (fun ω ↦ f (X ω)) P)
    (hfw_meas : AEStronglyMeasurable (fun ω ↦ f_w (X ω)) P)
    (hint : Integrable (fun ω ↦ ‖f (X ω) - f_w (X ω)‖ ^ q) P)
    (hbound : ∫ ω, ‖f (X ω) - f_w (X ω)‖ ^ q ∂P ≤ ε) :
    Integrable (fun ω ↦ ‖p (f (X ω)) - p (f_w (X ω))‖ ^ q) P ∧
      ∫ ω, ‖p (f (X ω)) - p (f_w (X ω))‖ ^ q ∂P ≤ L_p ^ q * ε := by
  have hq0 : 0 ≤ q := by linarith
  have hp_cont : Continuous p := continuous_of_norm_sub_le hLp hp
  have hdiff_meas : AEStronglyMeasurable (fun ω ↦ ‖p (f (X ω)) - p (f_w (X ω))‖) P :=
    ((hp_cont.comp_aestronglyMeasurable hf_meas).sub
      (hp_cont.comp_aestronglyMeasurable hfw_meas)).norm
  have hrpow_cont : Continuous (fun t : ℝ ↦ t ^ q) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hq0
  have hpow_meas : AEStronglyMeasurable (fun ω ↦ ‖p (f (X ω)) - p (f_w (X ω))‖ ^ q) P :=
    hrpow_cont.comp_aestronglyMeasurable hdiff_meas
  have hpt : ∀ ω, ‖p (f (X ω)) - p (f_w (X ω))‖ ^ q ≤
      L_p ^ q * ‖f (X ω) - f_w (X ω)‖ ^ q := fun ω ↦
    calc ‖p (f (X ω)) - p (f_w (X ω))‖ ^ q
        ≤ (L_p * ‖f (X ω) - f_w (X ω)‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (hp (f (X ω)) (f_w (X ω))) hq0
      _ = L_p ^ q * ‖f (X ω) - f_w (X ω)‖ ^ q :=
          Real.mul_rpow hLp (norm_nonneg _)
  have hdom_int : Integrable (fun ω ↦ L_p ^ q * ‖f (X ω) - f_w (X ω)‖ ^ q) P :=
    hint.const_mul (L_p ^ q)
  have hpow_int : Integrable (fun ω ↦ ‖p (f (X ω)) - p (f_w (X ω))‖ ^ q) P :=
    hdom_int.mono' hpow_meas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      exact hpt ω)
  refine ⟨hpow_int, ?_⟩
  calc ∫ ω, ‖p (f (X ω)) - p (f_w (X ω))‖ ^ q ∂P
      ≤ ∫ ω, L_p ^ q * ‖f (X ω) - f_w (X ω)‖ ^ q ∂P :=
        integral_mono hpow_int hdom_int hpt
    _ = L_p ^ q * ∫ ω, ‖f (X ω) - f_w (X ω)‖ ^ q ∂P := integral_const_mul _ _
    _ ≤ L_p ^ q * ε := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hLp q)

end CompositeApproximation

/-! ### Universal approximation of expected loss by shallow sigmoid networks -/

section LossApproximation

/-- Expected-loss universal approximation of a composite decision map $m = p \circ f$ by
multi-output shallow sigmoid neural networks on any bounded measurable domain `X_dom ⊆ ℝ^d`
where $f$ is continuous on `X_dom` (without compactness, continuity on `closure X_dom`, or
uniform boundedness of $\ell$), assuming integrability of $\ell(Y, p(f(X)))$ and $\ell(Y, p(0))$.
-/
theorem cor_universal_approx_loss_of_isBounded
    {d r : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {X_dom : Set (EuclideanSpace ℝ (Fin d))}
    (hX_meas : MeasurableSet X_dom)
    (hX_bdd : Bornology.IsBounded X_dom)
    (hX_mem : ∀ᵐ ω ∂P, X ω ∈ X_dom)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f X_dom)
    {p : EuclideanSpace ℝ (Fin r) → 𝒜} {L_p : ℝ}
    (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    {ℓ : 𝒴 → 𝒜 → ℝ} {L_ℓ : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hℓ_lip : ∀ y a₁ a₂, |ℓ y a₁ - ℓ y a₂| ≤ L_ℓ * ‖a₁ - a₂‖)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    (hℓ_int : Integrable (fun ω ↦ ℓ (Y ω) (p (f (X ω)))) P)
    (hℓ0_int : Integrable (fun ω ↦ ℓ (Y ω) (p 0)) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : ShallowNetwork.MultiParams d r N),
      |staticExpectedLoss P X Y ℓ (p ∘ f) -
        staticExpectedLoss P X Y ℓ (p ∘ ShallowNetwork.evalMulti Real.sigmoid net)| ≤ ε := by
  let Δ : Ω → ℝ := fun ω ↦ |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (p 0)|
  have hΔ_int : Integrable Δ P := by
    simpa only [Δ, Pi.sub_apply, Real.norm_eq_abs] using (hℓ_int.sub hℓ0_int).norm
  obtain ⟨K, hKX, hK, hK_int⟩ :=
    exists_isCompact_subset_setIntegral_lt hX hX_meas hX_mem (fun _ ↦ abs_nonneg _) hΔ_int
      (by linarith : 0 < ε / 4)
  have hf_K : ContinuousOn f K := hf.mono hKX
  have hfn_bdd : BddAbove ((fun x ↦ ‖f x‖) '' K) :=
    (hK.image_of_continuousOn hf_K.norm).bddAbove
  let M_K : ℝ := max 0 (sSup ((fun x ↦ ‖f x‖) '' K))
  have hMK_nonneg : 0 ≤ M_K := le_max_left _ _
  have hMK_bound : ∀ x ∈ K, ‖f x‖ ≤ M_K :=
    fun x hx ↦ (le_csSup hfn_bdd ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P.map X
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let C_UK : ℝ := L_ℓ * L_p * (Real.sqrt r * M_K)
  have hCUK_nonneg : 0 ≤ C_UK := by positivity
  let C_U : ℝ := C_UK + 1
  have hCU_pos : 0 < C_U := by linarith
  let η_U : ℝ≥0∞ := ENNReal.ofReal ((ε / 4) / C_U)
  have hηU_pos : 0 < η_U := ENNReal.ofReal_pos.mpr (div_pos (by linarith) hCU_pos)
  obtain ⟨U, hKU, hU, hμU_lt⟩ := hK.exists_isOpen_lt_add (μ := μ) hηU_pos.ne'
  have hμUK_lt : μ (U \ K) < η_U := by
    rw [measure_sdiff hKU hK.isClosed.measurableSet.nullMeasurableSet (measure_ne_top μ K)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hKU) (by rwa [add_comm])
  have hPUK_real : P.real (X ⁻¹' (U \ K)) ≤ (ε / 4) / C_U := by
    have hUKm : MeasurableSet (U \ K) := hU.measurableSet.diff hK.isClosed.measurableSet
    rw [Measure.real, ← Measure.map_apply hX hUKm,
      ← ENNReal.toReal_ofReal (div_pos (by linarith) hCU_pos).le]
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hμUK_lt).le
  obtain ⟨f_tilde, hf_tilde_cont, hf_tilde_K, hf_tilde_Uc, hf_tilde_norm⟩ :=
    exists_continuous_eqOn_compact_zero_compl hK hU hKU hf_K hMK_nonneg hMK_bound
  obtain ⟨R, hX_ball⟩ := hX_bdd.subset_closedBall 0
  let δ : ℝ := (ε / 4) / (L_p * L_ℓ + 1)
  have hden : 0 < L_p * L_ℓ + 1 := by positivity
  have hδ : 0 < δ := div_pos (by linarith) hden
  obtain ⟨N, net, hnet⟩ := ShallowNetwork.exists_evalMulti_sigmoid_norm_sub_lt_of_isCompact
    (isCompact_closedBall 0 R) hf_tilde_cont.continuousOn hδ
  refine ⟨N, net, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → 𝒜 := fun x ↦
    p (ShallowNetwork.evalMulti Real.sigmoid net x)
  have hLip_comp : ∀ (r₁ r₂ : EuclideanSpace ℝ (Fin r)) (y : 𝒴),
      |ℓ y (p r₁) - ℓ y (p r₂)| ≤ L_ℓ * L_p * ‖r₁ - r₂‖ := fun r₁ r₂ y ↦
    calc |ℓ y (p r₁) - ℓ y (p r₂)|
        ≤ L_ℓ * ‖p r₁ - p r₂‖ := hℓ_lip y _ _
      _ ≤ L_ℓ * (L_p * ‖r₁ - r₂‖) := mul_le_mul_of_nonneg_left (hp r₁ r₂) hLℓ
      _ = L_ℓ * L_p * ‖r₁ - r₂‖ := by ring
  have hnet_loss_le : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ∀ y : 𝒴,
      |ℓ y (p (f_tilde x)) - ℓ y (g x)| ≤ ε / 4 := by
    intro x hx y
    have hfx : ‖f_tilde x - ShallowNetwork.evalMulti Real.sigmoid net x‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (hnet x hx).le
    calc |ℓ y (p (f_tilde x)) - ℓ y (g x)|
        ≤ L_ℓ * L_p * ‖f_tilde x - ShallowNetwork.evalMulti Real.sigmoid net x‖ :=
          hLip_comp _ _ y
      _ ≤ L_ℓ * L_p * δ := mul_le_mul_of_nonneg_left hfx (mul_nonneg hLℓ hLp)
      _ = (L_p * L_ℓ) * ((ε / 4) / (L_p * L_ℓ + 1)) := by simp only [δ]; ring
      _ ≤ (L_p * L_ℓ + 1) * ((ε / 4) / (L_p * L_ℓ + 1)) := by
          gcongr
          linarith
      _ = ε / 4 := mul_div_cancel₀ (ε / 4) hden.ne'
  have hp_cont : Continuous p := continuous_of_norm_sub_le hLp hp
  have hg_cont : Continuous g :=
    hp_cont.comp (ShallowNetwork.continuous_evalMulti _root_.continuous_sigmoid net)
  have hℓ_g_meas : AEStronglyMeasurable (fun ω ↦ ℓ (Y ω) (g (X ω))) P :=
    (hℓ_meas.comp_measurable (hY.prodMk (hg_cont.measurable.comp hX))).aestronglyMeasurable
  have hℓ_g_int : Integrable (fun ω ↦ ℓ (Y ω) (g (X ω))) P := by
    refine (hℓ0_int.norm.add (integrable_const (C_UK + ε / 4))).mono' hℓ_g_meas ?_
    filter_upwards [hX_mem] with ω hω
    have hx_ball : X ω ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hX_ball hω
    have h1 : |ℓ (Y ω) (g (X ω)) - ℓ (Y ω) (p (f_tilde (X ω)))| ≤ ε / 4 := by
      rw [abs_sub_comm]
      exact hnet_loss_le (X ω) hx_ball (Y ω)
    have h2 : |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (p 0)| ≤ C_UK := by
      calc |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (p 0)|
          ≤ L_ℓ * L_p * ‖f_tilde (X ω) - 0‖ := hLip_comp _ _ (Y ω)
        _ = L_ℓ * L_p * ‖f_tilde (X ω)‖ := by rw [sub_zero]
        _ ≤ L_ℓ * L_p * (Real.sqrt r * M_K) :=
            mul_le_mul_of_nonneg_left (hf_tilde_norm (X ω)) (mul_nonneg hLℓ hLp)
    rw [Real.norm_eq_abs]
    calc |ℓ (Y ω) (g (X ω))|
        ≤ |ℓ (Y ω) (p 0)| + |ℓ (Y ω) (g (X ω)) - ℓ (Y ω) (p 0)| := by
          have := abs_add_le (ℓ (Y ω) (p 0)) (ℓ (Y ω) (g (X ω)) - ℓ (Y ω) (p 0))
          simpa using this
      _ ≤ |ℓ (Y ω) (p 0)| + (|ℓ (Y ω) (g (X ω)) - ℓ (Y ω) (p (f_tilde (X ω)))| +
            |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (p 0)|) := by
          gcongr
          exact abs_sub_le _ _ _
      _ ≤ ‖ℓ (Y ω) (p 0)‖ + (C_UK + ε / 4) := by
          rw [Real.norm_eq_abs]
          linarith
  have hKm : MeasurableSet (X ⁻¹' K) := hX hK.isClosed.measurableSet
  have hUKm : MeasurableSet (X ⁻¹' (U \ K)) :=
    hX (hU.measurableSet.diff hK.isClosed.measurableSet)
  let B : Ω → ℝ := fun ω ↦
    (X ⁻¹' K)ᶜ.indicator Δ ω + (X ⁻¹' (U \ K)).indicator (fun _ ↦ C_UK) ω + ε / 4
  have hB_int : Integrable B P :=
    ((hΔ_int.indicator hKm.compl).add ((integrable_const C_UK).indicator hUKm)).add
      (integrable_const (ε / 4))
  have hdiff_ae : ∀ᵐ ω ∂P, ‖ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))‖ ≤ B ω := by
    filter_upwards [hX_mem] with ω hω
    have hx_ball : X ω ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hX_ball hω
    have hnet_pt : |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (g (X ω))| ≤ ε / 4 :=
      hnet_loss_le (X ω) hx_ball (Y ω)
    rw [Real.norm_eq_abs]
    have hI1_nn : 0 ≤ (X ⁻¹' K)ᶜ.indicator Δ ω :=
      Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    have hI2_nn : 0 ≤ (X ⁻¹' (U \ K)).indicator (fun _ ↦ C_UK) ω :=
      Set.indicator_nonneg (fun _ _ ↦ hCUK_nonneg) _
    by_cases hωK : X ω ∈ K
    · have hfeq : f_tilde (X ω) = f (X ω) := hf_tilde_K (X ω) hωK
      rw [← hfeq]
      dsimp only [B]
      linarith
    · have hI1 : (X ⁻¹' K)ᶜ.indicator Δ ω = Δ ω :=
        Set.indicator_of_mem (show ω ∈ (X ⁻¹' K)ᶜ from hωK) _
      by_cases hωU : X ω ∈ U
      · have hI2 : (X ⁻¹' (U \ K)).indicator (fun _ ↦ C_UK) ω = C_UK :=
          Set.indicator_of_mem (show ω ∈ X ⁻¹' (U \ K) from ⟨hωU, hωK⟩) _
        have h2 : |ℓ (Y ω) (p 0) - ℓ (Y ω) (p (f_tilde (X ω)))| ≤ C_UK := by
          calc |ℓ (Y ω) (p 0) - ℓ (Y ω) (p (f_tilde (X ω)))|
              ≤ L_ℓ * L_p * ‖0 - f_tilde (X ω)‖ := hLip_comp _ _ (Y ω)
            _ = L_ℓ * L_p * ‖f_tilde (X ω)‖ := by rw [zero_sub, norm_neg]
            _ ≤ C_UK := mul_le_mul_of_nonneg_left (hf_tilde_norm (X ω)) (mul_nonneg hLℓ hLp)
        have htri : |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))| ≤
            Δ ω + |ℓ (Y ω) (p 0) - ℓ (Y ω) (p (f_tilde (X ω)))| +
              |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (g (X ω))| := by
          calc |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))|
              ≤ |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (p 0)| +
                  |ℓ (Y ω) (p 0) - ℓ (Y ω) (g (X ω))| := abs_sub_le _ _ _
            _ ≤ Δ ω + (|ℓ (Y ω) (p 0) - ℓ (Y ω) (p (f_tilde (X ω)))| +
                  |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (g (X ω))|) := by
                gcongr
                exact abs_sub_le _ _ _
            _ = Δ ω + |ℓ (Y ω) (p 0) - ℓ (Y ω) (p (f_tilde (X ω)))| +
                  |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (g (X ω))| := by ring
        dsimp only [B]
        rw [hI1, hI2]
        linarith
      · have hfz : f_tilde (X ω) = 0 := hf_tilde_Uc (X ω) hωU
        have htri : |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))| ≤
            Δ ω + |ℓ (Y ω) (p (f_tilde (X ω))) - ℓ (Y ω) (g (X ω))| := by
          rw [hfz]
          exact abs_sub_le _ _ _
        dsimp only [B]
        rw [hI1]
        linarith
  rw [staticExpectedLoss_apply, staticExpectedLoss_apply]
  change |∫ ω, ℓ (Y ω) (p (f (X ω))) ∂P - ∫ ω, ℓ (Y ω) (g (X ω)) ∂P| ≤ ε
  rw [← integral_sub hℓ_int hℓ_g_int, ← Real.norm_eq_abs]
  have hB_int_le : ∫ ω, B ω ∂P ≤ ε := by
    have hsplit : ∫ ω, B ω ∂P =
        (∫ ω, (X ⁻¹' K)ᶜ.indicator Δ ω ∂P) +
          (∫ ω, (X ⁻¹' (U \ K)).indicator (fun _ ↦ C_UK) ω ∂P) +
          ∫ _ω, ε / 4 ∂P := by
      dsimp only [B]
      rw [integral_add
          (f := fun ω ↦ (X ⁻¹' K)ᶜ.indicator Δ ω + (X ⁻¹' (U \ K)).indicator (fun _ ↦ C_UK) ω)
          (g := fun _ ↦ ε / 4)
          ((hΔ_int.indicator hKm.compl).add ((integrable_const C_UK).indicator hUKm))
          (integrable_const (ε / 4)),
        integral_add
          (f := (X ⁻¹' K)ᶜ.indicator Δ)
          (g := (X ⁻¹' (U \ K)).indicator (fun _ ↦ C_UK))
          (hΔ_int.indicator hKm.compl)
          ((integrable_const C_UK).indicator hUKm)]
    have hI2_int : ∫ ω, (X ⁻¹' (U \ K)).indicator (fun _ ↦ C_UK) ω ∂P ≤ ε / 4 := by
      rw [integral_indicator_const _ hUKm, smul_eq_mul]
      calc P.real (X ⁻¹' (U \ K)) * C_UK
          ≤ ((ε / 4) / C_U) * C_UK := mul_le_mul_of_nonneg_right hPUK_real hCUK_nonneg
        _ ≤ ((ε / 4) / C_U) * C_U := by
            refine mul_le_mul_of_nonneg_left (by linarith) ?_
            exact (div_pos (by linarith) hCU_pos).le
        _ = ε / 4 := div_mul_cancel₀ (ε / 4) hCU_pos.ne'
    have hc_int : ∫ _ω, ε / 4 ∂P = ε / 4 := by
      simp [MeasureTheory.integral_const, Measure.real]
    rw [hsplit, hc_int]
    linarith
  exact (norm_integral_le_of_norm_le hB_int hdiff_ae).trans hB_int_le

/-- Uniform pointwise and expected-loss universal approximation of a composite decision map
$m = p \circ f$ by multi-output shallow sigmoid neural networks on a bounded domain
`X_dom ⊆ ℝ^d` whenever $f$ extends continuously to `closure X_dom`. -/
theorem cor_universal_approx_loss_of_isBounded_closure
    {d r : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {X_dom : Set (EuclideanSpace ℝ (Fin d))}
    (hX_bdd : Bornology.IsBounded X_dom)
    (hX_mem : ∀ᵐ ω ∂P, X ω ∈ X_dom)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f (closure X_dom))
    {p : EuclideanSpace ℝ (Fin r) → 𝒜} {L_p : ℝ}
    (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    {ℓ : 𝒴 → 𝒜 → ℝ} {L_ℓ : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hℓ_lip : ∀ y a₁ a₂, |ℓ y a₁ - ℓ y a₂| ≤ L_ℓ * ‖a₁ - a₂‖)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    (hℓ_int : Integrable (fun ω ↦ ℓ (Y ω) (p (f (X ω)))) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : ShallowNetwork.MultiParams d r N),
      (∀ x ∈ X_dom, ∀ y : 𝒴,
        |ℓ y (p (f x)) - ℓ y (p (ShallowNetwork.evalMulti Real.sigmoid net x))| ≤ ε) ∧
      |staticExpectedLoss P X Y ℓ (p ∘ f) -
        staticExpectedLoss P X Y ℓ (p ∘ ShallowNetwork.evalMulti Real.sigmoid net)| ≤ ε := by
  let δ : ℝ := ε / (L_p * L_ℓ + 1)
  have hden : 0 < L_p * L_ℓ + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨N, net, hnet⟩ :=
    ShallowNetwork.exists_evalMulti_sigmoid_norm_sub_lt_of_isBounded hX_bdd hf hδ
  have hpt : ∀ x ∈ X_dom, ∀ y : 𝒴,
      |ℓ y (p (f x)) - ℓ y (p (ShallowNetwork.evalMulti Real.sigmoid net x))| ≤ ε := by
    intro x hx y
    have hfx : ‖f x - ShallowNetwork.evalMulti Real.sigmoid net x‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (hnet x hx).le
    calc |ℓ y (p (f x)) - ℓ y (p (ShallowNetwork.evalMulti Real.sigmoid net x))|
        ≤ L_ℓ * ‖p (f x) - p (ShallowNetwork.evalMulti Real.sigmoid net x)‖ :=
          hℓ_lip y _ _
      _ ≤ L_ℓ * (L_p * ‖f x - ShallowNetwork.evalMulti Real.sigmoid net x‖) :=
          mul_le_mul_of_nonneg_left (hp _ _) hLℓ
      _ ≤ L_ℓ * (L_p * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfx hLp) hLℓ
      _ = (L_p * L_ℓ) * (ε / (L_p * L_ℓ + 1)) := by simp only [δ]; ring
      _ ≤ (L_p * L_ℓ + 1) * (ε / (L_p * L_ℓ + 1)) := by
          gcongr
          linarith
      _ = ε := mul_div_cancel₀ ε hden.ne'
  refine ⟨N, net, hpt, ?_⟩
  have hp_cont : Continuous p := continuous_of_norm_sub_le hLp hp
  have hg_cont : Continuous (fun x ↦ p (ShallowNetwork.evalMulti Real.sigmoid net x)) :=
    hp_cont.comp (ShallowNetwork.continuous_evalMulti _root_.continuous_sigmoid net)
  have hnet_meas : AEStronglyMeasurable
      (fun ω ↦ ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω)))) P :=
    (hℓ_meas.comp_measurable (hY.prodMk (hg_cont.measurable.comp hX))).aestronglyMeasurable
  have hdiff_ae : ∀ᵐ ω ∂P,
      ‖ℓ (Y ω) (p (f (X ω))) -
        ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω)))‖ ≤ ε :=
    hX_mem.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]
      exact hpt (X ω) hω (Y ω)
  have hdiff_int : Integrable (fun ω ↦
      ℓ (Y ω) (p (f (X ω))) -
        ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω)))) P :=
    (integrable_const ε).mono' (hℓ_int.aestronglyMeasurable.sub hnet_meas) hdiff_ae
  have hnet_int : Integrable
      (fun ω ↦ ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω)))) P := by
    have hsub : (fun ω ↦ ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω)))) =
        fun ω ↦ ℓ (Y ω) (p (f (X ω))) -
          (ℓ (Y ω) (p (f (X ω))) -
            ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω)))) := by
      funext ω
      ring
    rw [hsub]
    exact hℓ_int.sub hdiff_int
  rw [staticExpectedLoss_apply, staticExpectedLoss_apply]
  change |∫ ω, ℓ (Y ω) (p (f (X ω))) ∂P -
      ∫ ω, ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω))) ∂P| ≤ ε
  rw [← integral_sub hℓ_int hnet_int, ← Real.norm_eq_abs]
  have hle : ‖∫ ω, (ℓ (Y ω) (p (f (X ω))) -
        ℓ (Y ω) (p (ShallowNetwork.evalMulti Real.sigmoid net (X ω)))) ∂P‖ ≤
      ∫ _ω, ε ∂P :=
    norm_integral_le_of_norm_le (integrable_const ε) hdiff_ae
  simpa [MeasureTheory.integral_const, Measure.real] using hle

/-- Compact-domain specialization of uniform pointwise and expected-loss universal approximation
by multi-output shallow sigmoid neural networks. -/
theorem cor_universal_approx_loss_of_isCompact
    {d r : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hX_mem : ∀ᵐ ω ∂P, X ω ∈ K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f K)
    {p : EuclideanSpace ℝ (Fin r) → 𝒜} {L_p : ℝ}
    (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    {ℓ : 𝒴 → 𝒜 → ℝ} {L_ℓ : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hℓ_lip : ∀ y a₁ a₂, |ℓ y a₁ - ℓ y a₂| ≤ L_ℓ * ‖a₁ - a₂‖)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    (hℓ_int : Integrable (fun ω ↦ ℓ (Y ω) (p (f (X ω)))) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : ShallowNetwork.MultiParams d r N),
      (∀ x ∈ K, ∀ y : 𝒴,
        |ℓ y (p (f x)) - ℓ y (p (ShallowNetwork.evalMulti Real.sigmoid net x))| ≤ ε) ∧
      |staticExpectedLoss P X Y ℓ (p ∘ f) -
        staticExpectedLoss P X Y ℓ (p ∘ ShallowNetwork.evalMulti Real.sigmoid net)| ≤ ε :=
  cor_universal_approx_loss_of_isBounded_closure hX hY hK.isBounded hX_mem
    (by rwa [hK.isClosed.closure_eq]) hLp hp hLℓ hℓ_lip hℓ_meas hℓ_int hε

/-- Expected-loss universal approximation of $m = p \circ f$ by multi-output shallow sigmoid
neural networks on any measurable support set `X_dom ⊆ ℝ^d` where $f$ is continuous on `X_dom`
(without compactness or continuity on `closure X_dom`), assuming uniform loss boundedness
`IsBoundedLoss ℓ B_ℓ`. -/
theorem cor_universal_approx_loss_of_measurable_boundedLoss
    {d r : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y)
    {X_dom : Set (EuclideanSpace ℝ (Fin d))}
    (hX_meas : MeasurableSet X_dom)
    (hX_mem : ∀ᵐ ω ∂P, X ω ∈ X_dom)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f X_dom)
    {p : EuclideanSpace ℝ (Fin r) → 𝒜} {L_p : ℝ}
    (hLp : 0 ≤ L_p) (hp : ∀ r₁ r₂, ‖p r₁ - p r₂‖ ≤ L_p * ‖r₁ - r₂‖)
    {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ L_ℓ : ℝ}
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hLℓ : 0 ≤ L_ℓ) (hℓ_lip : ∀ y a₁ a₂, |ℓ y a₁ - ℓ y a₂| ≤ L_ℓ * ‖a₁ - a₂‖)
    (hℓ_meas : StronglyMeasurable (Function.uncurry ℓ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : ShallowNetwork.MultiParams d r N),
      |staticExpectedLoss P X Y ℓ (p ∘ f) -
        staticExpectedLoss P X Y ℓ (p ∘ ShallowNetwork.evalMulti Real.sigmoid net)| ≤ ε := by
  have ⟨hB_nonneg, hB_bd⟩ := isBoundedLoss_iff.mp hB
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P.map X
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμXc : μ X_domᶜ = 0 := by
    rw [Measure.map_apply hX hX_meas.compl]
    exact ae_iff.mp hX_mem
  have hden_lip : 0 < L_p * L_ℓ + 1 := by positivity
  have hden_bd : 0 < 2 * B_ℓ + 1 := by linarith
  let δ : ℝ := (ε / 2) / (L_p * L_ℓ + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) hden_lip
  let η_real : ℝ := (ε / 2) / (2 * B_ℓ + 1)
  have hη_real : 0 < η_real := div_pos (half_pos hε) hden_bd
  let η : ℝ≥0∞ := ENNReal.ofReal η_real
  have hη : 0 < η := ENNReal.ofReal_pos.mpr hη_real
  obtain ⟨K, _, hK, _, hμKc, N, net, hnet⟩ :=
    ShallowNetwork.exists_evalMulti_sigmoid_subset_compact_norm_sub_lt (μ := μ)
      hX_meas hμXc hf hδ hη
  refine ⟨N, net, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → 𝒜 := fun x ↦
    p (ShallowNetwork.evalMulti Real.sigmoid net x)
  have hp_cont : Continuous p := continuous_of_norm_sub_le hLp hp
  have hg_cont : Continuous g :=
    hp_cont.comp (ShallowNetwork.continuous_evalMulti _root_.continuous_sigmoid net)
  have hnet_meas : AEStronglyMeasurable (fun ω ↦ ℓ (Y ω) (g (X ω))) P :=
    (hℓ_meas.comp_measurable (hY.prodMk (hg_cont.measurable.comp hX))).aestronglyMeasurable
  have hf_ind_meas : Measurable (X_dom.indicator f) :=
    measurable_indicator_of_continuousOn hX_meas hf
  have hf_meas : AEStronglyMeasurable (fun ω ↦ ℓ (Y ω) (p (f (X ω)))) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ℓ (Y ω) (p (X_dom.indicator f (X ω)))) :=
      hℓ_meas.comp_measurable
        (hY.prodMk ((hp_cont.measurable.comp hf_ind_meas).comp hX))
    refine hsm.aestronglyMeasurable.congr (hX_mem.mono fun ω hω ↦ ?_)
    simp [Set.indicator_of_mem hω]
  have hℓ_f_int : Integrable (fun ω ↦ ℓ (Y ω) (p (f (X ω)))) P :=
    (integrable_const B_ℓ).mono' hf_meas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hB_bd (Y ω) _)
  have hℓ_g_int : Integrable (fun ω ↦ ℓ (Y ω) (g (X ω))) P :=
    (integrable_const B_ℓ).mono' hnet_meas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hB_bd (Y ω) _)
  let E : Set Ω := X ⁻¹' K
  have hEm : MeasurableSet E := hX hK.isClosed.measurableSet
  have hPEc : P Eᶜ < ENNReal.ofReal η_real :=
    calc P Eᶜ = P (X ⁻¹' Kᶜ) := rfl
      _ = μ Kᶜ := (Measure.map_apply hX hK.isClosed.measurableSet.compl).symm
      _ < η := hμKc
  have hPEc_real : P.real Eᶜ ≤ η_real := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hη_real.le]
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hPEc).le
  have hPE_real : P.real E ≤ 1 := by
    calc P.real E
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ E)
      _ = 1 := probReal_univ
  have hpt_on_E : ∀ ω ∈ E, |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))| ≤ ε / 2 := by
    intro ω hω
    have hfx : ‖f (X ω) - ShallowNetwork.evalMulti Real.sigmoid net (X ω)‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (hnet (X ω) hω).le
    calc |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))|
        ≤ L_ℓ * ‖p (f (X ω)) - g (X ω)‖ := hℓ_lip (Y ω) _ _
      _ ≤ L_ℓ * (L_p * ‖f (X ω) - ShallowNetwork.evalMulti Real.sigmoid net (X ω)‖) :=
          mul_le_mul_of_nonneg_left (hp _ _) hLℓ
      _ ≤ L_ℓ * (L_p * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfx hLp) hLℓ
      _ = (L_p * L_ℓ) * ((ε / 2) / (L_p * L_ℓ + 1)) := by simp only [δ]; ring
      _ ≤ (L_p * L_ℓ + 1) * ((ε / 2) / (L_p * L_ℓ + 1)) := by
          gcongr
          linarith
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hden_lip.ne'
  have hpt_all : ∀ ω, |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))| ≤ 2 * B_ℓ := fun ω ↦ by
    calc |ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))|
        ≤ |ℓ (Y ω) (p (f (X ω)))| + |ℓ (Y ω) (g (X ω))| := abs_sub _ _
      _ ≤ B_ℓ + B_ℓ := add_le_add (hB_bd (Y ω) _) (hB_bd (Y ω) _)
      _ = 2 * B_ℓ := by ring
  let dom : Ω → ℝ := fun ω ↦
    E.indicator (fun _ ↦ ε / 2) ω + Eᶜ.indicator (fun _ ↦ 2 * B_ℓ) ω
  have hdom_int : Integrable dom P :=
    ((integrable_const (ε / 2)).indicator hEm).add
      ((integrable_const (2 * B_ℓ)).indicator hEm.compl)
  have hdom_le : ∀ ω, ‖ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))‖ ≤ dom ω := fun ω ↦ by
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ E
    · simp only [dom, Set.indicator_of_mem hω,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
      exact hpt_on_E ω hω
    · simp only [dom, Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω),
        zero_add]
      exact hpt_all ω
  rw [staticExpectedLoss_apply, staticExpectedLoss_apply]
  change |∫ ω, ℓ (Y ω) (p (f (X ω))) ∂P - ∫ ω, ℓ (Y ω) (g (X ω)) ∂P| ≤ ε
  rw [← integral_sub hℓ_f_int hℓ_g_int, ← Real.norm_eq_abs]
  have hdom_integral : ∫ ω, dom ω ∂P = P.real E * (ε / 2) + P.real Eᶜ * (2 * B_ℓ) := by
    rw [integral_add ((integrable_const (ε / 2)).indicator hEm)
        ((integrable_const (2 * B_ℓ)).indicator hEm.compl),
      integral_indicator_const _ hEm, integral_indicator_const _ hEm.compl,
      smul_eq_mul, smul_eq_mul]
  calc ‖∫ ω, (ℓ (Y ω) (p (f (X ω))) - ℓ (Y ω) (g (X ω))) ∂P‖
      ≤ ∫ ω, dom ω ∂P :=
        norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall hdom_le)
    _ = P.real E * (ε / 2) + P.real Eᶜ * (2 * B_ℓ) := hdom_integral
    _ ≤ 1 * (ε / 2) + η_real * (2 * B_ℓ) :=
        add_le_add (mul_le_mul_of_nonneg_right hPE_real (half_pos hε).le)
          (mul_le_mul_of_nonneg_right hPEc_real (by linarith))
    _ ≤ ε / 2 + η_real * (2 * B_ℓ + 1) := by
        have hmul : η_real * (2 * B_ℓ) ≤ η_real * (2 * B_ℓ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hη_real.le
        linarith
    _ = ε := by
        have hcancel : η_real * (2 * B_ℓ + 1) = ε / 2 :=
          div_mul_cancel₀ (ε / 2) hden_bd.ne'
        linarith

/-- One-sided expected-loss suboptimality bounds deduced from the absolute expected-loss gap
$|\mathbb{E}[\ell(Y, (p \circ f)(X))] - \mathbb{E}[\ell(Y, (p \circ f_w)(X))]| \le \varepsilon$.
-/
theorem cor_universal_approx_loss_upper_bounds
    {Ω 𝒳 ℛ 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → 𝒳} {Y : Ω → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ}
    {f f_w : 𝒳 → ℛ} {p : ℛ → 𝒜} {ε : ℝ}
    (h : |staticExpectedLoss P X Y ℓ (p ∘ f) - staticExpectedLoss P X Y ℓ (p ∘ f_w)| ≤ ε) :
    staticExpectedLoss P X Y ℓ (p ∘ f) ≤ staticExpectedLoss P X Y ℓ (p ∘ f_w) + ε ∧
      staticExpectedLoss P X Y ℓ (p ∘ f_w) ≤ staticExpectedLoss P X Y ℓ (p ∘ f) + ε := by
  have ⟨h1, h2⟩ := abs_sub_le_iff.mp h
  exact ⟨by linarith, by linarith⟩

end LossApproximation

/-! ### Sharpness counterexample and intended-domain witnesses -/

section Witnesses

/-- Counterexample showing that continuity on a bounded noncompact set `X_dom = (0, 1) ⊂ ℝ¹`
does not suffice for uniform approximation by multi-output shallow sigmoid networks:
`f(x) = (x₀)⁻¹` is continuous on the bounded set `X_dom`, yet no `ShallowNetwork.MultiParams 1 1 N`
approximates `f` within `1` uniformly on `X_dom`. -/
theorem cor_universal_approx_loss_noncompact_uniform_step_counterexample :
    let X_dom : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 1}
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![(x.ofLp 0)⁻¹]
    Bornology.IsBounded X_dom ∧
      ContinuousOn f X_dom ∧
      ¬ ∃ (N : ℕ) (net : ShallowNetwork.MultiParams 1 1 N),
        ∀ x ∈ X_dom, ‖f x - ShallowNetwork.evalMulti Real.sigmoid net x‖ < 1 := by
  intro X_dom f
  refine ⟨?_, ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq hx.1.le]
    exact hx.2.le
  · let L := (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
    have hfeq : f = L ∘ fun x (_ : Fin 1) ↦ (x.ofLp 0)⁻¹ := by
      funext x
      ext i
      fin_cases i
      rfl
    rw [hfeq]
    refine L.continuous.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
    refine continuousOn_pi.mpr fun _ ↦ ?_
    exact continuousOn_inv₀.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousOn
      fun x hx ↦ hx.1.ne'
  · rintro ⟨N, net, hnet⟩
    let P : ShallowNetwork.Params 1 N := ⟨net.outputWeights 0, net.dirs, net.biases⟩
    refine ShallowNetwork.witness_noncompact_not_sigmoid_approx_fin1 ⟨N, P, fun x hx0 hx1 ↦ ?_⟩
    have hx : x ∈ X_dom := ⟨hx0, hx1⟩
    have heval : ShallowNetwork.eval Real.sigmoid P x =
        (ShallowNetwork.evalMulti Real.sigmoid net x).ofLp 0 := by
      rw [ShallowNetwork.eval_def, ShallowNetwork.evalMulti_apply]
    rw [heval]
    have hsub : |(ShallowNetwork.evalMulti Real.sigmoid net x).ofLp 0 - (x.ofLp 0)⁻¹| =
        ‖(ShallowNetwork.evalMulti Real.sigmoid net x - f x).ofLp 0‖ := by
      rw [Real.norm_eq_abs]
      rfl
    calc |(ShallowNetwork.evalMulti Real.sigmoid net x).ofLp 0 - (x.ofLp 0)⁻¹|
        = ‖(ShallowNetwork.evalMulti Real.sigmoid net x - f x).ofLp 0‖ := hsub
      _ ≤ ‖ShallowNetwork.evalMulti Real.sigmoid net x - f x‖ := PiLp.norm_apply_le _ 0
      _ = ‖f x - ShallowNetwork.evalMulti Real.sigmoid net x‖ := norm_sub_rev _ _
      _ < 1 := hnet x hx

/-- Concrete non-degenerate two-dimensional intended-domain witness confirming joint satisfiability
of `cor_universal_approx_loss_of_isCompact` on `K = closedBall 0 1 ⊆ ℝ²` with a two-point
probability measure, Lipschitz prescriptor `r ↦ (1 / 2) • r`, and bounded 1-Lipschitz loss
`ℓ(y, a) = ‖a - y‖ / (1 + ‖a - y‖)`. -/
theorem witness_cor_universal_approx_loss_fin2 :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let X : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
      if b then WithLp.toLp 2 ![(1 / 2 : ℝ), 0] else WithLp.toLp 2 ![0, (1 / 2 : ℝ)]
    let Y : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
      if b then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![0, (-1 : ℝ)]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ (1 / 2 : ℝ) • r
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y a ↦ ‖a - y‖ / (1 + ‖a - y‖)
    ∃ (N : ℕ) (net : ShallowNetwork.MultiParams 2 2 N),
      (∀ x ∈ K, ∀ y : EuclideanSpace ℝ (Fin 2),
        |ℓ y (p x) - ℓ y (p (ShallowNetwork.evalMulti Real.sigmoid net x))| ≤ 1 / 10) ∧
      |staticExpectedLoss P X Y ℓ (p ∘ id) -
        staticExpectedLoss P X Y ℓ (p ∘ ShallowNetwork.evalMulti Real.sigmoid net)| ≤ 1 / 10 := by
  intro P X Y K p ℓ
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  have hX_mem : ∀ᵐ b ∂P, X b ∈ K := Filter.Eventually.of_forall fun b ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    cases b <;> simp [X] <;> norm_num
  have hp_lip : ∀ r₁ r₂ : EuclideanSpace ℝ (Fin 2), ‖p r₁ - p r₂‖ ≤ (1 / 2 : ℝ) * ‖r₁ - r₂‖ := by
    intro r₁ r₂
    simp only [p, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      le_rfl]
  have hℓ_lip : ∀ y a₁ a₂ : EuclideanSpace ℝ (Fin 2), |ℓ y a₁ - ℓ y a₂| ≤ 1 * ‖a₁ - a₂‖ := by
    intro y a₁ a₂
    rw [one_mul]
    exact abs_boundedMetricLoss_sub_le y a₁ a₂
  have hℓ_meas : StronglyMeasurable (Function.uncurry ℓ) := stronglyMeasurable_boundedMetricLoss
  have hℓ_int : Integrable (fun b ↦ ℓ (Y b) (p (id (X b)))) P := by
    have hB := (isBoundedLoss_iff.mp (isBoundedLoss_boundedMetricLoss
      (E := EuclideanSpace ℝ (Fin 2)))).2
    have hsm : StronglyMeasurable (fun b ↦ ℓ (Y b) (p (id (X b)))) :=
      (Measurable.of_discrete : Measurable (fun b ↦ ℓ (Y b) (p (id (X b))))).stronglyMeasurable
    exact (integrable_const (1 : ℝ)).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hB (Y b) _)
  exact cor_universal_approx_loss_of_isCompact (P := P) Measurable.of_discrete
    Measurable.of_discrete (isCompact_closedBall 0 1) hX_mem continuous_id.continuousOn
    (by norm_num) hp_lip zero_le_one hℓ_lip hℓ_meas hℓ_int (by norm_num)

/-- Intended-domain witness instantiating `cor_universal_approx_loss_of_measurable_boundedLoss` on
the exact bounded noncompact domain `X_dom = (0, 1) ⊂ ℝ¹` and unbounded continuous map
`f(x) = (x₀)⁻¹` where uniform approximation fails, showing expected-loss approximation still holds
under `IsBoundedLoss`. -/
theorem witness_cor_universal_approx_loss_noncompact_fin1 :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let X : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦
      if b then WithLp.toLp 2 ![(1 / 4 : ℝ)] else WithLp.toLp 2 ![(3 / 4 : ℝ)]
    let Y : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦
      if b then WithLp.toLp 2 ![(1 : ℝ)] else WithLp.toLp 2 ![(2 : ℝ)]
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![(x.ofLp 0)⁻¹]
    let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y a ↦ ‖a - y‖ / (1 + ‖a - y‖)
    ∃ (N : ℕ) (net : ShallowNetwork.MultiParams 1 1 N),
      |staticExpectedLoss P X Y ℓ (id ∘ f) -
        staticExpectedLoss P X Y ℓ (id ∘ ShallowNetwork.evalMulti Real.sigmoid net)| ≤ 1 / 10 := by
  intro P X Y f ℓ
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let X_dom : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 1}
  have hX_meas : MeasurableSet X_dom := by
    have hopen : IsOpen X_dom :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
    exact hopen.measurableSet
  have hX_mem : ∀ᵐ b ∂P, X b ∈ X_dom := Filter.Eventually.of_forall fun b ↦ by
    cases b <;> norm_num [X, X_dom]
  have hf_cont : ContinuousOn f X_dom :=
    cor_universal_approx_loss_noncompact_uniform_step_counterexample.2.1
  have hℓ_lip : ∀ y a₁ a₂ : EuclideanSpace ℝ (Fin 1), |ℓ y a₁ - ℓ y a₂| ≤ 1 * ‖a₁ - a₂‖ := by
    intro y a₁ a₂
    rw [one_mul]
    exact abs_boundedMetricLoss_sub_le y a₁ a₂
  exact cor_universal_approx_loss_of_measurable_boundedLoss (P := P)
    Measurable.of_discrete Measurable.of_discrete hX_meas hX_mem hf_cont
    zero_le_one (fun r₁ r₂ ↦ by rw [one_mul]; rfl) isBoundedLoss_boundedMetricLoss
    zero_le_one hℓ_lip stronglyMeasurable_boundedMetricLoss (by norm_num)

/-- Separating noncompact, unbounded-feature, unbounded-loss witness instantiating
`cor_universal_approx_loss_of_isBounded` on `X_dom = (0, 1) ⊂ ℝ¹`, `f(x) = (x₀)⁻¹`,
`X n = 2^{-(n+1)}` under the geometric probability measure `P({n}) = (2 / 3) * (1 / 3)^n`,
and unbounded 1-Lipschitz loss `ℓ(y, a) = ‖a - y‖`. -/
theorem witness_cor_universal_approx_loss_unbounded_fin1 :
    let P : Measure ℕ :=
      Measure.sum fun n : ℕ ↦ ((2 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ n) • Measure.dirac n
    let X : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
      WithLp.toLp 2 ![(2 : ℝ) ^ (-(n + 1 : ℤ))]
    let Y : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![(x.ofLp 0)⁻¹]
    let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y a ↦ ‖a - y‖
    ∃ (N : ℕ) (net : ShallowNetwork.MultiParams 1 1 N),
      |staticExpectedLoss P X Y ℓ (id ∘ f) -
        staticExpectedLoss P X Y ℓ (id ∘ ShallowNetwork.evalMulti Real.sigmoid net)| ≤ 1 / 10 := by
  intro P X Y f ℓ
  have h13 : (1 : ℝ≥0∞) = 2 / 3 + 1 / 3 := by
    rw [← ENNReal.add_div]
    norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
  have hsub13 : (1 : ℝ≥0∞) - 1 / 3 = 2 / 3 :=
    ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by norm_num) (by norm_num)) h13
  have hsub23 : (1 : ℝ≥0∞) - 2 / 3 = 1 / 3 :=
    ENNReal.sub_eq_of_eq_add_rev (ENNReal.div_ne_top (by norm_num) (by norm_num)) h13
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub13]
    exact ENNReal.mul_inv_cancel (by norm_num)
      (ENNReal.div_ne_top (by norm_num) (by norm_num))⟩
  let X_dom : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 1}
  have hX_meas : MeasurableSet X_dom := by
    have hopen : IsOpen X_dom :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
    exact hopen.measurableSet
  have hX_bdd : Bornology.IsBounded X_dom :=
    cor_universal_approx_loss_noncompact_uniform_step_counterexample.1
  have hX_mem : ∀ᵐ n ∂P, X n ∈ X_dom := Filter.Eventually.of_forall fun n ↦ by
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (n + 1) :=
      one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hz : (X n).ofLp 0 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      simp only [X, Matrix.cons_val_zero, zpow_neg]
      norm_cast
    rw [Set.mem_ofPred_eq, hz]
    exact ⟨inv_pos.mpr hpow_pos, inv_lt_one_of_one_lt₀ hpow_gt⟩
  have hf_cont : ContinuousOn f X_dom :=
    cor_universal_approx_loss_noncompact_uniform_step_counterexample.2.1
  have hℓ_lip : ∀ y a₁ a₂ : EuclideanSpace ℝ (Fin 1), |ℓ y a₁ - ℓ y a₂| ≤ 1 * ‖a₁ - a₂‖ := by
    intro y a₁ a₂
    rw [one_mul]
    calc |‖a₁ - y‖ - ‖a₂ - y‖|
        ≤ ‖(a₁ - y) - (a₂ - y)‖ := abs_norm_sub_norm_le _ _
      _ = ‖a₁ - a₂‖ := by rw [sub_sub_sub_cancel_right]
  have hℓ_meas : StronglyMeasurable (Function.uncurry ℓ) :=
    (continuous_snd.sub continuous_fst).norm.stronglyMeasurable
  have hℓ0_int : Integrable (fun n ↦ ℓ (Y n) (id 0)) P := by
    have hzero : (fun n ↦ ℓ (Y n) (id 0)) = 0 := by
      ext n
      simp [ℓ, Y]
    rw [hzero]
    exact integrable_zero _ _ P
  have hℓ_int : Integrable (fun n ↦ ℓ (Y n) (id (f (X n)))) P := by
    refine ⟨(Measurable.of_discrete :
      Measurable (fun n ↦ ℓ (Y n) (id (f (X n))))).stronglyMeasurable.aestronglyMeasurable, ?_⟩
    change ∫⁻ n, ‖ℓ (Y n) (id (f (X n)))‖ₑ ∂P < ⊤
    have hterm : ∀ n : ℕ, ‖ℓ (Y n) (id (f (X n)))‖ₑ = 2 * (2 : ℝ≥0∞) ^ n := fun n ↦ by
      have hfx : (f (X n)).ofLp 0 = (2 : ℝ) ^ (n + 1) := by
        simp only [f, X, Matrix.cons_val_zero, zpow_neg, inv_inv]
        norm_cast
      have hnorm : ‖ℓ (Y n) (id (f (X n)))‖ = 2 * (2 : ℝ) ^ n := by
        simp only [ℓ, Y, id_eq, sub_zero]
        rw [Real.norm_of_nonneg (norm_nonneg _), EuclideanSpace.norm_eq, Fin.sum_univ_one, hfx,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity), pow_succ']
      rw [← ofReal_norm, hnorm, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    simp only [P, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hsum : (∑' n : ℕ, ((2 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ n) *
        ‖ℓ (Y n) (id (f (X n)))‖ₑ) = 4 := by
      calc ∑' n : ℕ, ((2 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ n) * ‖ℓ (Y n) (id (f (X n)))‖ₑ
          = ∑' n : ℕ, ((2 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ n) * (2 * (2 : ℝ≥0∞) ^ n) := by
            refine tsum_congr fun n ↦ by rw [hterm n]
        _ = ∑' n : ℕ, (4 / 3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) ^ n := by
            refine tsum_congr fun n ↦ ?_
            calc ((2 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ n) * (2 * (2 : ℝ≥0∞) ^ n)
                = ((2 / 3 : ℝ≥0∞) * 2) * ((1 / 3 : ℝ≥0∞) * 2) ^ n := by
                  rw [mul_pow]; ring
              _ = (4 / 3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) ^ n := by
                  simp only [div_eq_mul_inv]
                  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
                  ring
        _ = (4 / 3 : ℝ≥0∞) * (1 - (2 / 3 : ℝ≥0∞))⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        _ = (4 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞)⁻¹ := by rw [hsub23]
        _ = 4 := by
            rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, inv_inv, mul_assoc,
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    rw [hsum]
    norm_num
  exact cor_universal_approx_loss_of_isBounded (P := P)
    Measurable.of_discrete Measurable.of_discrete hX_meas hX_bdd hX_mem hf_cont
    zero_le_one (fun r₁ r₂ ↦ by rw [one_mul]; rfl) zero_le_one hℓ_lip hℓ_meas hℓ_int
    hℓ0_int (by norm_num)

end Witnesses

end Papers.arxiv_2306_04174
