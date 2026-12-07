module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.RateSequence
public import Papers.arxiv_2310_07039.SnowflakingCover
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform Convergence Rates for Lipschitz Interpolation and Feasible Systems Set Bounds

Uniform $L^\infty$ convergence rate `a_n = (n⁻¹ log n)^(α / (d + η α))` for standard Lipschitz
interpolation, feasible systems set envelopes (`altLipschitzCeiling`, `altLipschitzFloor`), and
asymmetric boundary-regression envelopes (`asymLipschitzCeiling`, `asymLipschitzFloor`) on compact
regular subsets of `PiLp p (fun _ : Fin d ↦ ℝ)` endowed with the `α`-snowflaked metric
`d(x, y) = ‖x - y‖_p ^ α`.

## Main declarations

- `Papers.arxiv_2310_07039.lipschitzInterp_convergence_rate`,
  `Papers.arxiv_2310_07039.limsup_iSup_lipschitzInterp_convergence_rate`: uniform convergence rate
  `O((n⁻¹ log n)^(α / (d + η α)))` for `lipschitzInterp` (Theorem 3.5).
- `Papers.arxiv_2310_07039.altLipschitzCeiling_convergence_rate`,
  `Papers.arxiv_2310_07039.altLipschitzFloor_convergence_rate`: uniform convergence rates for the
  feasible systems set upper and lower bounds (Corollary 3.6).
- `Papers.arxiv_2310_07039.asymLipschitzCeiling_convergence_rate`,
  `Papers.arxiv_2310_07039.asymLipschitzFloor_convergence_rate`: uniform convergence rates for
  asymmetric boundary-regression predictors (`Section 3`, asymmetric remark).

## Source correspondence

- Theorem 3.5 (`autosam.tex:390-396`) and Appendix B: `lipschitzInterp_convergence_rate`,
  `limsup_iSup_lipschitzInterp_convergence_rate`.
- Corollary 3.6 (`autosam.tex:455-458`): `altLipschitzCeiling_convergence_rate`,
  `altLipschitzFloor_convergence_rate`.
- Asymmetric boundary regression remark (`autosam.tex`, Section 3):
  `asymLipschitzCeiling_convergence_rate`, `asymLipschitzFloor_convergence_rate`.

## Formalization Notes

None in the theorem statements; the proof avoids the unproved conditioning steps `(**)` and
`(***)` in Appendix B of `autosam.tex` by combining an unconditioned covering union bound with the
independent-block concentration inequality `prob_goodHit_badNoise_le` and multiplicative Chernoff
lower-tail bound `prob_badHit_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Metric.Snowflaking (toSnowflaking ofSnowflaking dist_toSnowflaking_toSnowflaking
  continuous_toSnowflaking)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Helper Lemmas and Asymmetric Deterministic Envelopes -/

section Helpers

lemma rangeSucc_nonempty (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

lemma abs_asymLipschitzCeiling_sub_le_const {X ι : Type*} [PseudoMetricSpace X]
    (I : Finset ι) (hI : I.Nonempty) {s : ι → X} {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X}
    {Lstar L e₁ e₂ D : ℝ} (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L) (he : ∀ i ∈ I, e i ∈ Set.Icc e₁ e₂)
    (hs : ∀ i ∈ I, s i ∈ 𝓧) (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D) {x : X} (hx : x ∈ 𝓧) :
    |asymLipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L e₁ x - f x| ≤
      (e₂ - e₁) + (Lstar + L) * D := by
  have hbase := abs_asymLipschitzCeiling_sub_le (I := I) (J := I) hI Finset.Subset.rfl
    hLip hL he hs hx
  have ⟨i₀, hi₀⟩ := hI
  have hinf : I.inf' hI (fun i ↦ e i + (Lstar + L) * dist x (s i)) ≤
      e₂ + (Lstar + L) * D := by
    refine (Finset.inf'_le (fun i ↦ e i + (Lstar + L) * dist x (s i)) hi₀).trans ?_
    have he₀ : e i₀ ≤ e₂ := (he i₀ hi₀).2
    have hLn : 0 ≤ Lstar + L := by linarith
    have hd₀ : (Lstar + L) * dist x (s i₀) ≤ (Lstar + L) * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i₀) (hs i₀ hi₀)) hLn
    linarith
  linarith

lemma abs_asymLipschitzFloor_sub_le_const {X ι : Type*} [PseudoMetricSpace X]
    (I : Finset ι) (hI : I.Nonempty) {s : ι → X} {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X}
    {Lstar L e₁ e₂ D : ℝ} (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L) (he : ∀ i ∈ I, e i ∈ Set.Icc e₁ e₂)
    (hs : ∀ i ∈ I, s i ∈ 𝓧) (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D) {x : X} (hx : x ∈ 𝓧) :
    |asymLipschitzFloor I hI s (fun i ↦ f (s i) + e i) L e₂ x - f x| ≤
      (e₂ - e₁) + (Lstar + L) * D := by
  have hbase := abs_asymLipschitzFloor_sub_le (I := I) (J := I) hI Finset.Subset.rfl
    hLip hL he hs hx
  have ⟨i₀, hi₀⟩ := hI
  have hsup : e₁ - (Lstar + L) * D ≤
      I.sup' hI (fun i ↦ e i - (Lstar + L) * dist x (s i)) := by
    refine le_trans ?_ (Finset.le_sup' (fun i ↦ e i - (Lstar + L) * dist x (s i)) hi₀)
    have he₀ : e₁ ≤ e i₀ := (he i₀ hi₀).1
    have hLn : 0 ≤ Lstar + L := by linarith
    have hd₀ : (Lstar + L) * dist x (s i₀) ≤ (Lstar + L) * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i₀) (hs i₀ hi₀)) hLn
    linarith
  linarith

private lemma nonempty_of_hasBoundedBelowDensity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {p : ℝ≥0∞} {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} {P : Measure Ω}
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (hs : HasBoundedBelowDensity s P 𝓧) :
    𝓧.Nonempty := by
  have : IsProbabilityMeasure P := hs.1
  obtain ⟨ω, hω⟩ := (hs.2.2.2.1 0).exists
  exact ⟨s 0 ω, hω⟩

private lemma exists_snowflaked_diam_bound {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (hcomp : IsCompact 𝓧) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ x ∈ 𝓧, ∀ y ∈ 𝓧,
        dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking y) ≤ D := by
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝓧
    have hcomp_s : IsCompact (toSnowflaking '' 𝓧 :
        Set (Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁)) :=
      hcomp.image continuous_toSnowflaking
    obtain ⟨R, hR⟩ := hcomp_s.isBounded.subset_closedBall (toSnowflaking x₀)
    have hR₀ : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR ⟨x₀, hx₀, rfl⟩))
    refine ⟨2 * R, by linarith, fun x hx y hy ↦ ?_⟩
    have hx' : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking x₀) ≤ R :=
      Metric.mem_closedBall.mp (hR ⟨x, hx, rfl⟩)
    have hy' : dist (toSnowflaking y : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking x₀) ≤ R :=
      Metric.mem_closedBall.mp (hR ⟨y, hy, rfl⟩)
    have htri := dist_triangle (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking x₀) (toSnowflaking y)
    rw [dist_comm (toSnowflaking x₀) (toSnowflaking y)] at htri
    linarith
  · exact ⟨0, le_rfl, fun x hx ↦ False.elim (h𝓧 ⟨x, hx⟩)⟩

private lemma tendsto_rpow_mul_rpow_neg_zero {P₁ M : ℝ} (hPM : P₁ < M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ P₁ * (n : ℝ) ^ (-M)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(M - P₁))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hPM)).comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [← Real.rpow_add hn_pos]
  congr 1
  ring

private lemma measureReal_mono_ae_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} (hC : ∀ᵐ ω ∂P, ω ∈ C)
    (hsub : ∀ ω, ω ∈ A → ω ∈ C → ω ∈ B) :
    P.real A ≤ P.real B := by
  have hA : A ⊆ B ∪ Cᶜ := fun ω hωA ↦ by
    by_cases hωC : ω ∈ C
    · exact Or.inl (hsub ω hωA hωC)
    · exact Or.inr hωC
  have hnull : P Cᶜ = 0 := ae_iff.mp hC
  calc
    P.real A ≤ P.real (B ∪ Cᶜ) := measureReal_mono hA (measure_ne_top P _)
    _ ≤ P.real B + P.real Cᶜ := measureReal_union_le B Cᶜ
    _ = P.real B := by simp [Measure.real, hnull]

private lemma continuousOn_of_lipschitzOnWith_snowflaked {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))) :
    ContinuousOn f 𝓧 := by
  have hc : ContinuousOn (f ∘ ofSnowflaking) (toSnowflaking '' 𝓧) := hf.continuousOn
  exact hc.comp continuous_toSnowflaking.continuousOn (Set.mapsTo_image _ _)

private lemma lipschitz_ineq_of_snowflaked {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    {x y : Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁}
    (hx : x ∈ toSnowflaking '' 𝓧) (hy : y ∈ toSnowflaking '' 𝓧) :
    |(f ∘ ofSnowflaking) x - (f ∘ ofSnowflaking) y| ≤ (Lstar : ℝ) * dist x y := by
  simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy

end Helpers

/-! ### Unified Predictor Rate Theorem -/

section UnifiedRate

private lemma uniform_rate_of_predictor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (h𝓧 : HasRegularBallGeom 𝓧)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs : HasBoundedBelowDensity s P 𝓧)
    {e : ℕ → Ω → ℝ} (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    (hindep_e : iIndepFun e P) (hidist_e : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P)
    {e₁ e₂ η : ℝ} (hη : 0 < η) (hae_e : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    {epsbar γ : ℝ} (heps : 0 < epsbar) (hγ : 0 < γ)
    (htail_lo : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e k ω < e₁ + ε})
    (htail_hi : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e₂ - ε < e k ω})
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L)
    (pred : (I : Finset ℕ) → I.Nonempty →
      (ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁) → (ℕ → ℝ) → ℝ →
      Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁ → ℝ)
    (hpred_meas : ∀ (I : Finset ℕ) (hI : I.Nonempty) (y : PiLp p (fun _ : Fin d ↦ ℝ))
      (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ), Measurable f_ext →
      AEMeasurable (fun ω ↦ pred I hI (fun i ↦ toSnowflaking (s i ω))
        (fun i ↦ f_ext (s i ω) + e i ω) L (toSnowflaking y)) P)
    (hpred_cont : ∀ (I : Finset ℕ) (hI : I.Nonempty)
      (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (ω : Ω),
      Continuous (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
        pred I hI (fun i ↦ toSnowflaking (s i ω))
          (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x)))
    (hpred_ext : ∀ (I : Finset ℕ) (hI : I.Nonempty)
      (s₀ : ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁)
      (y₁ y₂ : ℕ → ℝ), (∀ i ∈ I, y₁ i = y₂ i) → ∀ x, pred I hI s₀ y₁ L x = pred I hI s₀ y₂ L x)
    {K_glob : ℝ} (hK_glob : 0 ≤ K_glob)
    (hglob : ∀ (I : Finset ℕ) (hI : I.Nonempty) (s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ))
      (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (e₀ : ℕ → ℝ),
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
      (∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) → (∀ i ∈ I, s₀ i ∈ 𝓧) →
      ∀ x ∈ 𝓧, |pred I hI (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L
        (toSnowflaking x) - f x| ≤ K_glob)
    (hloc : ∀ (I J : Finset ℕ) (hJ : J.Nonempty) (hJI : J ⊆ I)
      (s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)) (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ)
      (e₀ : ℕ → ℝ) (δ r : ℝ),
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
      (∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) → (∀ i ∈ I, s₀ i ∈ 𝓧) →
      (∃ i_lo ∈ J, e₀ i_lo < e₁ + δ) → (∃ i_hi ∈ J, e₂ - δ < e₀ i_hi) →
      ∀ (x b : PiLp p (fun _ : Fin d ↦ ℝ)), x ∈ 𝓧 → b ∈ 𝓧 →
        dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r →
        (∀ i ∈ J, dist (toSnowflaking (s₀ i) : Metric.Snowflaking _ α hα₀ hα₁)
          (toSnowflaking b) < r) →
        |pred I (hJ.mono hJI) (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L
          (toSnowflaking x) - f x| ≤ δ + 2 * ((Lstar : ℝ) + L) * r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
          |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L
            (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C := by
  classical
  have : IsProbabilityMeasure P := hs.1
  have h𝓧_ne : 𝓧.Nonempty := nonempty_of_hasBoundedBelowDensity hs
  have hcomp : IsCompact 𝓧 := h𝓧.1
  obtain ⟨C_cov, hC_cov, hcov⟩ := exists_finset_cover_snowflaking_of_isCompact hα₀ hα₁ hcomp
  obtain ⟨C_hit, hC_hit, r₀, hr₀, hball_ge⟩ := hs.measureReal_ball_ge h𝓧
  set P₁ : ℝ := ((d : ℝ) + α) / ((d : ℝ) + η * α)
  set M : ℝ := P₁ + 1
  have hPM : P₁ < M := by dsimp [M]; linarith
  set C₀ : ℝ := max 1 ((4 * M / (γ * C_hit)) ^ (1 / η) / 2)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₀_ge : (4 * M / (γ * C_hit)) ^ (1 / η) / 2 ≤ C₀ := le_max_right _ _
  have hM_nonneg : 0 ≤ M := by
    dsimp [M, P₁]
    positivity
  have hM_le : M ≤ γ * (2 * C₀) ^ η * C_hit / 4 := by
    have hpow_ge : (4 * M / (γ * C_hit)) ^ (1 / η) ≤ 2 * C₀ := by linarith
    have hpow_η : 4 * M / (γ * C_hit) ≤ (2 * C₀) ^ η := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow_ge hη.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_right hpow_η (mul_pos hγ hC_hit).le
    rw [div_mul_cancel₀ _ (mul_pos hγ hC_hit).ne'] at hmul
    linarith
  have hL_nonneg : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
  set C : ℝ := 2 * C₀ + 2 * ((Lstar : ℝ) + L) + 1
  refine ⟨C, by positivity, ?_⟩
  let badBound : ℕ → ℝ := fun n ↦
    C_cov * ((n : ℝ) ^ P₁ *
        Real.exp (-(C_hit / 8) * (n : ℝ) * (convRateSeq d α η n ^ (1 / α)) ^ d)) +
      2 * C_cov * ((n : ℝ) ^ P₁ * (n : ℝ) ^ (-M))
  have hbad_lim : Tendsto badBound atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_convRateSeq d (P₁ := P₁) hα₀ hη
      (by positivity : 0 < C_hit / 8)).const_mul C_cov
    have h2 := (tendsto_rpow_mul_rpow_neg_zero hPM).const_mul (2 * C_cov)
    simpa [badBound] using h1.add h2
  have ha_lim : Tendsto (convRateSeq d α η) atTop (𝓝 0) :=
    tendsto_convRateSeq_zero d hα₀ hη
  have ha_rpow_lim : Tendsto (fun n ↦ convRateSeq d α η n ^ (1 / α)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / α)) 0 :=
      (Real.continuous_rpow_const (one_div_nonneg.mpr hα₀.le)).continuousAt
    have h1 : Tendsto (fun n ↦ convRateSeq d α η n ^ (1 / α)) atTop (𝓝 ((0 : ℝ) ^ (1 / α))) :=
      hc.tendsto.comp ha_lim
    rwa [Real.zero_rpow (one_div_ne_zero hα₀.ne')] at h1
  have ha_η_lim : Tendsto (fun n ↦ convRateSeq d α η n ^ η) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ η) 0 :=
      (Real.continuous_rpow_const hη.le).continuousAt
    have h1 : Tendsto (fun n ↦ convRateSeq d α η n ^ η) atTop (𝓝 ((0 : ℝ) ^ η)) :=
      hc.tendsto.comp ha_lim
    rwa [Real.zero_rpow hη.ne'] at h1
  have hev_n3 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  have hev_le1 : ∀ᶠ n : ℕ in atTop, convRateSeq d α η n ≤ 1 :=
    (ha_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev_r0 : ∀ᶠ n : ℕ in atTop, convRateSeq d α η n ^ (1 / α) < r₀ :=
    ha_rpow_lim.eventually (gt_mem_nhds hr₀)
  have hev_eps : ∀ᶠ n : ℕ in atTop, 2 * C₀ * convRateSeq d α η n < epsbar := by
    have hmul : Tendsto (fun n ↦ 2 * C₀ * convRateSeq d α η n) atTop (𝓝 (2 * C₀ * 0)) :=
      tendsto_const_nhds.mul ha_lim
    rw [mul_zero] at hmul
    exact hmul.eventually (gt_mem_nhds heps)
  have hev_eta : ∀ᶠ n : ℕ in atTop, convRateSeq d α η n ^ η < C_hit / 4 :=
    ha_η_lim.eventually (gt_mem_nhds (by positivity))
  have hev_bad : ∀ᶠ n : ℕ in atTop, K_glob * badBound n ≤ 1 := by
    have hmul : Tendsto (fun n ↦ K_glob * badBound n) atTop (𝓝 (K_glob * 0)) :=
      tendsto_const_nhds.mul hbad_lim
    rw [mul_zero] at hmul
    exact (hmul.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [hev_n3, hev_le1, hev_r0, hev_eps, hev_eta, hev_bad] with
    n hn3 ha_le1 ha_r0 ha_eps ha_eta hKbad
  set a_n : ℝ := convRateSeq d α η n
  have ha_pos : 0 < a_n := convRateSeq_pos_of_two_le d (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have har_pos : 0 < a_n ^ (1 / α) := Real.rpow_pos_of_pos ha_pos _
  set δ_n : ℝ := 2 * C₀ * a_n
  have hδ_pos : 0 < δ_n := by positivity
  set q_n : ℝ := γ * δ_n ^ η
  have hq_pos : 0 < q_n := by positivity
  have hq_lo : q_n < P.real {ω | e 0 ω < e₁ + δ_n} := htail_lo 0 δ_n ⟨hδ_pos, ha_eps⟩
  have hq_hi : q_n < P.real {ω | e₂ - δ_n < e 0 ω} := htail_hi 0 δ_n ⟨hδ_pos, ha_eps⟩
  have hq_le1 : q_n ≤ 1 := hq_lo.le.trans measureReal_le_one
  set p_hit : ℝ := C_hit * (a_n ^ (1 / α)) ^ d
  have hp_hit_pos : 0 < p_hit := by positivity
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := by
    have he3 : (Real.exp 1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) :=
        Real.log_le_log (Real.exp_pos 1) (he3.le.trans (by exact_mod_cast hn3))
  have hx_ge : 2 ≤ p_hit * (n : ℝ) / 2 := by
    have hprod_eq : (a_n ^ (1 / α)) ^ d * (n : ℝ) = Real.log (n : ℝ) / a_n ^ η := by
      have hid := convRateSeq_rpow_inv_pow_mul_rpow d hα₀ hη (by omega : 2 ≤ n)
      have haη_ne : a_n ^ η ≠ 0 := (Real.rpow_pos_of_pos ha_pos η).ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc
        (a_n ^ (1 / α)) ^ d * (n : ℝ)
            = ((a_n ^ (1 / α)) ^ d * a_n ^ η) * (n : ℝ) / a_n ^ η := by
              field_simp [haη_ne]
        _ = (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) / a_n ^ η := by rw [hid]
        _ = Real.log (n : ℝ) / a_n ^ η := by field_simp [hn_ne]
    have h1 : 4 / C_hit ≤ Real.log (n : ℝ) / a_n ^ η := by
      have haη_pos : 0 < a_n ^ η := Real.rpow_pos_of_pos ha_pos η
      calc
        4 / C_hit ≤ 1 / a_n ^ η := by
          rw [div_le_div_iff₀ hC_hit haη_pos, one_mul]
          linarith
        _ ≤ Real.log (n : ℝ) / a_n ^ η := div_le_div_of_nonneg_right hlog_ge haη_pos.le
    have h2 : 4 ≤ C_hit * ((a_n ^ (1 / α)) ^ d * (n : ℝ)) := by
      rw [hprod_eq]
      have hmul := mul_le_mul_of_nonneg_left h1 hC_hit.le
      rwa [mul_div_cancel₀ _ hC_hit.ne'] at hmul
    have h3 : p_hit * (n : ℝ) = C_hit * ((a_n ^ (1 / α)) ^ d * (n : ℝ)) := by
      dsimp [p_hit]; ring
    linarith
  set K_n : ℕ := Nat.floor (p_hit * (n : ℝ) / 2)
  have hK_le : (K_n : ℝ) ≤ p_hit * (n : ℝ) / 2 := Nat.floor_le (by positivity)
  have hK_ge : p_hit * (n : ℝ) / 4 ≤ (K_n : ℝ) := by
    have hlt : p_hit * (n : ℝ) / 2 < (K_n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hK_pos : 1 ≤ K_n := by
    have h1 : (1 : ℝ) ≤ p_hit * (n : ℝ) / 2 - 1 := by linarith
    exact Nat.le_floor (by linarith)
  have hqK_ge : M * Real.log (n : ℝ) ≤ q_n * (K_n : ℝ) := by
    have hq_split : q_n = γ * (2 * C₀) ^ η * a_n ^ η := by
      dsimp [q_n, δ_n]
      rw [Real.mul_rpow (by positivity) ha_pos.le]
      ring
    have hprod_eq : (n : ℝ) * (a_n ^ (1 / α)) ^ d * a_n ^ η = Real.log (n : ℝ) := by
      have hid := convRateSeq_rpow_inv_pow_mul_rpow d hα₀ hη (by omega : 2 ≤ n)
      calc
        (n : ℝ) * (a_n ^ (1 / α)) ^ d * a_n ^ η
            = (n : ℝ) * ((a_n ^ (1 / α)) ^ d * a_n ^ η) := by ring
        _ = (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by rw [hid]
        _ = Real.log (n : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    calc
      M * Real.log (n : ℝ)
          ≤ (γ * (2 * C₀) ^ η * C_hit / 4) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hM_le (le_trans zero_le_one hlog_ge)
      _ = (γ * (2 * C₀) ^ η * a_n ^ η) * (p_hit * (n : ℝ) / 4) := by
            dsimp [p_hit]
            rw [← hprod_eq]
            ring
      _ ≤ q_n * (K_n : ℝ) := by
            rw [← hq_split]
            exact mul_le_mul_of_nonneg_left hK_ge hq_pos.le
  have h1subq_le : (1 - q_n) ^ K_n ≤ (n : ℝ) ^ (-M) := by
    have h1 : 1 - q_n ≤ Real.exp (-q_n) := by
      have h := Real.add_one_le_exp (-q_n)
      linarith
    have h2 : (1 - q_n) ^ K_n ≤ Real.exp (-q_n) ^ K_n :=
      pow_le_pow_left₀ (sub_nonneg.mpr hq_le1) h1 K_n
    rw [← Real.exp_nat_mul] at h2
    have h3 : (K_n : ℝ) * (-q_n) ≤ -(M * Real.log (n : ℝ)) := by linarith
    have h4 : Real.exp (-(M * Real.log (n : ℝ))) = (n : ℝ) ^ (-M) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-M)]
      ring_nf
    exact h2.trans ((Real.exp_le_exp.mpr h3).trans_eq h4)
  obtain ⟨C_fin, hC_sub, hC_ball, hC_card⟩ := hcov a_n ⟨ha_pos, ha_le1⟩
  have hcard_inv : (C_fin.card : ℝ) * a_n⁻¹ ≤ C_cov * (n : ℝ) ^ P₁ := by
    have hpow_eq : (a_n ^ (1 / α)) ^ (-((d : ℝ))) = a_n ^ (-((d : ℝ) / α)) := by
      rw [← Real.rpow_mul ha_pos.le]
      congr 1
      ring
    have hinv_le := convRateSeq_inv_mul_rpow_inv_neg_le d hα₀ hη hn3
    change a_n⁻¹ * (a_n ^ (1 / α)) ^ (-((d : ℝ))) ≤ (n : ℝ) ^ P₁ at hinv_le
    rw [hpow_eq] at hinv_le
    calc
      (C_fin.card : ℝ) * a_n⁻¹
          ≤ (C_cov * a_n ^ (-((d : ℝ) / α))) * a_n⁻¹ :=
            mul_le_mul_of_nonneg_right hC_card (inv_nonneg.mpr ha_pos.le)
      _ = C_cov * (a_n⁻¹ * a_n ^ (-((d : ℝ) / α))) := by ring
      _ ≤ C_cov * (n : ℝ) ^ P₁ := mul_le_mul_of_nonneg_left hinv_le hC_cov.le
  let U : PiLp p (fun _ : Fin d ↦ ℝ) → Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
    fun b ↦ Metric.ball b (a_n ^ (1 / α))
  let hit : PiLp p (fun _ : Fin d ↦ ℝ) → Ω → Finset ℕ :=
    fun b ω ↦ (Finset.range n).filter fun i ↦ s i ω ∈ U b
  let T_lo : Set ℝ := {y | y < e₁ + δ_n}
  let T_hi : Set ℝ := {y | e₂ - δ_n < y}
  let BadHit : PiLp p (fun _ : Fin d ↦ ℝ) → Set Ω := fun b ↦ {ω | (hit b ω).card < K_n}
  let BadLo : PiLp p (fun _ : Fin d ↦ ℝ) → Set Ω :=
    fun b ↦ {ω | K_n ≤ (hit b ω).card ∧ ∀ i ∈ hit b ω, e i ω ∉ T_lo}
  let BadHi : PiLp p (fun _ : Fin d ↦ ℝ) → Set Ω :=
    fun b ↦ {ω | K_n ≤ (hit b ω).card ∧ ∀ i ∈ hit b ω, e i ω ∉ T_hi}
  let Bad_all : Set Ω :=
    (⋃ b ∈ C_fin, BadHit b) ∪ (⋃ b ∈ C_fin, BadLo b) ∪ (⋃ b ∈ C_fin, BadHi b)
  have hBadHit_b : ∀ b ∈ C_fin,
      P.real (BadHit b) ≤ Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) := by
    intro b hb
    have hbp : p_hit ≤ P.real {ω | s 0 ω ∈ U b} :=
      hball_ge 0 b (hC_sub hb) (a_n ^ (1 / α)) ⟨har_pos, ha_r0⟩
    have hpr := prob_badHit_le hs.2.1 hs.2.2.1 (Metric.isOpen_ball.measurableSet) hbp n K_n hK_le
    refine hpr.trans_eq ?_
    dsimp [p_hit]
    ring_nf
  have hBadLo_b : ∀ b ∈ C_fin, P.real (BadLo b) ≤ (n : ℝ) ^ (-M) := by
    intro b _
    have hpr := prob_goodHit_badNoise_le hindep_se hindep_e hidist_e
      (fun k ↦ (hs.2.2.1 k k).aemeasurable_fst) (U := U b) (Metric.isOpen_ball.measurableSet)
      measurableSet_Iio hq_lo.le n K_n
    exact hpr.trans h1subq_le
  have hBadHi_b : ∀ b ∈ C_fin, P.real (BadHi b) ≤ (n : ℝ) ^ (-M) := by
    intro b _
    have hpr := prob_goodHit_badNoise_le hindep_se hindep_e hidist_e
      (fun k ↦ (hs.2.2.1 k k).aemeasurable_fst) (U := U b) (Metric.isOpen_ball.measurableSet)
      measurableSet_Ioi hq_hi.le n K_n
    exact hpr.trans h1subq_le
  have hBad_prob : a_n⁻¹ * P.real Bad_all ≤ badBound n := by
    have h1 : P.real (⋃ b ∈ C_fin, BadHit b) ≤
        (C_fin.card : ℝ) * Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) := by
      refine (measureReal_biUnion_finset_le C_fin BadHit).trans ?_
      calc
        ∑ b ∈ C_fin, P.real (BadHit b)
            ≤ ∑ _b ∈ C_fin, Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) :=
              Finset.sum_le_sum fun b hb ↦ hBadHit_b b hb
        _ = (C_fin.card : ℝ) * Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : P.real (⋃ b ∈ C_fin, BadLo b) ≤ (C_fin.card : ℝ) * (n : ℝ) ^ (-M) := by
      refine (measureReal_biUnion_finset_le C_fin BadLo).trans ?_
      calc
        ∑ b ∈ C_fin, P.real (BadLo b)
            ≤ ∑ _b ∈ C_fin, (n : ℝ) ^ (-M) := Finset.sum_le_sum fun b hb ↦ hBadLo_b b hb
        _ = (C_fin.card : ℝ) * (n : ℝ) ^ (-M) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : P.real (⋃ b ∈ C_fin, BadHi b) ≤ (C_fin.card : ℝ) * (n : ℝ) ^ (-M) := by
      refine (measureReal_biUnion_finset_le C_fin BadHi).trans ?_
      calc
        ∑ b ∈ C_fin, P.real (BadHi b)
            ≤ ∑ _b ∈ C_fin, (n : ℝ) ^ (-M) := Finset.sum_le_sum fun b hb ↦ hBadHi_b b hb
        _ = (C_fin.card : ℝ) * (n : ℝ) ^ (-M) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hunion : P.real Bad_all ≤
        P.real (⋃ b ∈ C_fin, BadHit b) + P.real (⋃ b ∈ C_fin, BadLo b) +
          P.real (⋃ b ∈ C_fin, BadHi b) := by
      refine (measureReal_union_le _ _).trans ?_
      exact add_le_add (measureReal_union_le _ _) le_rfl
    have hsum_le : P.real Bad_all ≤
        (C_fin.card : ℝ) * Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
          2 * ((C_fin.card : ℝ) * (n : ℝ) ^ (-M)) := by
      linarith
    calc
      a_n⁻¹ * P.real Bad_all
          ≤ a_n⁻¹ * ((C_fin.card : ℝ) * Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
              2 * ((C_fin.card : ℝ) * (n : ℝ) ^ (-M))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr ha_pos.le)
      _ = ((C_fin.card : ℝ) * a_n⁻¹) * Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
            2 * (((C_fin.card : ℝ) * a_n⁻¹) * (n : ℝ) ^ (-M)) := by ring
      _ ≤ (C_cov * (n : ℝ) ^ P₁) * Real.exp (-(C_hit / 8) * (n : ℝ) * (a_n ^ (1 / α)) ^ d) +
            2 * ((C_cov * (n : ℝ) ^ P₁) * (n : ℝ) ^ (-M)) := by
            gcongr
      _ = badBound n := by dsimp [badBound]; ring
  intro f hf_lip
  have hf_cont : ContinuousOn f 𝓧 := continuousOn_of_lipschitzOnWith_snowflaked hα₀ hα₁ hf_lip
  let E : Ω → ℝ := fun ω ↦ sSup ((fun x ↦
    |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L
      (toSnowflaking x) - f x|) '' 𝓧)
  have hs_ae_I : ∀ i ∈ Finset.range (n + 1), ∀ᵐ ω ∂P, s i ω ∈ 𝓧 := fun i _ ↦ hs.2.2.2.1 i
  have hE_aem : AEMeasurable E P :=
    aemeasurable_sSup_abs_sub_on hα₀ hα₁ hcomp h𝓧_ne (rangeSucc_nonempty n) hs_ae_I hf_cont L
      pred (fun y f_ext hf_ext ↦
        hpred_meas (Finset.range (n + 1)) (rangeSucc_nonempty n) y f_ext hf_ext)
      (hpred_cont (Finset.range (n + 1)) (rangeSucc_nonempty n) f)
      (hpred_ext (Finset.range (n + 1)) (rangeSucc_nonempty n))
  let goodAE : Set Ω :=
    {ω | (∀ i ∈ Finset.range (n + 1), s i ω ∈ 𝓧) ∧
      (∀ i ∈ Finset.range (n + 1), e i ω ∈ Set.Icc e₁ e₂)}
  have hgoodAE : ∀ᵐ ω ∂P, ω ∈ goodAE :=
    ((Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hs.2.2.2.1 i).and
      ((Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hae_e i)
  have hE_nonneg : ∀ ω, 0 ≤ E ω := fun ω ↦ by
    obtain ⟨x₀, hx₀⟩ := h𝓧_ne
    have hcg : ContinuousOn (fun x ↦
        |pred (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (s i ω))
          (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x) - f x|) 𝓧 :=
      ((hpred_cont (Finset.range (n + 1)) (rangeSucc_nonempty n) f ω).continuousOn.sub
        hf_cont).abs
    have hbdd : BddAbove ((fun x ↦
        |pred (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (s i ω))
          (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x) - f x|) '' 𝓧) :=
      (hcomp.image_of_continuousOn hcg).bddAbove
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  have hE_le_K : ∀ᵐ ω ∂P, E ω ≤ K_glob := by
    filter_upwards [hgoodAE] with ω ⟨hsω, heω⟩
    refine csSup_le (h𝓧_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hglob (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ s i ω) f
      (fun i ↦ e i ω) hf_lip heω hsω x hx
  have hE_int : Integrable E P := by
    refine Integrable.mono' (integrable_const K_glob) hE_aem.aestronglyMeasurable ?_
    filter_upwards [hE_le_K] with ω hω
    rw [Real.norm_of_nonneg (hE_nonneg ω)]
    exact hω
  let locBound : ℝ := (2 * C₀ + 2 * ((Lstar : ℝ) + L)) * a_n
  have hlocBound_nn : 0 ≤ locBound := by positivity
  obtain ⟨E', hE'_meas, hEE'⟩ := hE_aem
  let S_bad : Set Ω := {ω | locBound < E' ω}
  have hS_bad_meas : MeasurableSet S_bad := measurableSet_lt measurable_const hE'_meas
  have hS_bad_sub : ∀ ω, ω ∈ S_bad → ω ∈ goodAE ∩ {ω | E ω = E' ω} → ω ∈ Bad_all := by
    intro ω hωS ⟨⟨hsω, heω⟩, hEeq⟩
    by_contra hnbad
    simp only [Bad_all, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnbad
    have hnbad' : (∀ b ∈ C_fin, ω ∉ BadHit b) ∧ (∀ b ∈ C_fin, ω ∉ BadLo b) ∧
        (∀ b ∈ C_fin, ω ∉ BadHi b) := ⟨hnbad.1.1, hnbad.1.2, hnbad.2⟩
    have hE_le_loc : E ω ≤ locBound := by
      refine csSup_le (h𝓧_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨b, hbC, hxb⟩ := hC_ball x hx
      have hhit_ge : K_n ≤ (hit b ω).card := by
        have hnb := hnbad'.1 b hbC
        simpa [BadHit] using hnb
      have hhit_ne : (hit b ω).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hK_pos hhit_ge)
      have hhit_sub : hit b ω ⊆ Finset.range (n + 1) :=
        (Finset.filter_subset _ _).trans (Finset.range_mono (Nat.le_succ n))
      have hlo_ex : ∃ i_lo ∈ hit b ω, e i_lo ω < e₁ + δ_n := by
        have hnb := hnbad'.2.1 b hbC
        simpa [BadLo, hhit_ge, T_lo] using hnb
      have hhi_ex : ∃ i_hi ∈ hit b ω, e₂ - δ_n < e i_hi ω := by
        have hnb := hnbad'.2.2 b hbC
        simpa [BadHi, hhit_ge, T_hi] using hnb
      have hball_snow : ∀ i ∈ hit b ω,
          dist (toSnowflaking (s i ω) : Metric.Snowflaking _ α hα₀ hα₁)
            (toSnowflaking b) < a_n := by
        intro i hi
        have hmem : s i ω ∈ Metric.ball b (a_n ^ (1 / α)) := (Finset.mem_filter.mp hi).2
        rw [dist_toSnowflaking_toSnowflaking]
        calc
          dist (s i ω) b ^ α < (a_n ^ (1 / α)) ^ α := Real.rpow_lt_rpow dist_nonneg hmem hα₀
          _ = a_n := by rw [← Real.rpow_mul ha_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
      have hpt := hloc (Finset.range (n + 1)) (hit b ω) hhit_ne hhit_sub
        (fun i ↦ s i ω) f (fun i ↦ e i ω) δ_n a_n hf_lip heω hsω hlo_ex hhi_ex
        x b hx (hC_sub hbC) hxb hball_snow
      have hsub_eq : (Finset.range (n + 1)).Nonempty := rangeSucc_nonempty n
      change |pred (Finset.range (n + 1)) hsub_eq (fun i ↦ toSnowflaking (s i ω))
          (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x) - f x| ≤ locBound
      exact hpt.trans_eq (by dsimp [locBound, δ_n]; ring)
    have hlt : locBound < E ω := by
      change locBound < E' ω at hωS
      rwa [← hEeq] at hωS
    exact absurd hE_le_loc (not_le.mpr hlt)
  have hP_Sbad : P.real S_bad ≤ P.real Bad_all :=
    measureReal_mono_ae_subset (hgoodAE.and hEE') hS_bad_sub
  have hE_bound_ae : ∀ᵐ ω ∂P, E ω ≤ locBound + K_glob * S_bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hE_le_K, hEE'] with ω hωK hωeq
    by_cases hmem : ω ∈ S_bad
    · rw [Set.indicator_of_mem hmem, mul_one]
      linarith
    · rw [Set.indicator_of_notMem hmem, mul_zero, add_zero]
      change ¬ locBound < E' ω at hmem
      linarith
  have hrhs_int : Integrable (fun ω ↦ locBound + K_glob * S_bad.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const locBound).add (((integrable_const (1 : ℝ)).indicator hS_bad_meas).const_mul _)
  have hint_le : ∫ ω, E ω ∂P ≤ locBound + K_glob * P.real Bad_all := by
    calc
      ∫ ω, E ω ∂P
          ≤ ∫ ω, (locBound + K_glob * S_bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
            integral_mono_ae hE_int hrhs_int hE_bound_ae
      _ = (∫ _, locBound ∂P) + K_glob * ∫ ω, S_bad.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [integral_add (integrable_const _)
              (((integrable_const (1 : ℝ)).indicator hS_bad_meas).const_mul _)]
            congr 1
            exact integral_const_mul K_glob _
      _ = locBound + K_glob * P.real S_bad := by
            rw [integral_const, probReal_univ, one_smul, integral_indicator hS_bad_meas,
              setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ locBound + K_glob * P.real Bad_all := by gcongr
  calc
    a_n⁻¹ * ∫ ω, E ω ∂P ≤ a_n⁻¹ * (locBound + K_glob * P.real Bad_all) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ha_pos.le)
    _ = (2 * C₀ + 2 * ((Lstar : ℝ) + L)) + K_glob * (a_n⁻¹ * P.real Bad_all) := by
          dsimp [locBound]
          field_simp [ha_pos.ne']
    _ ≤ (2 * C₀ + 2 * ((Lstar : ℝ) + L)) + K_glob * badBound n := by gcongr
    _ ≤ C := by dsimp [C]; linarith

end UnifiedRate

/-! ### Main Rate Theorems (Theorem 3.5, Corollary 3.6) -/

section RateTheorems

private lemma limsup_iSup_of_eventually_uniform_rate {d : ℕ} {α η C : ℝ} {Lstar : ℝ≥0}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {hα₀ : 0 < α} {hα₁ : α ≤ 1}
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {eval : ℕ → (PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) → ℝ}
    (heval_nn : ∀ n f, 0 ≤ eval n f)
    (heval_ev : ∀ᶠ n in atTop, ∀ f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ,
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
      (convRateSeq d α η n)⁻¹ * eval n f ≤ C) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ ⨆ f : {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
            LipschitzOnWith Lstar (f ∘ ofSnowflaking)
              (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
            (convRateSeq d α η n)⁻¹ * eval n f.1) ∧
      Filter.limsup (fun n ↦ ⨆ f : {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
          LipschitzOnWith Lstar (f ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
          (convRateSeq d α η n)⁻¹ * eval n f.1) atTop ≤ C := by
  let _ : Nonempty {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))} :=
    ⟨⟨fun _ ↦ 0, fun _ _ _ _ ↦ by simp⟩⟩
  have hev_sup : ∀ᶠ n in atTop,
      ⨆ f : {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
          LipschitzOnWith Lstar (f ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
          (convRateSeq d α η n)⁻¹ * eval n f.1 ≤ C :=
    heval_ev.mono fun n hn ↦ ciSup_le fun f ↦ hn f.1 f.2
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ ⨆ f : {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
      LipschitzOnWith Lstar (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
      (convRateSeq d α η n)⁻¹ * eval n f.1) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    refine heval_ev.mono fun n hn ↦ ?_
    have hbdd : BddAbove (range fun f : {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))} ↦
        (convRateSeq d α η n)⁻¹ * eval n f.1) :=
      ⟨C, by rintro _ ⟨f, rfl⟩; exact hn f.1 f.2⟩
    exact le_ciSup_of_le hbdd ⟨fun _ ↦ 0, fun _ _ _ _ ↦ by simp⟩
      (mul_nonneg (inv_nonneg.mpr (convRateSeq_nonneg d α η n)) (heval_nn n _))
  exact ⟨⟨C, hev_sup⟩, Filter.limsup_le_of_le hcobdd hev_sup⟩

private lemma snowflaked_inf'_ball_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {J : Finset ℕ} (hJ : J.Nonempty)
    {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)} {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e_lo δ r : ℝ}
    {i_lo : ℕ} (hi_lo : i_lo ∈ J) (hei_lo : e₀ i_lo < e_lo + δ)
    {x b : PiLp p (fun _ : Fin d ↦ ℝ)}
    (hxb : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r)
    (hs_b : dist (toSnowflaking (s₀ i_lo) : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking b) < r)
    (hLn : 0 ≤ (Lstar : ℝ) + L) :
    J.inf' hJ (fun i ↦ e₀ i + ((Lstar : ℝ) + L) *
      dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))) ≤
      e_lo + δ + ((Lstar : ℝ) + L) * (2 * r) := by
  have htri := dist_triangle (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
    (toSnowflaking b) (toSnowflaking (s₀ i_lo))
  rw [dist_comm (toSnowflaking b)] at htri
  have hd_lo : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking (s₀ i_lo)) < 2 * r := by linarith
  refine (Finset.inf'_le (fun i ↦ e₀ i + ((Lstar : ℝ) + L) *
    dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i)))
    hi_lo).trans ?_
  have hm := mul_le_mul_of_nonneg_left hd_lo.le hLn
  linarith

private lemma snowflaked_le_sup'_ball {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {J : Finset ℕ} (hJ : J.Nonempty)
    {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)} {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e_hi δ r : ℝ}
    {i_hi : ℕ} (hi_hi : i_hi ∈ J) (hei_hi : e_hi - δ < e₀ i_hi)
    {x b : PiLp p (fun _ : Fin d ↦ ℝ)}
    (hxb : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r)
    (hs_b : dist (toSnowflaking (s₀ i_hi) : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking b) < r)
    (hLn : 0 ≤ (Lstar : ℝ) + L) :
    e_hi - δ - ((Lstar : ℝ) + L) * (2 * r) ≤
      J.sup' hJ (fun i ↦ e₀ i - ((Lstar : ℝ) + L) *
        dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))) := by
  have htri := dist_triangle (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
    (toSnowflaking b) (toSnowflaking (s₀ i_hi))
  rw [dist_comm (toSnowflaking b)] at htri
  have hd_hi : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking (s₀ i_hi)) < 2 * r := by linarith
  refine le_trans ?_ (Finset.le_sup' (fun i ↦ e₀ i - ((Lstar : ℝ) + L) *
    dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))) hi_hi)
  have hm := mul_le_mul_of_nonneg_left hd_hi.le hLn
  linarith

private lemma snowflaked_abs_lipschitzInterp_sub_le_const {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {D : ℝ} (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧,
      dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking y) ≤ D)
    {I : Finset ℕ} (hI : I.Nonempty) {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L ebar : ℝ}
    (hf_lip : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) (he₀ : ∀ i ∈ I, |e₀ i| ≤ ebar) (hs₀ : ∀ i ∈ I, s₀ i ∈ 𝓧)
    {x : PiLp p (fun _ : Fin d ↦ ℝ)} (hx : x ∈ 𝓧) :
    |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
      (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L (toSnowflaking x) - f x| ≤
      ebar + ((Lstar : ℝ) + L) / 2 * D := by
  simpa only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
    abs_lipschitzInterp_sub_le_const (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
      (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧)
      (fun _ hu _ hv ↦ lipschitz_ineq_of_snowflaked hα₀ hα₁ hf_lip hu hv)
      Lstar.coe_nonneg hL he₀ (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩)
      (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact hD u hu v hv) ⟨x, hx, rfl⟩

private lemma snowflaked_abs_asymLipschitzCeiling_sub_le_const {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {D : ℝ} (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧,
      dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking y) ≤ D)
    {I : Finset ℕ} (hI : I.Nonempty) {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e₁ e₂ : ℝ}
    (hf_lip : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) (he₀ : ∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) (hs₀ : ∀ i ∈ I, s₀ i ∈ 𝓧)
    {x : PiLp p (fun _ : Fin d ↦ ℝ)} (hx : x ∈ 𝓧) :
    |asymLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
      (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L e₁
      (toSnowflaking x) - f x| ≤ (e₂ - e₁) + ((Lstar : ℝ) + L) * D := by
  simpa only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
    abs_asymLipschitzCeiling_sub_le_const (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
      (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧)
      (fun _ hu _ hv ↦ lipschitz_ineq_of_snowflaked hα₀ hα₁ hf_lip hu hv)
      Lstar.coe_nonneg hL he₀ (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩)
      (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact hD u hu v hv) ⟨x, hx, rfl⟩

private lemma snowflaked_abs_asymLipschitzFloor_sub_le_const {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {D : ℝ} (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧,
      dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking y) ≤ D)
    {I : Finset ℕ} (hI : I.Nonempty) {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e₁ e₂ : ℝ}
    (hf_lip : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) (he₀ : ∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) (hs₀ : ∀ i ∈ I, s₀ i ∈ 𝓧)
    {x : PiLp p (fun _ : Fin d ↦ ℝ)} (hx : x ∈ 𝓧) :
    |asymLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
      (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L e₂
      (toSnowflaking x) - f x| ≤ (e₂ - e₁) + ((Lstar : ℝ) + L) * D := by
  simpa only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
    abs_asymLipschitzFloor_sub_le_const (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
      (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧)
      (fun _ hu _ hv ↦ lipschitz_ineq_of_snowflaked hα₀ hα₁ hf_lip hu hv)
      Lstar.coe_nonneg hL he₀ (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩)
      (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact hD u hu v hv) ⟨x, hx, rfl⟩

private lemma snowflaked_abs_lipschitzInterp_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {I J : Finset ℕ} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)} {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ}
    {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L ebar : ℝ}
    (hf_lip : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) (he₀ : ∀ i ∈ I, e₀ i ∈ Set.Icc (-ebar) ebar)
    (hs₀ : ∀ i ∈ I, s₀ i ∈ 𝓧) {i_lo i_hi : ℕ} (hi_lo : i_lo ∈ J) (hi_hi : i_hi ∈ J)
    {δ r : ℝ} (hei_lo : e₀ i_lo < -ebar + δ) (hei_hi : ebar - δ < e₀ i_hi)
    {x b : PiLp p (fun _ : Fin d ↦ ℝ)} (hx : x ∈ 𝓧)
    (hxb : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r)
    (hs_b : ∀ i ∈ J, dist (toSnowflaking (s₀ i) : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking b) < r) :
    |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁) I (hJ.mono hJI)
      (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L (toSnowflaking x) - f x| ≤
      δ + 2 * ((Lstar : ℝ) + L) * r := by
  have hbase := abs_lipschitzInterp_sub_le (X := Metric.Snowflaking _ α hα₀ hα₁) hJ hJI
    (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧)
    (fun _ hu _ hv ↦ lipschitz_ineq_of_snowflaked hα₀ hα₁ hf_lip hu hv) hL
    (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩) ⟨x, hx, rfl⟩
  simp only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] at hbase
  have hI := hJ.mono hJI
  have hI_sup : I.sup' hI e₀ ≤ ebar := Finset.sup'_le hI e₀ fun i hi ↦ (he₀ i hi).2
  have hI_inf : -ebar ≤ I.inf' hI e₀ := Finset.le_inf' hI e₀ fun i hi ↦ (he₀ i hi).1
  have hLn : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
  have hJ_inf := snowflaked_inf'_ball_le hα₀ hα₁ hJ hi_lo hei_lo hxb (hs_b i_lo hi_lo) hLn
  have hJ_sup := snowflaked_le_sup'_ball hα₀ hα₁ hJ hi_hi hei_hi hxb (hs_b i_hi hi_hi) hLn
  have hmax : max (I.sup' hI e₀ + J.inf' hJ (fun i ↦ e₀ i + ((Lstar : ℝ) + L) *
        dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))))
      (-(I.inf' hI e₀) - J.sup' hJ (fun i ↦ e₀ i - ((Lstar : ℝ) + L) *
        dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i)))) ≤
      δ + 2 * ((Lstar : ℝ) + L) * r := max_le (by linarith) (by linarith)
  have hδ_pos : 0 < δ := by linarith [(he₀ i_lo (hJI hi_lo)).1]
  have hr_pos : 0 < r := dist_nonneg.trans_lt hxb
  have hpos : 0 ≤ δ + 2 * ((Lstar : ℝ) + L) * r := by positivity
  exact hbase.trans (by linarith)

private lemma snowflaked_abs_asymLipschitzCeiling_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {I J : Finset ℕ} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)} {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ}
    {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e₁ e₂ : ℝ}
    (hf_lip : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) (he₀ : ∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂)
    (hs₀ : ∀ i ∈ I, s₀ i ∈ 𝓧) {i_lo : ℕ} (hi_lo : i_lo ∈ J)
    {δ r : ℝ} (hei_lo : e₀ i_lo < e₁ + δ) {x b : PiLp p (fun _ : Fin d ↦ ℝ)} (hx : x ∈ 𝓧)
    (hxb : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r)
    (hs_b : ∀ i ∈ J, dist (toSnowflaking (s₀ i) : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking b) < r) :
    |asymLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁) I (hJ.mono hJI)
      (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L e₁ (toSnowflaking x) - f x| ≤
      δ + 2 * ((Lstar : ℝ) + L) * r := by
  have hbase := abs_asymLipschitzCeiling_sub_le (X := Metric.Snowflaking _ α hα₀ hα₁) hJ hJI
    (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧)
    (fun _ hu _ hv ↦ lipschitz_ineq_of_snowflaked hα₀ hα₁ hf_lip hu hv) hL he₀
    (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩) ⟨x, hx, rfl⟩
  simp only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] at hbase
  have hLn : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
  have hJ_inf := snowflaked_inf'_ball_le hα₀ hα₁ hJ hi_lo hei_lo hxb (hs_b i_lo hi_lo) hLn
  linarith

private lemma snowflaked_abs_asymLipschitzFloor_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {I J : Finset ℕ} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s₀ : ℕ → PiLp p (fun _ : Fin d ↦ ℝ)} {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ}
    {e₀ : ℕ → ℝ} {Lstar : ℝ≥0} {L e₁ e₂ : ℝ}
    (hf_lip : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) (he₀ : ∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂)
    (hs₀ : ∀ i ∈ I, s₀ i ∈ 𝓧) {i_hi : ℕ} (hi_hi : i_hi ∈ J)
    {δ r : ℝ} (hei_hi : e₂ - δ < e₀ i_hi) {x b : PiLp p (fun _ : Fin d ↦ ℝ)} (hx : x ∈ 𝓧)
    (hxb : dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r)
    (hs_b : ∀ i ∈ J, dist (toSnowflaking (s₀ i) : Metric.Snowflaking _ α hα₀ hα₁)
      (toSnowflaking b) < r) :
    |asymLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁) I (hJ.mono hJI)
      (fun i ↦ toSnowflaking (s₀ i)) (fun i ↦ f (s₀ i) + e₀ i) L e₂ (toSnowflaking x) - f x| ≤
      δ + 2 * ((Lstar : ℝ) + L) * r := by
  have hbase := abs_asymLipschitzFloor_sub_le (X := Metric.Snowflaking _ α hα₀ hα₁) hJ hJI
    (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧)
    (fun _ hu _ hv ↦ lipschitz_ineq_of_snowflaked hα₀ hα₁ hf_lip hu hv) hL he₀
    (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩) ⟨x, hx, rfl⟩
  simp only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] at hbase
  have hLn : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
  have hJ_sup := snowflaked_le_sup'_ball hα₀ hα₁ hJ hi_hi hei_hi hxb (hs_b i_hi hi_hi) hLn
  linarith

/-- Uniform convergence rate for standard Lipschitz interpolation: for `𝓧 ⊂ PiLp p (Fin d → ℝ)`
satisfying `HasRegularBallGeom`, i.i.d. bounded-below-density sampling `s`, independent
boundary-tail noise `e` satisfying `IsBoundaryNoise e P ebar η`, and snowflaked metric exponent
`α ∈ (0, 1]`, the uniform $L^\infty$ expected error of `lipschitzInterp` with hyperparameter
`L ≥ Lstar` decays uniformly at rate `convRateSeq d α η n`. -/
theorem lipschitzInterp_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (h𝓧 : HasRegularBallGeom 𝓧)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs : HasBoundedBelowDensity s P 𝓧)
    {e : ℕ → Ω → ℝ} (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
          |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L
            (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C := by
  have hL0 : 0 ≤ L := Lstar.coe_nonneg.trans hL
  obtain ⟨⟨hebar, hindep_e, hidist_e, hae_e, -, -, -⟩, hη, epsbar, heps, γ, hγ, htail⟩ := hnoise
  obtain ⟨D, hD_nn, hD⟩ := exists_snowflaked_diam_bound hα₀ hα₁ h𝓧.1
  set K_glob : ℝ := ebar + ((Lstar : ℝ) + L) / 2 * D
  have hK_glob : 0 ≤ K_glob :=
    add_nonneg hebar.le (mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn)
  refine uniform_rate_of_predictor hα₀ hα₁ h𝓧 hs hindep_se hindep_e hidist_e hη hae_e heps hγ
    (fun k ε hε ↦ (htail k ε hε).2) (fun k ε hε ↦ (htail k ε hε).1) hL
    (lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁))
    (fun I hI y f_ext hf_ext ↦ by
      have hm1 := aemeasurable_lipschitzCeiling_snowflaked hα₀ hα₁ hI
        (fun i _ ↦ (hs.2.2.1 i i).aemeasurable_fst)
        (fun i _ ↦ (hidist_e i i).aemeasurable_fst) f_ext hf_ext L y
      have hm2 := aemeasurable_lipschitzFloor_snowflaked hα₀ hα₁ hI
        (fun i _ ↦ (hs.2.2.1 i i).aemeasurable_fst)
        (fun i _ ↦ (hidist_e i i).aemeasurable_fst) f_ext hf_ext L y
      exact ((hm1.add hm2).div_const 2).congr (ae_of_all _ fun ω ↦ by
        simp only [lipschitzInterp_def, Pi.add_apply]))
    (fun I hI f ω ↦ (lipschitzInterp_lipschitzWith
      (X := Metric.Snowflaking _ α hα₀ hα₁) I hI _ _ hL0).continuous.comp
      continuous_toSnowflaking)
    (fun I hI s₀ y₁ y₂ hy x ↦ by
      rw [lipschitzInterp_def, lipschitzInterp_def, lipschitzCeiling_def, lipschitzCeiling_def,
        lipschitzFloor_def, lipschitzFloor_def]
      congr 2
      · exact Finset.inf'_congr hI rfl fun i hi ↦ by rw [hy i hi]
      · exact Finset.sup'_congr hI rfl fun i hi ↦ by rw [hy i hi])
    hK_glob
    (fun I hI s₀ f e₀ hf_lip he₀ hs₀ x hx ↦
      snowflaked_abs_lipschitzInterp_sub_le_const hα₀ hα₁ hD hI hf_lip hL
        (fun i hi ↦ abs_le.mpr (he₀ i hi)) hs₀ hx)
    (fun I J hJ hJI s₀ f e₀ δ r hf_lip he₀ hs₀ ⟨i_lo, hi_lo, hei_lo⟩ ⟨i_hi, hi_hi, hei_hi⟩
        x b hx _ hxb hs_b ↦
      snowflaked_abs_lipschitzInterp_sub_le hα₀ hα₁ hJ hJI hf_lip hL he₀ hs₀ hi_lo hi_hi
        hei_lo hei_hi hx hxb hs_b)

/-- `Filter.limsup`-of-`iSup` form of `lipschitzInterp_convergence_rate` over all
`Lstar`-Lipschitz functions in the snowflaked metric on `𝓧`. -/
theorem limsup_iSup_lipschitzInterp_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (h𝓧 : HasRegularBallGeom 𝓧)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs : HasBoundedBelowDensity s P 𝓧)
    {e : ℕ → Ω → ℝ} (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun n ↦ ⨆ f : {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
              LipschitzOnWith Lstar (f ∘ ofSnowflaking)
                (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
              (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
                |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
                  (Finset.range (n + 1)) (rangeSucc_nonempty n)
                  (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f.1 (s i ω) + e i ω) L
                  (toSnowflaking x) - f.1 x|) '' 𝓧) ∂P) ∧
        Filter.limsup (fun n ↦ ⨆ f : {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ //
            LipschitzOnWith Lstar (f ∘ ofSnowflaking)
              (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁))},
            (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
              |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
                (Finset.range (n + 1)) (rangeSucc_nonempty n)
                (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f.1 (s i ω) + e i ω) L
                (toSnowflaking x) - f.1 x|) '' 𝓧) ∂P) atTop ≤ C := by
  obtain ⟨C, hC_nn, hev⟩ :=
    lipschitzInterp_convergence_rate hα₀ hα₁ h𝓧 hs hindep_se hnoise hL
  let eval : ℕ → (PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) → ℝ := fun n f ↦ ∫ ω, sSup ((fun x ↦
    |lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
      (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (s i ω))
      (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x) - f x|) '' 𝓧) ∂P
  have heval_nn : ∀ n f, 0 ≤ eval n f := fun n f ↦
    integral_nonneg fun ω ↦ Real.sSup_nonneg fun _ hy ↦ by
      rcases hy with ⟨x, _, rfl⟩; exact abs_nonneg _
  exact ⟨C, hC_nn, limsup_iSup_of_eventually_uniform_rate (Lstar := Lstar) (hα₀ := hα₀)
    (hα₁ := hα₁) (𝓧 := 𝓧) (eval := eval) heval_nn hev⟩

/-- Uniform convergence rate for the asymmetric boundary-regression upper envelope:
`asymLipschitzCeiling` achieves rate `convRateSeq d α η n` under asymmetric bounded noise
`e k ω ∈ [e₁, e₂]` with power-law tails at `e₁` and `e₂`. -/
theorem asymLipschitzCeiling_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (h𝓧 : HasRegularBallGeom 𝓧)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs : HasBoundedBelowDensity s P 𝓧)
    {e : ℕ → Ω → ℝ} (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    (hindep_e : iIndepFun e P) (hidist_e : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P)
    {e₁ e₂ η epsbar γ : ℝ} (hη : 0 < η) (heps : 0 < epsbar) (hγ : 0 < γ)
    (hae_e : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    (htail_lo : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e k ω < e₁ + ε})
    (htail_hi : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e₂ - ε < e k ω})
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
          |asymLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L e₁
            (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C := by
  have : IsProbabilityMeasure P := hindep_e.isProbabilityMeasure
  have hL0 : 0 ≤ L := Lstar.coe_nonneg.trans hL
  obtain ⟨ω₀, hω₀⟩ := (hae_e 0).exists
  have he₁₂ : e₁ ≤ e₂ := hω₀.1.trans hω₀.2
  obtain ⟨D, hD_nn, hD⟩ := exists_snowflaked_diam_bound hα₀ hα₁ h𝓧.1
  set K_glob : ℝ := (e₂ - e₁) + ((Lstar : ℝ) + L) * D
  have hK_glob : 0 ≤ K_glob :=
    add_nonneg (sub_nonneg.mpr he₁₂) (mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn)
  refine uniform_rate_of_predictor hα₀ hα₁ h𝓧 hs hindep_se hindep_e hidist_e hη hae_e heps hγ
    htail_lo htail_hi hL
    (fun I hI s₀ y₀ L₀ x ↦ asymLipschitzCeiling I hI s₀ y₀ L₀ e₁ x)
    (fun I hI y f_ext hf_ext ↦ by
      have hm := aemeasurable_lipschitzCeiling_snowflaked hα₀ hα₁ hI
        (fun i _ ↦ (hs.2.2.1 i i).aemeasurable_fst)
        (fun i _ ↦ (hidist_e i i).aemeasurable_fst) f_ext hf_ext L y
      exact (hm.sub (aemeasurable_const (b := e₁))).congr (ae_of_all _ fun ω ↦ by
        dsimp only; rw [Pi.sub_apply, asymLipschitzCeiling_eq]))
    (fun I hI f ω ↦ by
      have hc : Continuous (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
          lipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
            (fun i ↦ toSnowflaking (s i ω))
            (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x) - e₁) :=
        ((lipschitzCeiling_lipschitzWith
          (X := Metric.Snowflaking _ α hα₀ hα₁) I hI _ _ hL0).continuous.comp
          continuous_toSnowflaking).sub continuous_const
      simpa only [asymLipschitzCeiling_eq] using hc)
    (fun I hI s₀ y₁ y₂ hy x ↦ by
      simp only [asymLipschitzCeiling_eq, lipschitzCeiling_def]
      congr 1
      exact Finset.inf'_congr hI rfl fun i hi ↦ by rw [hy i hi])
    hK_glob
    (fun I hI s₀ f e₀ hf_lip he₀ hs₀ x hx ↦
      snowflaked_abs_asymLipschitzCeiling_sub_le_const hα₀ hα₁ hD hI hf_lip hL he₀ hs₀ hx)
    (fun I J hJ hJI s₀ f e₀ δ r hf_lip he₀ hs₀ ⟨i_lo, hi_lo, hei_lo⟩ _ x b hx _ hxb hs_b ↦
      snowflaked_abs_asymLipschitzCeiling_sub_le hα₀ hα₁ hJ hJI hf_lip hL he₀ hs₀ hi_lo
        hei_lo hx hxb hs_b)

/-- Uniform convergence rate for the asymmetric boundary-regression lower envelope:
`asymLipschitzFloor` achieves rate `convRateSeq d α η n` under asymmetric bounded noise
`e k ω ∈ [e₁, e₂]` with power-law tails at `e₁` and `e₂`. -/
theorem asymLipschitzFloor_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (h𝓧 : HasRegularBallGeom 𝓧)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs : HasBoundedBelowDensity s P 𝓧)
    {e : ℕ → Ω → ℝ} (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    (hindep_e : iIndepFun e P) (hidist_e : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P)
    {e₁ e₂ η epsbar γ : ℝ} (hη : 0 < η) (heps : 0 < epsbar) (hγ : 0 < γ)
    (hae_e : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    (htail_lo : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e k ω < e₁ + ε})
    (htail_hi : ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, γ * ε ^ η < P.real {ω | e₂ - ε < e k ω})
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
          |asymLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L e₂
            (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C := by
  have : IsProbabilityMeasure P := hindep_e.isProbabilityMeasure
  have hL0 : 0 ≤ L := Lstar.coe_nonneg.trans hL
  obtain ⟨ω₀, hω₀⟩ := (hae_e 0).exists
  have he₁₂ : e₁ ≤ e₂ := hω₀.1.trans hω₀.2
  obtain ⟨D, hD_nn, hD⟩ := exists_snowflaked_diam_bound hα₀ hα₁ h𝓧.1
  set K_glob : ℝ := (e₂ - e₁) + ((Lstar : ℝ) + L) * D
  have hK_glob : 0 ≤ K_glob :=
    add_nonneg (sub_nonneg.mpr he₁₂) (mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn)
  refine uniform_rate_of_predictor hα₀ hα₁ h𝓧 hs hindep_se hindep_e hidist_e hη hae_e heps hγ
    htail_lo htail_hi hL
    (fun I hI s₀ y₀ L₀ x ↦ asymLipschitzFloor I hI s₀ y₀ L₀ e₂ x)
    (fun I hI y f_ext hf_ext ↦ by
      have hm := aemeasurable_lipschitzFloor_snowflaked hα₀ hα₁ hI
        (fun i _ ↦ (hs.2.2.1 i i).aemeasurable_fst)
        (fun i _ ↦ (hidist_e i i).aemeasurable_fst) f_ext hf_ext L y
      exact (hm.sub (aemeasurable_const (b := e₂))).congr (ae_of_all _ fun ω ↦ by
        dsimp only; rw [Pi.sub_apply, asymLipschitzFloor_eq]))
    (fun I hI f ω ↦ by
      have hc : Continuous (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
          lipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
            (fun i ↦ toSnowflaking (s i ω))
            (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x) - e₂) :=
        ((lipschitzFloor_lipschitzWith
          (X := Metric.Snowflaking _ α hα₀ hα₁) I hI _ _ hL0).continuous.comp
          continuous_toSnowflaking).sub continuous_const
      simpa only [asymLipschitzFloor_eq] using hc)
    (fun I hI s₀ y₁ y₂ hy x ↦ by
      simp only [asymLipschitzFloor_eq, lipschitzFloor_def]
      congr 1
      exact Finset.sup'_congr hI rfl fun i hi ↦ by rw [hy i hi])
    hK_glob
    (fun I hI s₀ f e₀ hf_lip he₀ hs₀ x hx ↦
      snowflaked_abs_asymLipschitzFloor_sub_le_const hα₀ hα₁ hD hI hf_lip hL he₀ hs₀ hx)
    (fun I J hJ hJI s₀ f e₀ δ r hf_lip he₀ hs₀ _ ⟨i_hi, hi_hi, hei_hi⟩ x b hx _ hxb hs_b ↦
      snowflaked_abs_asymLipschitzFloor_sub_le hα₀ hα₁ hJ hJI hf_lip hL he₀ hs₀ hi_hi
        hei_hi hx hxb hs_b)

/-- Uniform convergence rate for the feasible systems set upper envelope `altLipschitzCeiling`
under `IsBoundaryNoise` and `HasBoundedBelowDensity`. -/
theorem altLipschitzCeiling_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (h𝓧 : HasRegularBallGeom 𝓧)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs : HasBoundedBelowDensity s P 𝓧)
    {e : ℕ → Ω → ℝ} (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
          |altLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L ebar
            (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C := by
  obtain ⟨⟨_, hindep_e, hidist_e, hae_e, -, -, -⟩, hη, epsbar, heps, γ, hγ, htail⟩ := hnoise
  obtain ⟨C, hC_nn, hev⟩ := asymLipschitzCeiling_convergence_rate hα₀ hα₁ h𝓧 hs hindep_se
    hindep_e hidist_e hη heps hγ hae_e (fun k ε hε ↦ (htail k ε hε).2)
    (fun k ε hε ↦ (htail k ε hε).1) hL
  refine ⟨C, hC_nn, hev.mono fun n hn f hf_lip ↦ ?_⟩
  simpa only [altLipschitzCeiling_eq, asymLipschitzCeiling_eq, sub_neg_eq_add] using hn f hf_lip

/-- Uniform convergence rate for the feasible systems set lower envelope `altLipschitzFloor`
under `IsBoundaryNoise` and `HasBoundedBelowDensity`. -/
theorem altLipschitzFloor_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (h𝓧 : HasRegularBallGeom 𝓧)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs : HasBoundedBelowDensity s P 𝓧)
    {e : ℕ → Ω → ℝ} (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, sSup ((fun x ↦
          |altLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L ebar
            (toSnowflaking x) - f x|) '' 𝓧) ∂P ≤ C := by
  obtain ⟨⟨_, hindep_e, hidist_e, hae_e, -, -, -⟩, hη, epsbar, heps, γ, hγ, htail⟩ := hnoise
  obtain ⟨C, hC_nn, hev⟩ := asymLipschitzFloor_convergence_rate hα₀ hα₁ h𝓧 hs hindep_se
    hindep_e hidist_e hη heps hγ hae_e (fun k ε hε ↦ (htail k ε hε).2)
    (fun k ε hε ↦ (htail k ε hε).1) hL
  refine ⟨C, hC_nn, hev.mono fun n hn f hf_lip ↦ ?_⟩
  simpa only [altLipschitzFloor_eq, asymLipschitzFloor_eq] using hn f hf_lip

end RateTheorems

end Papers.arxiv_2310_07039
