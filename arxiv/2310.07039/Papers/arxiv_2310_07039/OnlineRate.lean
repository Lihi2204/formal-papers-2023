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

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.DoeblinSampling
public import Papers.arxiv_2310_07039.OnlineLearning
public import Papers.arxiv_2310_07039.OnlineRateCore
public import Papers.arxiv_2310_07039.RateSequence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Papers.arxiv_2310_07039.SnowflakingCover

/-!
# Online Convergence Rates under Regular Sampling (Corollary 4.3)

Online $L^1$ convergence rates `a_n = (n⁻¹ log n)^(α / (d + η α))` for causal Lipschitz
interpolation predictors (`lipschitzInterp`, `altLipschitzCeiling`, `altLipschitzFloor`) and the
NARX specialization (Corollary 4.3) derived from `IsRegularSampling`
(`DoeblinSampling.lean`) and `online_rate_of_predictor` (`OnlineRateCore.lean`).

## Main declarations

- `Papers.arxiv_2310_07039.online_convergence_rate`,
  `Papers.arxiv_2310_07039.limsup_online_convergence_rate`: online convergence rate
  `convRateSeq d α η n` for `lipschitzInterp` (Corollary 4.3).
- `Papers.arxiv_2310_07039.altLipschitzCeiling_online_convergence_rate`,
  `Papers.arxiv_2310_07039.altLipschitzFloor_online_convergence_rate`: worst-case feasible
  systems set counterparts (`autosam.tex:511-512`, Corollary 4.3).
- `Papers.arxiv_2310_07039.narxPiLpEquiv`: canonical embedding of NARX state space into
  `PiLp p (fun _ : Fin (d_y + (d_u + 1) * s) ↦ ℝ)`.
- `Papers.arxiv_2310_07039.cor_online_conv_rate_narx`: NARX specialization of
  Corollary 4.3 under bounded control `𝒰` and `IsRegularSampling`.

## Source correspondence

- Corollary 4.3 (`autosam.tex:535-555`): `online_convergence_rate`,
  `limsup_online_convergence_rate`, `altLipschitzCeiling_online_convergence_rate`,
  `altLipschitzFloor_online_convergence_rate`, `cor_online_conv_rate_narx`.

## Formalization Notes

None. (See `DoeblinSampling.lean` and `OnlineLearning.lean` for the Doeblin hit-count bound
`prob_doeblin_badHit_le` and stopped supermartingale noise bound `prob_online_goodHit_badNoise_le`
replacing the informal strided subsequence sketch in `autosam.tex:550-552`.)
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Metric.Snowflaking (toSnowflaking ofSnowflaking)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Helper Lemmas and Canonical NARX Embedding -/

section Helpers

private lemma snowflaked_abs_sub_le_mul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧_all : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁))) :
    ∀ u ∈ (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)),
      ∀ v ∈ (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)),
        |(f ∘ ofSnowflaking) u - (f ∘ ofSnowflaking) v| ≤ (Lstar : ℝ) * dist u v :=
  fun _ hu _ hv ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul _ hu _ hv

private lemma snowflaked_diam_image_le {d : ℕ} {p : ℝ≥0∞} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧_all : Set (PiLp p (fun _ : Fin d ↦ ℝ))} {D : ℝ}
    (hD : ∀ x ∈ 𝓧_all, ∀ y ∈ 𝓧_all,
      dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking y) ≤ D) :
    ∀ u ∈ (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)),
      ∀ v ∈ (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)),
        dist u v ≤ D := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact hD u hu v hv

/-- Canonical measurable equivalence identifying the NARX state space
`(Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)` with `PiLp p (Fin (d_y + (d_u + 1) * s) → ℝ)`. -/
noncomputable def narxPiLpEquiv (d_y d_u s : ℕ) (p : ℝ≥0∞) :
    ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) ≃
      PiLp p (fun _ : Fin (d_y + (d_u + 1) * s) ↦ ℝ) where
  toFun z := WithLp.toLp p fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl i => z.1 i
    | Sum.inr j => let q := finProdFinEquiv.symm j; z.2 q.1 q.2
  invFun v :=
    (fun i ↦ v (finSumFinEquiv (Sum.inl i)),
      fun a b ↦ v (finSumFinEquiv (Sum.inr (finProdFinEquiv (a, b)))))
  left_inv z := by
    ext i
    · simp
    · simp
  right_inv v := by
    ext k
    dsimp only [WithLp.ofLp_toLp]
    cases hk : finSumFinEquiv.symm k with
    | inl i =>
      dsimp only
      have hk' : finSumFinEquiv (Sum.inl i) = k := by
        simpa [hk] using finSumFinEquiv.apply_symm_apply k
      rw [hk']
    | inr j =>
      dsimp only
      have hk' : finSumFinEquiv (Sum.inr j) = k := by
        simpa [hk] using finSumFinEquiv.apply_symm_apply k
      rw [finProdFinEquiv.apply_symm_apply, hk']

/-- Coordinate-level unfolding of `narxPiLpEquiv`. -/
theorem narxPiLpEquiv_apply (d_y d_u s : ℕ) (p : ℝ≥0∞)
    (z : (Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ))
    (k : Fin (d_y + (d_u + 1) * s)) :
    narxPiLpEquiv d_y d_u s p z k =
      match finSumFinEquiv.symm k with
      | Sum.inl i => z.1 i
      | Sum.inr j => let q := finProdFinEquiv.symm j; z.2 q.1 q.2 := by rfl

lemma continuous_narxPiLpEquiv (d_y d_u s : ℕ) (p : ℝ≥0∞) :
    Continuous (narxPiLpEquiv d_y d_u s p) := by
  refine (PiLp.continuous_toLp p _).comp (continuous_pi fun k ↦ ?_)
  cases hk : finSumFinEquiv.symm k with
  | inl i =>
    dsimp only
    exact (continuous_apply i).comp continuous_fst
  | inr j =>
    dsimp only
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)

lemma continuous_narxPiLpEquiv_symm (d_y d_u s : ℕ) (p : ℝ≥0∞) :
    Continuous (narxPiLpEquiv d_y d_u s p).symm := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i ↦ PiLp.continuous_apply p _ _
  · exact continuous_pi fun a ↦ continuous_pi fun b ↦ PiLp.continuous_apply p _ _

private lemma measurable_narxState_of_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d_y d_u s : ℕ}
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ} (hf : Measurable f)
    {y_init : ℤ → Ω → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k)) :
    ∀ k : ℕ, Measurable[ℱ k] (narxState f y_init u e k) ∧
      Measurable[ℱ (k + 1)] (narxOutput f y_init u e k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hx_meas : Measurable[ℱ k] (narxState f y_init u e k) := by
      have hstate : narxState f y_init u e k = fun ω ↦
          (fun j : Fin d_y ↦
              let i : ℤ := (k : ℤ) - d_y + j
              if 0 ≤ i then narxOutput f y_init u e i.toNat ω else y_init i ω,
            fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω) :=
        funext (narxState_def f y_init u e k)
      rw [hstate]
      refine Measurable.prodMk ?_ ?_
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        dsimp only
        have hj : (j : ℕ) < d_y := j.isLt
        set i : ℤ := (k : ℤ) - d_y + j
        by_cases hi : 0 ≤ i
        · have hm : i.toNat < k := by dsimp [i]; omega
          have heq : (fun ω ↦ if 0 ≤ i then narxOutput f y_init u e i.toNat ω else y_init i ω) =
              narxOutput f y_init u e i.toNat := by
            ext ω; simp [hi]
          rw [heq]
          exact (ih i.toNat hm).2.mono (ℱ.mono (by omega)) le_rfl
        · have heq : (fun ω ↦ if 0 ≤ i then narxOutput f y_init u e i.toNat ω else y_init i ω) =
              y_init i := by
            ext ω; simp [hi]
          rw [heq]
          exact (hy_meas i).mono (ℱ.mono (Nat.zero_le k)) le_rfl
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        have hj : (j : ℕ) < d_u + 1 := j.isLt
        set i : ℤ := (k : ℤ) - d_u + j
        have hi_le : i.toNat ≤ k := by dsimp [i]; omega
        exact (hu_meas i).mono (ℱ.mono hi_le) le_rfl
    have hy_k : Measurable[ℱ (k + 1)] (narxOutput f y_init u e k) := by
      have heq : narxOutput f y_init u e k = fun ω ↦ f (narxState f y_init u e k ω) + e k ω :=
        funext (narxOutput_eq f y_init u e k)
      rw [heq]
      exact (hf.comp (hx_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl)).add (he_meas k)
    exact ⟨hx_meas, hy_k⟩

private lemma narx_ae_box_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d_y d_u s : ℕ} {p : ℝ≥0∞}
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ} {Mstar ebar M_init R_u : ℝ}
    (hf_bdd : ∀ z, |f z| ≤ Mstar)
    {y_init : ℤ → Ω → ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ M_init)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰_sub : 𝒰 ⊆ Metric.closedBall 0 R_u)
    {u : ℤ → Ω → Fin s → ℝ} (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {e : ℕ → Ω → ℝ} (he_ae : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc (-ebar) ebar) :
    let B : ℝ := max (max M_init (Mstar + ebar)) (max R_u 0)
    ∀ k, ∀ᵐ ω ∂P, ∀ r : Fin (d_y + (d_u + 1) * s),
      |narxPiLpEquiv d_y d_u s p (narxState f y_init u e k ω) r| ≤ B := by
  intro B k
  have hy_all : ∀ᵐ ω ∂P, ∀ m < k, |narxOutput f y_init u e m ω| ≤ Mstar + ebar := by
    have he_all : ∀ᵐ ω ∂P, ∀ m ∈ Finset.range k, e m ω ∈ Set.Icc (-ebar) ebar :=
      (Filter.eventually_all_finset (Finset.range k)).mpr fun m _ ↦ he_ae m
    filter_upwards [he_all] with ω hω m hm
    rw [narxOutput_eq]
    exact (abs_add_le _ _).trans (add_le_add (hf_bdd (narxState f y_init u e m ω))
      (abs_le.mpr (hω m (Finset.mem_range.mpr hm))))
  have hy_init_fin : ∀ᵐ ω ∂P, ∀ j : Fin d_y, |y_init ((k : ℤ) - d_y + j) ω| ≤ M_init :=
    ((Filter.eventually_all_finset (Finset.univ : Finset (Fin d_y))).mpr fun j _ ↦
      hy_bdd ((k : ℤ) - d_y + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
  have hu_fin : ∀ᵐ ω ∂P, ∀ j : Fin (d_u + 1), u ((k : ℤ) - d_u + j) ω ∈ 𝒰 :=
    ((Filter.eventually_all_finset (Finset.univ : Finset (Fin (d_u + 1)))).mpr fun j _ ↦
      hu_ae ((k : ℤ) - d_u + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
  filter_upwards [hy_all, hy_init_fin, hu_fin] with ω hyω hyiω huω r
  rw [narxPiLpEquiv_apply]
  cases hr : finSumFinEquiv.symm r with
  | inl j =>
    rw [narxState_def]
    dsimp only
    have hj : (j : ℕ) < d_y := j.isLt
    set i : ℤ := (k : ℤ) - d_y + j
    by_cases hi : 0 ≤ i
    · simp only [hi, ↓reduceIte]
      exact (hyω i.toNat (by dsimp [i]; omega)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · simp only [hi, ↓reduceIte]
      exact (hyiω j).trans ((le_max_left _ _).trans (le_max_left _ _))
  | inr qidx =>
    rw [narxState_def]
    dsimp only
    have hnorm : ‖u ((k : ℤ) - d_u + (finProdFinEquiv.symm qidx).1) ω‖ ≤ R_u := by
      have hm := h𝒰_sub (huω (finProdFinEquiv.symm qidx).1)
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hcoord : |u ((k : ℤ) - d_u + (finProdFinEquiv.symm qidx).1) ω
        (finProdFinEquiv.symm qidx).2| ≤ R_u :=
      (norm_le_pi_norm (u _ ω) (finProdFinEquiv.symm qidx).2).trans hnorm
    exact hcoord.trans ((le_max_left _ _).trans (le_max_right _ _))

end Helpers

/-! ### Online Convergence Rate Theorems (Corollary 4.3) -/

section OnlineRateTheorems

/-- Under `IsBoundaryNoise`, `IsRegularSampling` on `𝓧bar ⊆ 𝓧_all` satisfying `HasRegularBallGeom`,
and boundedness of `𝓧_all`, the scaled expected one-step prediction error of `lipschitzInterp`
decays at rate `convRateSeq d α η n` uniformly over `Lstar`-Lipschitz functions (`Lstar ≤ L`). -/
theorem online_convergence_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, |f (x (n + 1) ω) -
          lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
            (toSnowflaking (x (n + 1) ω))| ∂P ≤ C := by
  obtain ⟨⟨hebar, hindep_e, -, hae_e, -, -, -⟩, hη, epsbar, heps, γ, hγ, htail⟩ := hnoise
  obtain ⟨D, hD_nn, hD⟩ := exists_snowflaked_diam_isBounded hα₀ hα₁ hbdd_all
  set K_glob : ℝ := ebar + ((Lstar : ℝ) + L) / 2 * D
  refine online_rate_of_predictor ℱ hα₀ hα₁ hsub_bar h𝓧bar hx_meas hx_all hreg he_meas
    he_indep hindep_e hη hae_e heps hγ (fun k ε hε ↦ (htail k ε hε).2)
    (fun k ε hε ↦ (htail k ε hε).1) hL (lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁))
    (fun I hI n f_ext hf_ext ↦ by
      have hm1 := aemeasurable_lipschitzCeiling_snow_online (P := P) ℱ hα₀ hα₁ I hI n hx_meas
        he_meas f_ext hf_ext L
      have hm2 := aemeasurable_lipschitzFloor_snow_online (P := P) ℱ hα₀ hα₁ I hI n hx_meas
        he_meas f_ext hf_ext L
      exact ((hm1.add hm2).div_const 2).congr (ae_of_all _ fun ω ↦ by
        simp only [lipschitzInterp_def, Pi.add_apply]))
    (fun I hI s₀ y₁ y₂ hy z ↦ by
      rw [lipschitzInterp_def, lipschitzInterp_def, lipschitzCeiling_def, lipschitzCeiling_def,
        lipschitzFloor_def, lipschitzFloor_def]
      congr 2
      · exact Finset.inf'_congr hI rfl fun i hi ↦ by rw [hy i hi]
      · exact Finset.sup'_congr hI rfl fun i hi ↦ by rw [hy i hi])
    (K_glob := K_glob)
    (add_nonneg hebar.le (mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn))
    (fun I hI s₀ f e₀ hf_lip he₀ hs₀ z hz ↦ by
      simpa only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
        abs_lipschitzInterp_sub_le_const (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
          (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧_all)
          (snowflaked_abs_sub_le_mul hα₀ hα₁ hf_lip) Lstar.coe_nonneg hL
          (fun i hi ↦ abs_le.mpr (he₀ i hi)) (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩)
          (snowflaked_diam_image_le hα₀ hα₁ hD) ⟨z, hz, rfl⟩)
    (fun I J hJ hJI s₀ f e₀ δ r hf_lip he₀ hs₀ ⟨i_lo, hi_lo, hei_lo⟩ ⟨i_hi, hi_hi, hei_hi⟩
        z b hz _ hzb hsb ↦ by
      have hbase := abs_lipschitzInterp_sub_le (X := Metric.Snowflaking _ α hα₀ hα₁) hJ hJI e₀
        (snowflaked_abs_sub_le_mul hα₀ hα₁ hf_lip) hL (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩)
        ⟨z, hz, rfl⟩
      simp only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] at hbase
      have hsup_le : I.sup' (hJ.mono hJI) e₀ ≤ ebar :=
        Finset.sup'_le _ _ fun i hi ↦ (he₀ i hi).2
      have hinf_ge : -ebar ≤ I.inf' (hJ.mono hJI) e₀ :=
        Finset.le_inf' _ _ fun i hi ↦ (he₀ i hi).1
      have hLn : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
      have hJ_inf := snowflaked_inf'_ball_le_online hα₀ hα₁ hJ (Lstar := Lstar) (L := L)
        (e_lo := -ebar) hi_lo hei_lo hzb (hsb i_lo hi_lo) hLn
      have hJ_sup := snowflaked_le_sup'_ball_online hα₀ hα₁ hJ (Lstar := Lstar) (L := L)
        (e_hi := ebar) hi_hi hei_hi hzb (hsb i_hi hi_hi) hLn
      have hmax : max (I.sup' (hJ.mono hJI) e₀ + J.inf' hJ (fun i ↦ e₀ i + ((Lstar : ℝ) + L) *
            dist (toSnowflaking z : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i))))
          (-(I.inf' (hJ.mono hJI) e₀) - J.sup' hJ (fun i ↦ e₀ i - ((Lstar : ℝ) + L) *
            dist (toSnowflaking z : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s₀ i)))) ≤
          δ + ((Lstar : ℝ) + L) * (2 * r) := max_le (by linarith) (by linarith)
      have h2 := hbase.trans (div_le_div_of_nonneg_right hmax (by norm_num))
      have hr_pos : 0 < r := dist_nonneg.trans_lt hzb
      have hδ_pos : 0 < δ := by linarith [hei_lo, (he₀ i_lo (hJI hi_lo)).1]
      have hnn : 0 ≤ δ + 2 * ((Lstar : ℝ) + L) * r := by nlinarith
      linarith)

/-- `Filter.limsup` form of `online_convergence_rate` for each target function `f` that is
`Lstar`-Lipschitz in the snowflaked metric on `𝓧_all`. -/
theorem limsup_online_convergence_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun n ↦ (convRateSeq d α η n)⁻¹ * ∫ ω, |f (x (n + 1) ω) -
            lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
              (toSnowflaking (x (n + 1) ω))| ∂P) ∧
        Filter.limsup (fun n ↦ (convRateSeq d α η n)⁻¹ * ∫ ω, |f (x (n + 1) ω) -
          lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L
            (toSnowflaking (x (n + 1) ω))| ∂P) atTop ≤ C := by
  obtain ⟨C, hC_nn, hev⟩ := online_convergence_rate ℱ hα₀ hα₁ hbdd_all hsub_bar h𝓧bar
    hx_meas hx_all hreg he_meas he_indep hnoise hL
  refine ⟨C, hC_nn, fun f hf ↦ ?_⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq d α η n)⁻¹ *
      ∫ ω, |f (x (n + 1) ω) - lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
        (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (x i ω))
        (fun i ↦ f (x i ω) + e i ω) L (toSnowflaking (x (n + 1) ω))| ∂P) :=
    isCoboundedUnder_le_of_eventually_le atTop (x := 0) (Eventually.of_forall fun n ↦
      mul_nonneg (inv_nonneg.mpr (convRateSeq_nonneg d α η n))
        (integral_nonneg fun _ ↦ abs_nonneg _))
  exact ⟨⟨C, hev.mono fun _ hn ↦ hn f hf⟩,
    Filter.limsup_le_of_le hcobdd (hev.mono fun _ hn ↦ hn f hf)⟩

/-- Online convergence rate `convRateSeq d α η n` for the feasible systems set upper envelope
`altLipschitzCeiling` under `IsBoundaryNoise` and `IsRegularSampling`. -/
theorem altLipschitzCeiling_online_convergence_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, |f (x (n + 1) ω) -
          altLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L ebar
            (toSnowflaking (x (n + 1) ω))| ∂P ≤ C := by
  obtain ⟨⟨hebar, hindep_e, -, hae_e, -, -, -⟩, hη, epsbar, heps, γ, hγ, htail⟩ := hnoise
  obtain ⟨D, hD_nn, hD⟩ := exists_snowflaked_diam_isBounded hα₀ hα₁ hbdd_all
  refine online_rate_of_predictor ℱ hα₀ hα₁ hsub_bar h𝓧bar hx_meas hx_all hreg he_meas
    he_indep hindep_e hη hae_e heps hγ (fun k ε hε ↦ (htail k ε hε).2)
    (fun k ε hε ↦ (htail k ε hε).1) hL
    (fun I hI s₀ y₀ L₀ z ↦ altLipschitzCeiling I hI s₀ y₀ L₀ ebar z)
    (fun I hI n f_ext hf_ext ↦ by
      have hm := aemeasurable_lipschitzCeiling_snow_online (P := P) ℱ hα₀ hα₁ I hI n hx_meas
        he_meas f_ext hf_ext L
      exact (hm.add_const ebar).congr (ae_of_all _ fun ω ↦ by
        simp only [altLipschitzCeiling_eq]))
    (fun I hI s₀ y₁ y₂ hy z ↦ by
      simp only [altLipschitzCeiling_eq, lipschitzCeiling_def]
      congr 1; exact Finset.inf'_congr hI rfl fun i hi ↦ by rw [hy i hi])
    (K_glob := 2 * ebar + ((Lstar : ℝ) + L) * D)
    (add_nonneg (by positivity) (mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn))
    (fun I hI s₀ f e₀ hf_lip he₀ hs₀ z hz ↦ by
      simpa only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
        abs_altLipschitzCeiling_sub_le_const (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
          (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧_all)
          (snowflaked_abs_sub_le_mul hα₀ hα₁ hf_lip) Lstar.coe_nonneg hL
          (fun i hi ↦ abs_le.mpr (he₀ i hi)) (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩)
          (snowflaked_diam_image_le hα₀ hα₁ hD) ⟨z, hz, rfl⟩)
    (fun I J hJ hJI s₀ f e₀ δ r hf_lip he₀ hs₀ ⟨i_lo, hi_lo, hei_lo⟩ _ z b hz _ hzb hsb ↦ by
      have hbase := abs_altLipschitzCeiling_sub_le (X := Metric.Snowflaking _ α hα₀ hα₁) hJ hJI
        (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧_all)
        (snowflaked_abs_sub_le_mul hα₀ hα₁ hf_lip) hL (fun i hi ↦ abs_le.mpr (he₀ i hi))
        (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩) ⟨z, hz, rfl⟩
      simp only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] at hbase
      have hJ_inf := snowflaked_inf'_ball_le_online hα₀ hα₁ hJ (Lstar := Lstar) (L := L)
        (e_lo := -ebar) hi_lo hei_lo hzb (hsb i_lo hi_lo) (by linarith [Lstar.coe_nonneg])
      linarith)

/-- Online convergence rate `convRateSeq d α η n` for the feasible systems set lower envelope
`altLipschitzFloor` under `IsBoundaryNoise` and `IsRegularSampling`. -/
theorem altLipschitzFloor_online_convergence_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, |f (x (n + 1) ω) -
          altLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) L ebar
            (toSnowflaking (x (n + 1) ω))| ∂P ≤ C := by
  obtain ⟨⟨hebar, hindep_e, -, hae_e, -, -, -⟩, hη, epsbar, heps, γ, hγ, htail⟩ := hnoise
  obtain ⟨D, hD_nn, hD⟩ := exists_snowflaked_diam_isBounded hα₀ hα₁ hbdd_all
  refine online_rate_of_predictor ℱ hα₀ hα₁ hsub_bar h𝓧bar hx_meas hx_all hreg he_meas
    he_indep hindep_e hη hae_e heps hγ (fun k ε hε ↦ (htail k ε hε).2)
    (fun k ε hε ↦ (htail k ε hε).1) hL
    (fun I hI s₀ y₀ L₀ z ↦ altLipschitzFloor I hI s₀ y₀ L₀ ebar z)
    (fun I hI n f_ext hf_ext ↦ by
      have hm := aemeasurable_lipschitzFloor_snow_online (P := P) ℱ hα₀ hα₁ I hI n hx_meas
        he_meas f_ext hf_ext L
      exact (hm.add_const (-ebar)).congr (ae_of_all _ fun ω ↦ by
        simp only [altLipschitzFloor_eq]; ring))
    (fun I hI s₀ y₁ y₂ hy z ↦ by
      simp only [altLipschitzFloor_eq, lipschitzFloor_def]
      congr 1; exact Finset.sup'_congr hI rfl fun i hi ↦ by rw [hy i hi])
    (K_glob := 2 * ebar + ((Lstar : ℝ) + L) * D)
    (add_nonneg (by positivity) (mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn))
    (fun I hI s₀ f e₀ hf_lip he₀ hs₀ z hz ↦ by
      simpa only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
        abs_altLipschitzFloor_sub_le_const (X := Metric.Snowflaking _ α hα₀ hα₁) I hI
          (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧_all)
          (snowflaked_abs_sub_le_mul hα₀ hα₁ hf_lip) Lstar.coe_nonneg hL
          (fun i hi ↦ abs_le.mpr (he₀ i hi)) (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩)
          (snowflaked_diam_image_le hα₀ hα₁ hD) ⟨z, hz, rfl⟩)
    (fun I J hJ hJI s₀ f e₀ δ r hf_lip he₀ hs₀ _ ⟨i_hi, hi_hi, hei_hi⟩ z b hz _ hzb hsb ↦ by
      have hbase := abs_altLipschitzFloor_sub_le (X := Metric.Snowflaking _ α hα₀ hα₁) hJ hJI
        (f := f ∘ ofSnowflaking) (e := e₀) (𝓧 := toSnowflaking '' 𝓧_all)
        (snowflaked_abs_sub_le_mul hα₀ hα₁ hf_lip) hL (fun i hi ↦ abs_le.mpr (he₀ i hi))
        (fun i hi ↦ ⟨s₀ i, hs₀ i hi, rfl⟩) ⟨z, hz, rfl⟩
      simp only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] at hbase
      have hJ_sup := snowflaked_le_sup'_ball_online hα₀ hα₁ hJ (Lstar := Lstar) (L := L)
        (e_hi := ebar) hi_hi hei_hi hzb (hsb i_hi hi_hi) (by linarith [Lstar.coe_nonneg])
      linarith)

/-- For the causal NARX dynamical system `y_n = f(x_n) + e_n` with bounded control space `𝒰 ⊂ ℝ^s`,
bounded target `f` that is `Lstar`-Lipschitz in the snowflaked `PiLp p` metric (`Lstar ≤ L`),
`IsBoundaryNoise e P ebar η`, and `IsRegularSampling` on `𝓧bar` satisfying `HasRegularBallGeom`,
the expected scaled one-step prediction error has finite `limsup` at rate
`convRateSeq (d_y + (d_u + 1) * s) α η n`. -/
theorem cor_online_conv_rate_narx {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u s : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ M_init)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar η : ℝ} (hnoise : IsBoundaryNoise e P ebar η)
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (f ∘ (narxPiLpEquiv d_y d_u s p).symm ∘
      (ofSnowflaking :
        Metric.Snowflaking (PiLp p (fun _ : Fin (d_y + (d_u + 1) * s) ↦ ℝ)) α hα₀ hα₁ → _)))
    (hf_bdd : ∀ z, |f z| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L)
    {𝓧bar : Set (PiLp p (fun _ : Fin (d_y + (d_u + 1) * s) ↦ ℝ))}
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    (hreg : IsRegularSampling ℱ
      (fun k ω ↦ narxPiLpEquiv d_y d_u s p (narxState f y_init u e k ω)) P 𝓧bar) :
    ∃ C : ℝ, 0 ≤ C ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq (d_y + (d_u + 1) * s) α η n)⁻¹ *
        ∫ ω, |f (narxState f y_init u e (n + 1) ω) -
          lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (narxPiLpEquiv d_y d_u s p (narxState f y_init u e i ω)))
            (fun i ↦ narxOutput f y_init u e i ω) L
            (toSnowflaking (narxPiLpEquiv d_y d_u s p (narxState f y_init u e (n + 1) ω)))| ∂P) ∧
      Filter.limsup (fun n ↦ (convRateSeq (d_y + (d_u + 1) * s) α η n)⁻¹ *
        ∫ ω, |f (narxState f y_init u e (n + 1) ω) -
          lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (narxPiLpEquiv d_y d_u s p (narxState f y_init u e i ω)))
            (fun i ↦ narxOutput f y_init u e i ω) L
            (toSnowflaking (narxPiLpEquiv d_y d_u s p (narxState f y_init u e (n + 1) ω)))| ∂P)
        atTop ≤ C := by
  let e_narx := narxPiLpEquiv d_y d_u s p
  let d : ℕ := d_y + (d_u + 1) * s
  have hf_cont : Continuous f := by
    have hcomp : f = (f ∘ e_narx.symm ∘ (ofSnowflaking :
        Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁ → _)) ∘
        toSnowflaking ∘ e_narx := by
      ext z
      simp [e_narx, Metric.Snowflaking.ofSnowflaking_toSnowflaking]
    rw [hcomp]
    exact hf.continuous.comp
      (Metric.Snowflaking.continuous_toSnowflaking.comp (continuous_narxPiLpEquiv d_y d_u s p))
  have hx_meas : ∀ k,
      Measurable[ℱ k] (fun ω ↦ e_narx (narxState f y_init u e k ω)) := fun k ↦
    (continuous_narxPiLpEquiv d_y d_u s p).measurable.comp
      (measurable_narxState_of_measurable ℱ hf_cont.measurable hy_meas hu_meas he_meas k).1
  obtain ⟨R_u, hR_u⟩ := h𝒰.subset_closedBall (0 : Fin s → ℝ)
  let B : ℝ := max (max M_init (Mstar + ebar)) (max R_u 0)
  have hB_nn : 0 ≤ B := le_trans (le_max_right R_u 0) (le_max_right _ _)
  let 𝓧_box : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := {v | ∀ r : Fin d, |v r| ≤ B}
  have hbdd_box : Bornology.IsBounded 𝓧_box := by
    refine (Metric.isBounded_closedBall (x := (0 : PiLp p (fun _ : Fin d ↦ ℝ)))
      (r := (d : ℝ) * B)).subset fun v hv ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_piLp_le_sum_abs v).trans ?_
    calc
      ∑ r : Fin d, |v r| ≤ ∑ _ : Fin d, B := Finset.sum_le_sum fun r _ ↦ hv r
      _ = (d : ℝ) * B := by simp
  let 𝓧_all : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := 𝓧_box ∪ 𝓧bar
  have hbdd_all : Bornology.IsBounded 𝓧_all := hbdd_box.union h𝓧bar.1.isBounded
  have hx_all : ∀ k, ∀ᵐ ω ∂P, e_narx (narxState f y_init u e k ω) ∈ 𝓧_all := fun k ↦
    (narx_ae_box_bound hf_bdd hy_bdd hR_u hu_ae hnoise.isGeneralNoise.2.2.2.1 k).mono
      fun _ h ↦ Or.inl h
  obtain ⟨C, hC_nn, hlim⟩ := limsup_online_convergence_rate ℱ hα₀ hα₁ hbdd_all
    Set.subset_union_right h𝓧bar hx_meas hx_all hreg he_meas he_indep hnoise hL
  refine ⟨C, hC_nn, ?_⟩
  let g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ := f ∘ e_narx.symm
  have hg_lip : LipschitzOnWith Lstar (g ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) := hf.lipschitzOnWith
  simpa only [g, Function.comp_def, Equiv.symm_apply_apply, narxOutput_eq] using hlim g hg_lip

end OnlineRateTheorems

end Papers.arxiv_2310_07039
