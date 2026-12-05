module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03201.OptimalSampleRank
public import Papers.arxiv_2311_03201.VoronoiPartition

/-!
# Voronoi Tessellation Eigenvalue Tail Decay and Asymptotic Ill-Conditioning

This module formalizes the main eigenvalue tail decay theorem (Theorem 1) and asymptotic condition
number divergence (Corollary 1) from `arXiv:2311.03201v1` (Section 2), building on the local
correlation bounds, Appendix Lemma 1, and Voronoi tessellation regularity established in
`VoronoiPartition`:

1. **Main theorem (`eigenvalue_tail_decay_main`)**: proves Theorem 1 (`\label{main}`), bounding
   $(n+1)^{-1} \sum_{i \ge k} \lambda_{n+1,i}$ by $C_1 \sum_{i=k}^n \lambda_i +
   C_2 (c(\delta_{\max})^{-1} - 1)$ using Appendix Lemma 1 and Optimality B and C.
2. **Asymptotic ill-conditioning (`largest_eigenvalue_div_n_liminf_pos`,
   `ith_eigenvalue_div_n_tendsto_zero`, `condition_number_tendsto_atTop`)**: proves Corollary 1
   (`\label{eqn:cond-number}`), establishing $\liminf_{n\to\infty} \lambda_{n+1,0}/(n+1) > 0$,
   $\lambda_{n+1, i_n}/(n+1) \to 0$ as $i_n \to \infty$, and
   $\lambda_{n+1,0} / \lambda_{n+1, i_n} \to \infty$.

## Main declarations

* `CenteredSpatialProcess.eigenvalue_tail_decay_main`: Theorem 1 (`\label{main}`).
* `CenteredSpatialProcess.largest_eigenvalue_div_n_liminf_pos`,
  `CenteredSpatialProcess.ith_eigenvalue_div_n_tendsto_zero`,
  `CenteredSpatialProcess.condition_number_tendsto_atTop`:
  Corollary 1 (`\label{eqn:cond-number}`).

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 2, Equations (`\label{eqn:main-01}`, `\label{eqn:cond-number}`),
  Theorem 1 (`\label{main}`), Corollary 1: `eigenvalue_tail_decay_main`,
  `largest_eigenvalue_div_n_liminf_pos`, `ith_eigenvalue_div_n_tendsto_zero`,
  `condition_number_tendsto_atTop`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

namespace CenteredSpatialProcess

variable {d : ℕ} {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : CenteredSpatialProcess d Ω P)

private lemma integrable_continuous_domain (f : C(proc.domain, ℝ)) :
    Integrable f proc.domainMeasure :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma exists_diag_min :
    ∃ m : ℝ, 0 < m ∧ ∀ x : proc.domain, m ≤ proc.covKernel (x, x) := by
  let f : C(proc.domain, ℝ) :=
    ⟨fun x : proc.domain ↦ proc.covKernel (x, x),
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  exact ⟨proc.covKernel (x₀, x₀), proc.diag_pos x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩

private lemma diag_integral_pos :
    0 < ∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure := by
  obtain ⟨m, hm_pos, hm_le⟩ := proc.exists_diag_min
  have hconst : Integrable (fun _ : proc.domain ↦ m) proc.domainMeasure :=
    integrable_const m
  have hdiag : Integrable (fun s : proc.domain ↦ proc.covKernel (s, s)) proc.domainMeasure :=
    proc.integrable_continuous_domain ⟨fun s ↦ proc.covKernel (s, s),
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩
  have hle : ∫ _ : proc.domain, m ∂proc.domainMeasure ≤
      ∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure :=
    integral_mono hconst hdiag hm_le
  rw [integral_const, proc.domainMeasure_real_univ, smul_eq_mul] at hle
  have hvol : 0 < volume.real proc.domain := proc.volume_real_domain_pos
  nlinarith


/-! ### 4. Main Theorem: Eigenvalue Tail Decay -/

private lemma sampleEigenvalues_eq_zero_of_finrank_le {m : ℕ} (s : Fin m → proc.domain)
    (i : Fin m) (hrank : Module.finrank ℝ (proc.sampleSubspace s) ≤ i.1) :
    proc.sampleEigenvalues s i = 0 := by
  by_contra hne
  have hpos : 0 < proc.sampleEigenvalues s i :=
    lt_of_le_of_ne (proc.sampleEigenvalues_nonneg s i) (Ne.symm hne)
  set r : ℕ := Module.finrank ℝ (proc.sampleSubspace s)
  let Z : Fin (r + 1) → proc.sampleSubspace s := fun a ↦
    ⟨proc.principalComponent s ⟨a.1, by omega⟩,
      proc.principalComponent_mem_sampleSubspace s ⟨a.1, by omega⟩⟩
  have hZ_orth : Pairwise fun a b : Fin (r + 1) ↦ ⟪Z a, Z b⟫_ℝ = 0 := by
    intro a b hab
    change ⟪proc.principalComponent s ⟨a.1, by omega⟩,
      proc.principalComponent s ⟨b.1, by omega⟩⟫_ℝ = 0
    rw [proc.inner_principalComponent, ite_eq_right_iff]
    intro heq
    exact False.elim (hab (Fin.ext (Fin.mk.inj heq)))
  have hZ_ne : ∀ a : Fin (r + 1), Z a ≠ 0 := by
    intro a ha
    have ha_norm : ‖(Z a : Lp ℝ 2 P)‖ ^ 2 = 0 := by simp [ha]
    have hai : a.1 ≤ i.1 := (Nat.le_of_lt_succ a.2).trans hrank
    have heig_ge : proc.sampleEigenvalues s i ≤ proc.sampleEigenvalues s ⟨a.1, by omega⟩ :=
      proc.sampleEigenvalues_antitone s (Fin.le_def.mpr hai)
    have hnorm_eq := proc.norm_sq_principalComponent s ⟨a.1, by omega⟩
    change ‖(Z a : Lp ℝ 2 P)‖ ^ 2 = proc.sampleEigenvalues s ⟨a.1, by omega⟩ at hnorm_eq
    linarith
  have hli : LinearIndependent ℝ Z := linearIndependent_of_ne_zero_of_inner_eq_zero hZ_ne hZ_orth
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

private lemma predictive_error_integral_le {n : ℕ} (s : Fin (n + 1) → proc.domain)
    (hinj : Function.Injective s) :
    ∫ x : proc.domain, ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure ≤
      2 * (1 - proc.localCorrelation
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
          Metric.diam (proc.voronoiCell s i))) *
        ∫ x : proc.domain, proc.covKernel (x, x) ∂proc.domainMeasure := by
  let δmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
    Metric.diam (proc.voronoiCell s i)
  have hint_pred : Integrable
      (fun x : proc.domain ↦ ‖proc.field x - proc.predictiveProcess s x‖ ^ 2)
      proc.domainMeasure := by
    have hcont : Continuous
        (fun x : proc.domain ↦ ‖proc.field x - proc.predictiveProcess s x‖ ^ 2) :=
      ((proc.continuous_field_subtype.sub
        ((proc.sampleSubspace s).starProjection.continuous.comp
          proc.continuous_field_subtype)).norm).pow 2
    exact proc.integrable_continuous_domain ⟨_, hcont⟩
  have hint_K : Integrable (fun x : proc.domain ↦ proc.covKernel (x, x)) proc.domainMeasure :=
    proc.integrable_continuous_domain ⟨fun x ↦ proc.covKernel (x, x),
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩
  rw [← proc.sum_setIntegral_voronoiCell (Nat.succ_pos n) hinj hint_pred,
    ← proc.sum_setIntegral_voronoiCell (Nat.succ_pos n) hinj hint_K, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let yi : proc.processHilbertSpace :=
    ⟨proc.field (s i), proc.field_mem_processHilbertSpace (s i)⟩
  let Wi : Submodule ℝ proc.processHilbertSpace := Submodule.span ℝ {yi}
  have hfin_Wi : FiniteDimensional ℝ Wi :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton yi)
  let Wi_Lp : Submodule ℝ (Lp ℝ 2 P) := Wi.map proc.processHilbertSpace.subtype
  have hfin_Wi_Lp : FiniteDimensional ℝ Wi_Lp := inferInstance
  have hWi_le_Hn : Wi_Lp ≤ proc.sampleSubspace s := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only [Wi] at hu
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  have hdiam_i : ∀ x ∈ proc.voronoiCell s i, dist x (s i) ≤ δmax := fun x hx ↦
    le_trans (Metric.dist_le_diam_of_mem (proc.isCompact_voronoiCell s i).isBounded hx
      (proc.self_mem_voronoiCell s i))
      (Finset.le_sup' (fun j : Fin (n + 1) ↦ Metric.diam (proc.voronoiCell s j))
        (Finset.mem_univ i))
  have hlem1 := (proc.lemma1_local_projection_bounds (proc.measurableSet_voronoiCell s i)
    (proc.self_mem_voronoiCell s i) hdiam_i Wi).1
  have hyi_mem : proc.field (s i) ∈ Wi_Lp :=
    ⟨yi, Submodule.subset_span rfl, rfl⟩
  have hproj_si : Wi_Lp.starProjection (proc.field (s i)) = proc.field (s i) :=
    Submodule.starProjection_eq_self_iff.mpr hyi_mem
  have hrhs_zero : proc.localCorrelation δmax * (proc.domainMeasure.real (proc.voronoiCell s i)) *
      ‖proc.field (s i) - Wi_Lp.starProjection (proc.field (s i))‖ ^ 2 = 0 := by
    simp [hproj_si]
  rw [hrhs_zero] at hlem1
  have hWi_bound : ∫ x in proc.voronoiCell s i,
      ‖proc.field x - Wi_Lp.starProjection (proc.field x)‖ ^ 2 ∂proc.domainMeasure ≤
      2 * (1 - proc.localCorrelation δmax) *
        ∫ x in proc.voronoiCell s i, proc.covKernel (x, x) ∂proc.domainMeasure := by
    linarith
  have hint_Wi : Integrable
      (fun x : proc.domain ↦ ‖proc.field x - Wi_Lp.starProjection (proc.field x)‖ ^ 2)
      proc.domainMeasure := by
    have hcont : Continuous
        (fun x : proc.domain ↦ ‖proc.field x - Wi_Lp.starProjection (proc.field x)‖ ^ 2) :=
      ((proc.continuous_field_subtype.sub
        (Wi_Lp.starProjection.continuous.comp proc.continuous_field_subtype)).norm).pow 2
    exact proc.integrable_continuous_domain ⟨_, hcont⟩
  have hmono_int : ∫ x in proc.voronoiCell s i,
      ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure ≤
      ∫ x in proc.voronoiCell s i,
        ‖proc.field x - Wi_Lp.starProjection (proc.field x)‖ ^ 2 ∂proc.domainMeasure := by
    refine setIntegral_mono_on hint_pred.integrableOn hint_Wi.integrableOn
      (proc.measurableSet_voronoiCell s i) fun x _ ↦ ?_
    have hmin := Submodule.starProjection_minimal (U := proc.sampleSubspace s) (proc.field x)
    have hmem : Wi_Lp.starProjection (proc.field x) ∈ proc.sampleSubspace s :=
      hWi_le_Hn (Submodule.starProjection_apply_mem Wi_Lp (proc.field x))
    have hle_norm : ‖proc.field x - (proc.sampleSubspace s).starProjection (proc.field x)‖ ≤
        ‖proc.field x - Wi_Lp.starProjection (proc.field x)‖ := by
      rw [hmin]
      exact ciInf_le (f := fun y : proc.sampleSubspace s ↦ ‖proc.field x - (y : Lp ℝ 2 P)‖)
        ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨_, hmem⟩
    rw [proc.predictiveProcess_def]
    gcongr
  exact hmono_int.trans hWi_bound

/-- **Theorem 1** (`\label{main}`, `JRSSB.tex:94-111`, `390-429`): under the Voronoi regularity
condition (`VoronoiRegularity`), there exist constants $C_1, C_2 > 0$ independent of $n$ and $k$
and an index $N_0$ such that for all $n \ge N_0$ and $k \le n + 1$,
$$\frac{1}{n+1} \sum_{i = k}^{n} \lambda_{n+1, i}
  \le C_1 \sum_{i = k}^{n} \lambda_i + C_2 \left(\frac{1}{c(\delta_{\max}(n))} - 1\right).$$
-/
theorem eigenvalue_tail_decay_main {s : ∀ n : ℕ, Fin (n + 1) → proc.domain}
    (reg : proc.VoronoiRegularity s) :
    ∃ (C₁ C₂ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n ≥ N₀, ∀ k ≤ n + 1,
        (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ i : Fin (n + 1) with k ≤ i.1, proc.sampleEigenvalues (s n) i ≤
        C₁ * (∑ i ∈ Finset.Ico k (n + 1), proc.klEigenvalue i) +
          C₂ * (1 / proc.localCorrelation
            (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
              Metric.diam (proc.voronoiCell (s n) i)) - 1) := by
  let δmax : ℕ → ℝ := fun n ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
      Metric.diam (proc.voronoiCell (s n) i)
  have hδ_nn (n : ℕ) : 0 ≤ δmax n :=
    le_trans Metric.diam_nonneg
      (Finset.le_sup' (fun i : Fin (n + 1) ↦ Metric.diam (proc.voronoiCell (s n) i))
        (Finset.mem_univ ⟨0, Nat.succ_pos n⟩))
  have ht_within : Tendsto δmax atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨reg.tendsto_deltaMax, Filter.Eventually.of_forall hδ_nn⟩
  have hc_tendsto : Tendsto (fun n ↦ proc.localCorrelation (δmax n)) atTop (𝓝 1) :=
    proc.tendsto_localCorrelation_nhdsWithin_zero.comp ht_within
  have hev_half : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ proc.localCorrelation (δmax n) :=
    hc_tendsto.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)
  rw [Filter.eventually_atTop] at hev_half
  obtain ⟨N₀, hN₀⟩ := hev_half
  let volD : ℝ := volume.real proc.domain
  let trK : ℝ := ∫ x : proc.domain, proc.covKernel (x, x) ∂proc.domainMeasure
  have hvol_pos : 0 < volD := proc.volume_real_domain_pos
  have htrK_pos : 0 < trK := proc.diag_integral_pos
  refine ⟨4 * reg.gamma / volD, 12 * reg.gamma * trK / volD, N₀,
    div_pos (mul_pos (by norm_num) reg.gamma_pos) hvol_pos,
    div_pos (mul_pos (mul_pos (by norm_num) reg.gamma_pos) htrK_pos) hvol_pos, ?_⟩
  intro n hn k hk
  have hc_half : (1 / 2 : ℝ) ≤ proc.localCorrelation (δmax n) := hN₀ n hn
  have hc_pos : 0 < proc.localCorrelation (δmax n) := lt_of_lt_of_le (by norm_num) hc_half
  have hc_le_one : proc.localCorrelation (δmax n) ≤ 1 := proc.localCorrelation_le_one (hδ_nn n)
  have h1mc_le : 1 - proc.localCorrelation (δmax n) ≤
      1 / proc.localCorrelation (δmax n) - 1 := by
    have h1 : 1 - proc.localCorrelation (δmax n) =
        proc.localCorrelation (δmax n) * (1 / proc.localCorrelation (δmax n) - 1) := by
      field_simp
    have h2 : 0 ≤ 1 / proc.localCorrelation (δmax n) - 1 :=
      sub_nonneg.mpr ((one_le_div hc_pos).mpr hc_le_one)
    nlinarith
  have hrhs_nn : 0 ≤ (4 * reg.gamma / volD) * (∑ i ∈ Finset.Ico k (n + 1), proc.klEigenvalue i) +
      (12 * reg.gamma * trK / volD) * (1 / proc.localCorrelation (δmax n) - 1) := by
    refine add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) reg.gamma_pos.le)
        hvol_pos.le) (Finset.sum_nonneg fun i _ ↦ proc.klEigenvalue_nonneg i))
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) reg.gamma_pos.le)
        htrK_pos.le) hvol_pos.le) (sub_nonneg.mpr ((one_le_div hc_pos).mpr hc_le_one)))
  by_cases hk_rank : k ≤ Module.finrank ℝ (proc.sampleSubspace (s n))
  · obtain ⟨W, hfinW, _, hdimW, hoptB⟩ := proc.optimality_B_attained (s n) hk_rank
    have hoptC := proc.optimality_C_lower_bound hk (s n) W hdimW
    let W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype
    have hfin_W_Lp : FiniteDimensional ℝ W_Lp := inferInstance
    have hcell_sum :
        volD / (2 * ((n + 1 : ℕ) : ℝ) * reg.gamma) *
          ∑ i : Fin (n + 1), ‖proc.field (s n i) - W_Lp.starProjection (proc.field (s n i))‖ ^ 2 ≤
        2 * (∫ x : proc.domain, ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2
            ∂proc.domainMeasure) +
          2 * (1 - proc.localCorrelation (δmax n)) * trK := by
      rw [Finset.mul_sum]
      have hint_W : Integrable
          (fun x : proc.domain ↦ ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2)
          proc.domainMeasure := by
        have hcont : Continuous
            (fun x : proc.domain ↦ ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2) :=
          ((proc.continuous_field_subtype.sub
            (W_Lp.starProjection.continuous.comp proc.continuous_field_subtype)).norm).pow 2
        exact proc.integrable_continuous_domain ⟨_, hcont⟩
      have hint_K : Integrable (fun x : proc.domain ↦ proc.covKernel (x, x)) proc.domainMeasure :=
        proc.integrable_continuous_domain ⟨fun x ↦ proc.covKernel (x, x),
          proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩
      have hsplit_W := proc.sum_setIntegral_voronoiCell (Nat.succ_pos n) (reg.injective n) hint_W
      have hsplit_K := proc.sum_setIntegral_voronoiCell (Nat.succ_pos n) (reg.injective n) hint_K
      dsimp only [trK]
      rw [← hsplit_W, ← hsplit_K, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiam_i : ∀ x ∈ proc.voronoiCell (s n) i, dist x (s n i) ≤ δmax n := fun x hx ↦
        le_trans (Metric.dist_le_diam_of_mem (proc.isCompact_voronoiCell (s n) i).isBounded hx
          (proc.self_mem_voronoiCell (s n) i))
          (Finset.le_sup' (fun j : Fin (n + 1) ↦ Metric.diam (proc.voronoiCell (s n) j))
            (Finset.mem_univ i))
      have hlem1 := (proc.lemma1_local_projection_bounds (proc.measurableSet_voronoiCell (s n) i)
        (proc.self_mem_voronoiCell (s n) i) hdiam_i W).2
      have hvol_i := (proc.cell_volume_bounds reg n i).1
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hdenom_pos : 0 < 2 * ((n + 1 : ℕ) : ℝ) * reg.gamma :=
        mul_pos (mul_pos (by norm_num) hn_pos) reg.gamma_pos
      have hcoeff : volD / (2 * ((n + 1 : ℕ) : ℝ) * reg.gamma) ≤
          proc.localCorrelation (δmax n) * proc.domainMeasure.real (proc.voronoiCell (s n) i) := by
        rw [div_le_iff₀ hdenom_pos]
        nlinarith [reg.cell_volume_pos n i]
      calc volD / (2 * ((n + 1 : ℕ) : ℝ) * reg.gamma) *
            ‖proc.field (s n i) - W_Lp.starProjection (proc.field (s n i))‖ ^ 2
          ≤ proc.localCorrelation (δmax n) * proc.domainMeasure.real (proc.voronoiCell (s n) i) *
              ‖proc.field (s n i) - W_Lp.starProjection (proc.field (s n i))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ ≤ 2 * (∫ x in proc.voronoiCell (s n) i,
              ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2 ∂proc.domainMeasure) +
            2 * (1 - proc.localCorrelation (δmax n)) *
              (∫ x in proc.voronoiCell (s n) i, proc.covKernel (x, x) ∂proc.domainMeasure) := hlem1
    have hpred_le : ∑ i ∈ Finset.Ico k (n + 1), proc.predictiveKlEigenvalue (s n) i ≤
        ∑ i ∈ Finset.Ico k (n + 1), proc.klEigenvalue i :=
      Finset.sum_le_sum fun i _ ↦ proc.predictiveKlEigenvalue_le_klEigenvalue (s n) i
    have hpred_err := proc.predictive_error_integral_le (s n) (reg.injective n)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdenom_pos : 0 < 2 * ((n + 1 : ℕ) : ℝ) * reg.gamma :=
      mul_pos (mul_pos (by norm_num) hn_pos) reg.gamma_pos
    have hcombined :
        volD / (2 * ((n + 1 : ℕ) : ℝ) * reg.gamma) *
          ∑ i : Fin (n + 1) with k ≤ i.1, proc.sampleEigenvalues (s n) i ≤
        2 * (∑ i ∈ Finset.Ico k (n + 1), proc.klEigenvalue i) +
          6 * trK * (1 / proc.localCorrelation (δmax n) - 1) := by
      have h1 : volD / (2 * ((n + 1 : ℕ) : ℝ) * reg.gamma) *
          ∑ i : Fin (n + 1) with k ≤ i.1, proc.sampleEigenvalues (s n) i ≤
          volD / (2 * ((n + 1 : ℕ) : ℝ) * reg.gamma) *
            ∑ j : Fin (n + 1),
              ‖proc.field (s n j) - W_Lp.starProjection (proc.field (s n j))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hoptC (div_nonneg hvol_pos.le hdenom_pos.le)
      have h2 : (1 - proc.localCorrelation (δmax n)) * trK ≤
          (1 / proc.localCorrelation (δmax n) - 1) * trK :=
        mul_le_mul_of_nonneg_right h1mc_le htrK_pos.le
      dsimp only [W_Lp, trK, δmax] at h1 h2 hpred_err hcell_sum ⊢
      linarith
    have hscale : 0 < 2 * reg.gamma / volD :=
      div_pos (mul_pos (by norm_num) reg.gamma_pos) hvol_pos
    have hscaled := mul_le_mul_of_nonneg_left hcombined hscale.le
    have hlhs_eq : (2 * reg.gamma / volD) *
        (volD / (2 * ((n + 1 : ℕ) : ℝ) * reg.gamma) *
          ∑ i : Fin (n + 1) with k ≤ i.1, proc.sampleEigenvalues (s n) i) =
        (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ i : Fin (n + 1) with k ≤ i.1, proc.sampleEigenvalues (s n) i := by
      have hvol_ne : volD ≠ 0 := hvol_pos.ne'
      have hgam_ne : reg.gamma ≠ 0 := reg.gamma_pos.ne'
      have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    have hrhs_eq : (2 * reg.gamma / volD) *
        (2 * (∑ i ∈ Finset.Ico k (n + 1), proc.klEigenvalue i) +
          6 * trK * (1 / proc.localCorrelation (δmax n) - 1)) =
        (4 * reg.gamma / volD) * (∑ i ∈ Finset.Ico k (n + 1), proc.klEigenvalue i) +
          (12 * reg.gamma * trK / volD) * (1 / proc.localCorrelation (δmax n) - 1) := by
      ring
    linarith
  · push Not at hk_rank
    have hzero : ∑ i : Fin (n + 1) with k ≤ i.1, proc.sampleEigenvalues (s n) i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hki : k ≤ i.1 := (Finset.mem_filter.mp hi).2
      exact proc.sampleEigenvalues_eq_zero_of_finrank_le (s n) i (by omega)
    rw [hzero, mul_zero]
    exact hrhs_nn

/-! ### 5. Corollary 1: Asymptotic Ill-Conditioning of the Kernel Matrix -/

private lemma exists_top_kl_eigenfunction :
    ∃ φ : C(proc.domain, ℝ),
      0 < proc.klEigenvalue 0 ∧
      ∫ x : proc.domain, φ x ^ 2 ∂proc.domainMeasure = 1 ∧
      ∫ x : proc.domain,
          φ x * (∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure)
            ∂proc.domainMeasure = proc.klEigenvalue 0 := by
  classical
  have hlam0_pos : 0 < proc.klEigenvalue 0 := by
    by_contra hle
    push Not at hle
    have hlam0_zero : proc.klEigenvalue 0 = 0 := le_antisymm hle (proc.klEigenvalue_nonneg 0)
    have hall_zero : ∀ r : ℕ, proc.klEigenvalue r = 0 := fun r ↦
      le_antisymm ((proc.klEigenvalue_antitone (Nat.zero_le r)).trans hlam0_zero.le)
        (proc.klEigenvalue_nonneg r)
    have hsum_zero : ∑' r : ℕ, proc.klEigenvalue r = 0 := by simp [hall_zero]
    rw [proc.kl_trace_identity.2] at hsum_zero
    linarith [proc.diag_integral_pos]
  obtain ⟨s_eig, e, nu, _, hTe, hnu_nn, hnull, hadj_norm_sq⟩ := proc.exists_kl_eigensystem
  have hbdd : BddAbove (Set.range nu) := hnull.bddAbove_range_of_cofinite
  have hkl0_eq : proc.klEigenvalue 0 = TauCeti.decreasingRearrangement nu 0 :=
    proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn 0
  have hex_i₀ : ∃ i₀ : s_eig, nu i₀ = proc.klEigenvalue 0 := by
    by_contra hnone
    push Not at hnone
    have hle_all : ∀ i : s_eig, nu i ≤ proc.klEigenvalue 0 := by
      intro i
      by_contra hgt
      push Not at hgt
      have hcard := TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd
        (s := ({i} : Finset s_eig)) (n := 0) (fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj, ← hkl0_eq]
          exact hgt)
      simp at hcard
    have hlt_all : ∀ i : s_eig, nu i < proc.klEigenvalue 0 := fun i ↦
      lt_of_le_of_ne (hle_all i) (hnone i)
    have hfin_half : {i : s_eig | proc.klEigenvalue 0 / 2 < nu i}.Finite := by
      have hcomp : {i : s_eig | proc.klEigenvalue 0 / 2 < nu i}ᶜ ∈ cofinite := by
        have hev := (tendsto_order.mp hnull).2 (proc.klEigenvalue 0 / 2) (half_pos hlam0_pos)
        refine hev.mono fun i hi hmem ↦ ?_
        rw [Set.mem_ofPred_eq] at hmem
        linarith
      simpa using Filter.mem_cofinite.mp hcomp
    set S_half : Finset s_eig := hfin_half.toFinset
    let b : ℝ := if hne : S_half.Nonempty then
      max (proc.klEigenvalue 0 / 2) (S_half.sup' hne nu) else proc.klEigenvalue 0 / 2
    have hb_nn : 0 ≤ b := by
      dsimp only [b]
      split_ifs
      · exact le_max_of_le_left (half_pos hlam0_pos).le
      · exact (half_pos hlam0_pos).le
    have hb_lt : b < proc.klEigenvalue 0 := by
      dsimp only [b]
      split_ifs with hne
      · rw [max_lt_iff]
        refine ⟨half_lt_self hlam0_pos, ?_⟩
        rw [Finset.sup'_lt_iff]
        exact fun i _ ↦ hlt_all i
      · exact half_lt_self hlam0_pos
    have hle_b : ∀ i : s_eig, nu i ≤ b := by
      intro i
      by_cases hh : proc.klEigenvalue 0 / 2 < nu i
      · have hmem : i ∈ S_half := hfin_half.mem_toFinset.mpr hh
        have hne : S_half.Nonempty := ⟨i, hmem⟩
        dsimp only [b]
        rw [dite_eq_left hne]
        exact le_max_of_le_right (Finset.le_sup' nu hmem)
      · push Not at hh
        dsimp only [b]
        split_ifs
        · exact le_max_of_le_left hh
        · exact hh
    have hrearr_le := TauCeti.decreasingRearrangement_le_of_card_le hb_nn
      (by simp : (∅ : Finset s_eig).card ≤ 0) (fun i _ ↦ hle_b i)
    linarith [hkl0_eq]
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let u₀ : proc.processHilbertSpace := proc.analysisOp.adjoint (e i₀)
  let φ : C(proc.domain, ℝ) := (proc.klEigenvalue 0)⁻¹ • proc.analysisContMap u₀
  have hφ_ae : (e i₀ : Lp ℝ 2 proc.domainMeasure) =ᵐ[proc.domainMeasure] φ := by
    have hSu₀ : proc.analysisOp u₀ = proc.klEigenvalue 0 • (e i₀ : Lp ℝ 2 proc.domainMeasure) := by
      change (proc.analysisOp.comp proc.analysisOp.adjoint) (e i₀) = _
      rw [proc.analysisOp_comp_adjoint, hTe i₀, hi₀]
    have heq_Lp : (e i₀ : Lp ℝ 2 proc.domainMeasure) = φ.toLp 2 proc.domainMeasure ℝ := by
      have h1 : (proc.klEigenvalue 0)⁻¹ • proc.analysisOp u₀ =
          (e i₀ : Lp ℝ 2 proc.domainMeasure) := by
        rw [hSu₀, smul_smul, inv_mul_cancel₀ hlam0_pos.ne', one_smul]
      rw [← h1]
      refine Lp.ext ?_
      filter_upwards [(proc.analysisContMap u₀).coeFn_toLp (p := 2)
          (μ := proc.domainMeasure) (𝕜 := ℝ),
        φ.coeFn_toLp (p := 2) (μ := proc.domainMeasure) (𝕜 := ℝ),
        Lp.coeFn_smul (proc.klEigenvalue 0)⁻¹ (proc.analysisOp u₀)] with x hx1 hx2 hsmul
      rw [hsmul, Pi.smul_apply, hx2]
      change (proc.klEigenvalue 0)⁻¹ •
        ((proc.analysisContMap u₀).toLp 2 proc.domainMeasure ℝ x) = φ x
      rw [hx1]
      rfl
    rw [heq_Lp]
    exact φ.coeFn_toLp (p := 2) (μ := proc.domainMeasure) (𝕜 := ℝ)
  have hφ_norm_sq : ∫ x : proc.domain, φ x ^ 2 ∂proc.domainMeasure = 1 := by
    have hnorm1 : ‖(e i₀ : Lp ℝ 2 proc.domainMeasure)‖ ^ 2 = 1 := by
      rw [e.orthonormal.1 i₀, one_pow]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hnorm1
    have hint_eq : ∫ x : proc.domain,
        ⟪(e i₀ : Lp ℝ 2 proc.domainMeasure) x, (e i₀ : Lp ℝ 2 proc.domainMeasure) x⟫_ℝ
          ∂proc.domainMeasure = ∫ x : proc.domain, φ x ^ 2 ∂proc.domainMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    linarith
  have hφ_eig_pt (x : proc.domain) :
      ∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure =
        proc.klEigenvalue 0 * φ x := by
    have h1 := proc.inner_field_analysisOp_adjoint x (e i₀)
    have h2 : ∫ y : proc.domain, proc.covKernel (x, y) *
          (e i₀ : Lp ℝ 2 proc.domainMeasure) y ∂proc.domainMeasure =
        ∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae] with y hy
      rw [hy]
    rw [← h2, ← h1]
    dsimp only [φ, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, u₀]
    rw [proc.analysisContMap_apply, ← mul_assoc, mul_inv_cancel₀ hlam0_pos.ne', one_mul]
  have hφ_quad :
      ∫ x : proc.domain,
          φ x * (∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure)
            ∂proc.domainMeasure = proc.klEigenvalue 0 := by
    simp_rw [hφ_eig_pt]
    have heq : (fun x : proc.domain ↦ φ x * (proc.klEigenvalue 0 * φ x)) =
        fun x : proc.domain ↦ proc.klEigenvalue 0 * φ x ^ 2 := by
      ext x
      ring
    rw [heq, integral_const_mul, hφ_norm_sq, mul_one]
  exact ⟨φ, hlam0_pos, hφ_norm_sq, hφ_quad⟩

private lemma riemann_sum_sq_tendsto {s : ∀ n : ℕ, Fin (n + 1) → proc.domain}
    (reg : proc.VoronoiRegularity s) (φ : C(proc.domain, ℝ)) :
    Tendsto
      (fun n ↦ ∑ i : Fin (n + 1),
        proc.domainMeasure.real (proc.voronoiCell (s n) i) * φ (s n i) ^ 2)
      atTop (𝓝 (∫ x : proc.domain, φ x ^ 2 ∂proc.domainMeasure)) := by
  have hunif : UniformContinuous (fun x : proc.domain ↦ φ x ^ 2) :=
    CompactSpace.uniformContinuous_of_continuous (φ.continuous.pow 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let volD : ℝ := volume.real proc.domain
  have hvol_pos : 0 < volD := proc.volume_real_domain_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hunif (ε / (2 * volD))
    (div_pos hε (mul_pos (by norm_num) hvol_pos))
  have hev_δ : ∀ᶠ n in atTop,
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
        Metric.diam (proc.voronoiCell (s n) i)) < δ₀ :=
    (tendsto_order.mp reg.tendsto_deltaMax).2 δ₀ hδ₀_pos
  refine hev_δ.mono fun n hn ↦ ?_
  have hint_φ : Integrable (fun x : proc.domain ↦ φ x ^ 2) proc.domainMeasure :=
    proc.integrable_continuous_domain ⟨_, φ.continuous.pow 2⟩
  rw [← proc.sum_setIntegral_voronoiCell (Nat.succ_pos n) (reg.injective n) hint_φ,
    Real.dist_eq, ← Finset.sum_sub_distrib]
  have hterm (i : Fin (n + 1)) :
      proc.domainMeasure.real (proc.voronoiCell (s n) i) * φ (s n i) ^ 2 -
        ∫ x in proc.voronoiCell (s n) i, φ x ^ 2 ∂proc.domainMeasure =
      ∫ x in proc.voronoiCell (s n) i, (φ (s n i) ^ 2 - φ x ^ 2) ∂proc.domainMeasure := by
    rw [integral_sub (integrable_const _).integrableOn hint_φ.integrableOn, setIntegral_const,
      smul_eq_mul]
  simp_rw [hterm]
  calc |∑ i : Fin (n + 1),
          ∫ x in proc.voronoiCell (s n) i, (φ (s n i) ^ 2 - φ x ^ 2) ∂proc.domainMeasure|
      ≤ ∑ i : Fin (n + 1),
          |∫ x in proc.voronoiCell (s n) i, (φ (s n i) ^ 2 - φ x ^ 2) ∂proc.domainMeasure| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1),
          proc.domainMeasure.real (proc.voronoiCell (s n) i) * (ε / (2 * volD)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbound : ∀ x ∈ proc.voronoiCell (s n) i,
            ‖φ (s n i) ^ 2 - φ x ^ 2‖ ≤ ε / (2 * volD) := by
          intro x hx
          have hdist : dist (s n i) x < δ₀ := lt_of_le_of_lt
            (Metric.dist_le_diam_of_mem (proc.isCompact_voronoiCell (s n) i).isBounded
              (proc.self_mem_voronoiCell (s n) i) hx)
            (lt_of_le_of_lt
              (Finset.le_sup' (fun j : Fin (n + 1) ↦ Metric.diam (proc.voronoiCell (s n) j))
                (Finset.mem_univ i)) hn)
          simpa [Real.dist_eq] using (hδ₀ hdist).le
        have hnorm := norm_setIntegral_le_of_norm_le_const
          (measure_lt_top proc.domainMeasure _) hbound
        simpa [Real.norm_eq_abs, mul_comm] using hnorm
    _ = volD * (ε / (2 * volD)) := by
        rw [← Finset.sum_mul,
          proc.sum_domainMeasure_real_voronoiCell (Nat.succ_pos n) (reg.injective n)]
    _ < ε := by
        have h1 : volD * (ε / (2 * volD)) = ε / 2 := by field_simp
        linarith

private lemma riemann_double_sum_tendsto {s : ∀ n : ℕ, Fin (n + 1) → proc.domain}
    (reg : proc.VoronoiRegularity s) (φ : C(proc.domain, ℝ)) :
    Tendsto
      (fun n ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        proc.domainMeasure.real (proc.voronoiCell (s n) i) *
          proc.domainMeasure.real (proc.voronoiCell (s n) j) *
            φ (s n i) * φ (s n j) * proc.covKernel (s n i, s n j))
      atTop
      (𝓝 (∫ x : proc.domain,
        φ x * (∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure)
          ∂proc.domainMeasure)) := by
  let G : proc.domain × proc.domain → ℝ := fun p ↦ φ p.1 * φ p.2 * proc.covKernel p
  have hG_cont : Continuous G :=
    ((φ.continuous.comp continuous_fst).mul (φ.continuous.comp continuous_snd)).mul
      proc.covKernel.continuous
  have hunif : UniformContinuous G := CompactSpace.uniformContinuous_of_continuous hG_cont
  rw [Metric.tendsto_nhds]
  intro ε hε
  let volD : ℝ := volume.real proc.domain
  have hvol_pos : 0 < volD := proc.volume_real_domain_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hunif (ε / (2 * volD ^ 2))
    (div_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hvol_pos)))
  have hev_δ : ∀ᶠ n in atTop,
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
        Metric.diam (proc.voronoiCell (s n) i)) < δ₀ :=
    (tendsto_order.mp reg.tendsto_deltaMax).2 δ₀ hδ₀_pos
  refine hev_δ.mono fun n hn ↦ ?_
  have hint_outer : Integrable
      (fun x : proc.domain ↦
        φ x * (∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure))
      proc.domainMeasure := by
    have hcont_inner : Continuous
        (fun x : proc.domain ↦
          ∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure) :=
      MeasureTheory.continuous_of_dominated
        (bound := fun _ : proc.domain ↦ ‖proc.covKernel‖ * ‖φ‖)
        (fun x ↦ ((proc.covKernel.continuous.comp (continuous_const.prodMk continuous_id)).mul
          φ.continuous).aestronglyMeasurable)
        (fun x ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (proc.covKernel.norm_coe_le_norm (x, y)) (φ.norm_coe_le_norm y)
            (abs_nonneg _) (norm_nonneg _))
        (integrable_const _)
        (Filter.Eventually.of_forall fun y ↦
          (proc.covKernel.continuous.comp (continuous_id.prodMk continuous_const)).mul
            continuous_const)
    exact proc.integrable_continuous_domain ⟨_, φ.continuous.mul hcont_inner⟩
  rw [← proc.sum_setIntegral_voronoiCell (Nat.succ_pos n) (reg.injective n) hint_outer,
    Real.dist_eq, ← Finset.sum_sub_distrib]
  have houter_term (i : Fin (n + 1)) :
      (∑ j : Fin (n + 1),
        proc.domainMeasure.real (proc.voronoiCell (s n) i) *
          proc.domainMeasure.real (proc.voronoiCell (s n) j) *
            φ (s n i) * φ (s n j) * proc.covKernel (s n i, s n j)) -
        (∫ x in proc.voronoiCell (s n) i,
          φ x * (∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure)
            ∂proc.domainMeasure) =
      ∑ j : Fin (n + 1), ∫ x in proc.voronoiCell (s n) i,
        ∫ y in proc.voronoiCell (s n) j, (G (s n i, s n j) - G (x, y))
          ∂proc.domainMeasure ∂proc.domainMeasure := by
    have hsplit_inner (x : proc.domain) :
        φ x * (∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure) =
        ∑ j : Fin (n + 1), ∫ y in proc.voronoiCell (s n) j, G (x, y) ∂proc.domainMeasure := by
      have hint_y : Integrable (fun y : proc.domain ↦ G (x, y)) proc.domainMeasure :=
        proc.integrable_continuous_domain
          ⟨fun y ↦ G (x, y), hG_cont.comp (continuous_const.prodMk continuous_id)⟩
      have hpull :
          φ x * (∫ y : proc.domain, proc.covKernel (x, y) * φ y ∂proc.domainMeasure) =
          ∫ y : proc.domain, G (x, y) ∂proc.domainMeasure := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [G]
        ring
      rw [hpull, ← proc.sum_setIntegral_voronoiCell (Nat.succ_pos n) (reg.injective n) hint_y]
    simp_rw [hsplit_inner]
    have hint_j (j : Fin (n + 1)) : Integrable
        (fun x : proc.domain ↦ ∫ y in proc.voronoiCell (s n) j, G (x, y) ∂proc.domainMeasure)
        proc.domainMeasure := by
      have hcont_j : Continuous
          (fun x : proc.domain ↦ ∫ y in proc.voronoiCell (s n) j, G (x, y) ∂proc.domainMeasure) :=
        MeasureTheory.continuous_of_dominated
          (bound := fun _ : proc.domain ↦ ‖φ‖ * ‖φ‖ * ‖proc.covKernel‖)
          (fun x ↦ (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun x ↦ Filter.Eventually.of_forall fun y ↦ by
            dsimp only [G]
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (φ.norm_coe_le_norm x) (φ.norm_coe_le_norm y)
              (abs_nonneg _) (norm_nonneg _)) (proc.covKernel.norm_coe_le_norm (x, y))
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (integrable_const _)
          (Filter.Eventually.of_forall fun y ↦
            hG_cont.comp (continuous_id.prodMk continuous_const))
      exact proc.integrable_continuous_domain ⟨_, hcont_j⟩
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_j j).integrableOn,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_const_y :
        ∫ _ in proc.voronoiCell (s n) j, G (s n i, s n j) ∂proc.domainMeasure =
          proc.domainMeasure.real (proc.voronoiCell (s n) j) * G (s n i, s n j) := by
      rw [setIntegral_const, smul_eq_mul]
    have hint_xy :
        ∫ x in proc.voronoiCell (s n) i,
          ∫ y in proc.voronoiCell (s n) j, G (s n i, s n j)
            ∂proc.domainMeasure ∂proc.domainMeasure =
        proc.domainMeasure.real (proc.voronoiCell (s n) i) *
          proc.domainMeasure.real (proc.voronoiCell (s n) j) *
            φ (s n i) * φ (s n j) * proc.covKernel (s n i, s n j) := by
      simp_rw [hint_const_y]
      rw [setIntegral_const, smul_eq_mul]
      dsimp only [G]
      ring
    rw [← hint_xy, ← integral_sub (integrable_const _).integrableOn (hint_j j).integrableOn]
    refine setIntegral_congr_fun (proc.measurableSet_voronoiCell (s n) i) fun x _ ↦ ?_
    have hint_y : Integrable (fun y : proc.domain ↦ G (x, y)) proc.domainMeasure :=
      proc.integrable_continuous_domain
        ⟨fun y ↦ G (x, y), hG_cont.comp (continuous_const.prodMk continuous_id)⟩
    rw [← integral_sub (integrable_const _).integrableOn hint_y.integrableOn]
  simp_rw [houter_term]
  calc |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ∫ x in proc.voronoiCell (s n) i,
            ∫ y in proc.voronoiCell (s n) j, (G (s n i, s n j) - G (x, y))
              ∂proc.domainMeasure ∂proc.domainMeasure|
      ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          |∫ x in proc.voronoiCell (s n) i,
            ∫ y in proc.voronoiCell (s n) j, (G (s n i, s n j) - G (x, y))
              ∂proc.domainMeasure ∂proc.domainMeasure| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          proc.domainMeasure.real (proc.voronoiCell (s n) i) *
            (proc.domainMeasure.real (proc.voronoiCell (s n) j) * (ε / (2 * volD ^ 2))) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hbound_x : ∀ x ∈ proc.voronoiCell (s n) i,
            ‖∫ y in proc.voronoiCell (s n) j, (G (s n i, s n j) - G (x, y)) ∂proc.domainMeasure‖ ≤
              proc.domainMeasure.real (proc.voronoiCell (s n) j) * (ε / (2 * volD ^ 2)) := by
          intro x hx
          have hbound_y : ∀ y ∈ proc.voronoiCell (s n) j,
              ‖G (s n i, s n j) - G (x, y)‖ ≤ ε / (2 * volD ^ 2) := by
            intro y hy
            have hd1 : dist (s n i) x < δ₀ := lt_of_le_of_lt
              (Metric.dist_le_diam_of_mem (proc.isCompact_voronoiCell (s n) i).isBounded
                (proc.self_mem_voronoiCell (s n) i) hx)
              (lt_of_le_of_lt
                (Finset.le_sup' (fun k : Fin (n + 1) ↦ Metric.diam (proc.voronoiCell (s n) k))
                  (Finset.mem_univ i)) hn)
            have hd2 : dist (s n j) y < δ₀ := lt_of_le_of_lt
              (Metric.dist_le_diam_of_mem (proc.isCompact_voronoiCell (s n) j).isBounded
                (proc.self_mem_voronoiCell (s n) j) hy)
              (lt_of_le_of_lt
                (Finset.le_sup' (fun k : Fin (n + 1) ↦ Metric.diam (proc.voronoiCell (s n) k))
                  (Finset.mem_univ j)) hn)
            have hdist_prod : dist (s n i, s n j) (x, y) < δ₀ := by
              rw [Prod.dist_eq, max_lt_iff]
              exact ⟨hd1, hd2⟩
            simpa [Real.dist_eq] using (hδ₀ hdist_prod).le
          have hy_norm := norm_setIntegral_le_of_norm_le_const
            (measure_lt_top proc.domainMeasure _) hbound_y
          simpa [mul_comm] using hy_norm
        have hx_norm := norm_setIntegral_le_of_norm_le_const
          (measure_lt_top proc.domainMeasure _) hbound_x
        simpa [Real.norm_eq_abs, mul_comm, mul_left_comm, mul_assoc] using hx_norm
    _ = volD ^ 2 * (ε / (2 * volD ^ 2)) := by
        have hsum_v := proc.sum_domainMeasure_real_voronoiCell (Nat.succ_pos n) (reg.injective n)
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_v]
        ring
    _ < ε := by
        have h1 : volD ^ 2 * (ε / (2 * volD ^ 2)) = ε / 2 := by field_simp
        linarith

/-- **Corollary 1, Part I** (`\label{eqn:cond-number}`, `JRSSB.tex:115-122`, `447-486`):
the top continuous KL eigenvalue satisfies $\lambda_0 > 0$, and there exists $a > 0$ such that
$\lambda_{n+1, 0} / (n + 1) \ge a \lambda_0$ for all sufficiently large $n$. -/
theorem largest_eigenvalue_div_n_liminf_pos {s : ∀ n : ℕ, Fin (n + 1) → proc.domain}
    (reg : proc.VoronoiRegularity s) :
    0 < proc.klEigenvalue 0 ∧
      ∃ a > 0, ∀ᶠ n in atTop,
        a * proc.klEigenvalue 0 ≤ proc.sampleEigenvalues (s n) 0 / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨φ, hlam0_pos, hφ_norm, hφ_quad⟩ := proc.exists_top_kl_eigenfunction
  refine ⟨hlam0_pos, 1 / (4 * reg.gamma * volume.real proc.domain),
    div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) reg.gamma_pos) proc.volume_real_domain_pos),
    ?_⟩
  have hev1 : ∀ᶠ n in atTop,
      ∑ i : Fin (n + 1),
        proc.domainMeasure.real (proc.voronoiCell (s n) i) * φ (s n i) ^ 2 ≤ 2 := by
    have hlim := proc.riemann_sum_sq_tendsto reg φ
    rw [hφ_norm] at hlim
    exact hlim.eventually_le_const (by norm_num : (1 : ℝ) < 2)
  have hev2 : ∀ᶠ n in atTop,
      proc.klEigenvalue 0 / 2 ≤
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          proc.domainMeasure.real (proc.voronoiCell (s n) i) *
            proc.domainMeasure.real (proc.voronoiCell (s n) j) *
              φ (s n i) * φ (s n j) * proc.covKernel (s n i, s n j) := by
    have hlim := proc.riemann_double_sum_tendsto reg φ
    rw [hφ_quad] at hlim
    exact hlim.eventually_const_le (half_lt_self hlam0_pos)
  filter_upwards [hev1, hev2] with n hn1 hn2
  let w : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun i : Fin (n + 1) ↦
    proc.domainMeasure.real (proc.voronoiCell (s n) i) * φ (s n i)
  let b := proc.sampleEigenvectorBasis (s n)
  have hquad_eq :
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        proc.domainMeasure.real (proc.voronoiCell (s n) i) *
          proc.domainMeasure.real (proc.voronoiCell (s n) j) *
            φ (s n i) * φ (s n j) * proc.covKernel (s n i, s n j) =
      ⟪w, (proc.sampleCovMatrix (s n)).toEuclideanLin w⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    have hmv : ((proc.sampleCovMatrix (s n)).toEuclideanLin w).ofLp i =
        ∑ j : Fin (n + 1), proc.covKernel (s n i, s n j) *
          (proc.domainMeasure.real (proc.voronoiCell (s n) j) * φ (s n j)) := by
      change ((proc.sampleCovMatrix (s n)) *ᵥ w.ofLp) i = _
      simp [Matrix.mulVec, dotProduct, w]
    rw [hmv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    ring
  have hspec_bound :
      ⟪w, (proc.sampleCovMatrix (s n)).toEuclideanLin w⟫_ℝ ≤
        proc.sampleEigenvalues (s n) 0 * ‖w‖ ^ 2 := by
    have hexp := b.sum_repr w
    have hinner_exp :
        ⟪w, (proc.sampleCovMatrix (s n)).toEuclideanLin w⟫_ℝ =
          ∑ r : Fin (n + 1), proc.sampleEigenvalues (s n) r * ⟪b r, w⟫_ℝ ^ 2 := by
      nth_rw 1 [← hexp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      nth_rw 2 [← hexp]
      rw [map_sum, inner_smul_left, inner_sum, conj_trivial]
      have hev_j (j : Fin (n + 1)) :
          (proc.sampleCovMatrix (s n)).toEuclideanLin ((b.repr w).ofLp j • b j) =
            ((b.repr w).ofLp j * proc.sampleEigenvalues (s n) j) • b j := by
        dsimp only [b]
        rw [map_smul, ← proc.sampleEigenvector_def (s n) j,
          proc.toEuclideanLin_sampleCovMatrix_eigenvector (s n) j, smul_smul]
      simp_rw [hev_j, inner_smul_right]
      rw [Finset.sum_eq_single r]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow, mul_one, b.repr_apply_apply]
        ring
      · intro j _ hjr
        rw [b.orthonormal.2 hjr.symm, mul_zero]
      · intro hr_not
        exact (hr_not (Finset.mem_univ r)).elim
    have hparseval : ∑ r : Fin (n + 1), ⟪b r, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
      have hp := b.toHilbertBasis.tsum_inner_mul_inner w w
      rw [tsum_fintype, real_inner_self_eq_norm_sq] at hp
      rw [← hp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [OrthonormalBasis.coe_toHilbertBasis, real_inner_comm w (b r), sq]
    rw [hinner_exp, ← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (proc.sampleEigenvalues_antitone (s n) (Fin.zero_le r)) (sq_nonneg _)
  have hw_norm_sq : ‖w‖ ^ 2 = ∑ i : Fin (n + 1),
      (proc.domainMeasure.real (proc.voronoiCell (s n) i)) ^ 2 * φ (s n i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    dsimp only [w]
    ring
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hw_le : ‖w‖ ^ 2 ≤ 2 * reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ) := by
    rw [hw_norm_sq]
    have hsum_le : ∑ i : Fin (n + 1),
        (proc.domainMeasure.real (proc.voronoiCell (s n) i)) ^ 2 * φ (s n i) ^ 2 ≤
        (reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ)) *
          ∑ i : Fin (n + 1),
            proc.domainMeasure.real (proc.voronoiCell (s n) i) * φ (s n i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hvol_upper := (proc.cell_volume_bounds reg n i).2
      have hcell_nn : 0 ≤ proc.domainMeasure.real (proc.voronoiCell (s n) i) :=
        (reg.cell_volume_pos n i).le
      have hcell_le : proc.domainMeasure.real (proc.voronoiCell (s n) i) ≤
          reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ) :=
        (le_div_iff₀' hn_pos).mpr hvol_upper
      calc (proc.domainMeasure.real (proc.voronoiCell (s n) i)) ^ 2 * φ (s n i) ^ 2
          = proc.domainMeasure.real (proc.voronoiCell (s n) i) *
              (proc.domainMeasure.real (proc.voronoiCell (s n) i) * φ (s n i) ^ 2) := by ring
        _ ≤ (reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ)) *
              (proc.domainMeasure.real (proc.voronoiCell (s n) i) * φ (s n i) ^ 2) :=
            mul_le_mul_of_nonneg_right hcell_le (mul_nonneg hcell_nn (sq_nonneg _))
    have hcoeff_nn : 0 ≤ reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg reg.gamma_pos.le proc.volume_real_domain_pos.le) hn_pos.le
    calc ∑ i : Fin (n + 1),
          (proc.domainMeasure.real (proc.voronoiCell (s n) i)) ^ 2 * φ (s n i) ^ 2
        ≤ (reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ)) * 2 :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hn1 hcoeff_nn)
      _ = 2 * reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ) := by ring
  have hmain_ineq : proc.klEigenvalue 0 / 2 ≤
      proc.sampleEigenvalues (s n) 0 *
        (2 * reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ)) := by
    have heig0_nn : 0 ≤ proc.sampleEigenvalues (s n) 0 := proc.sampleEigenvalues_nonneg (s n) 0
    calc proc.klEigenvalue 0 / 2
        ≤ ⟪w, (proc.sampleCovMatrix (s n)).toEuclideanLin w⟫_ℝ := hquad_eq ▸ hn2
      _ ≤ proc.sampleEigenvalues (s n) 0 * ‖w‖ ^ 2 := hspec_bound
      _ ≤ proc.sampleEigenvalues (s n) 0 *
            (2 * reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hw_le heig0_nn
  rw [le_div_iff₀ hn_pos]
  have hvol_pos : 0 < volume.real proc.domain := proc.volume_real_domain_pos
  have hgam_pos : 0 < reg.gamma := reg.gamma_pos
  have hmul : (1 / (4 * reg.gamma * volume.real proc.domain)) * proc.klEigenvalue 0 *
      ((n + 1 : ℕ) : ℝ) ≤ proc.sampleEigenvalues (s n) 0 := by
    have h1 : (2 * ((n + 1 : ℕ) : ℝ)) * (proc.klEigenvalue 0 / 2) ≤
        (2 * ((n + 1 : ℕ) : ℝ)) *
          (proc.sampleEigenvalues (s n) 0 *
            (2 * reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hmain_ineq (by positivity)
    have h2 : 0 < 4 * reg.gamma * volume.real proc.domain := by positivity
    have h3 : (4 * reg.gamma * volume.real proc.domain) *
        ((1 / (4 * reg.gamma * volume.real proc.domain)) * proc.klEigenvalue 0 *
          ((n + 1 : ℕ) : ℝ)) ≤
        (4 * reg.gamma * volume.real proc.domain) * proc.sampleEigenvalues (s n) 0 := by
      have hid1 : (4 * reg.gamma * volume.real proc.domain) *
          ((1 / (4 * reg.gamma * volume.real proc.domain)) * proc.klEigenvalue 0 *
            ((n + 1 : ℕ) : ℝ)) =
          (2 * ((n + 1 : ℕ) : ℝ)) * (proc.klEigenvalue 0 / 2) := by
        have hgam_ne : reg.gamma ≠ 0 := hgam_pos.ne'
        have hvol_ne : volume.real proc.domain ≠ 0 := hvol_pos.ne'
        field_simp
      have hid2 : (4 * reg.gamma * volume.real proc.domain) * proc.sampleEigenvalues (s n) 0 =
          (2 * ((n + 1 : ℕ) : ℝ)) *
            (proc.sampleEigenvalues (s n) 0 *
              (2 * reg.gamma * volume.real proc.domain / ((n + 1 : ℕ) : ℝ))) := by
        have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring
      rw [hid1, hid2]
      exact h1
    exact le_of_mul_le_mul_left h3 h2
  exact hmul

/-- **Corollary 1, Part II** (`\label{eqn:cond-number}`, `JRSSB.tex:118-121`, `447`):
for any index sequence $i_n < n + 1$ with $i_n \to \infty$, $\lambda_{n+1, i_n} / (n + 1) \to 0$. -/
theorem ith_eigenvalue_div_n_tendsto_zero {s : ∀ n : ℕ, Fin (n + 1) → proc.domain}
    (reg : proc.VoronoiRegularity s) {idx : ℕ → ℕ} (hidx_lt : ∀ n, idx n < n + 1)
    (hidx_top : Tendsto idx atTop atTop) :
    Tendsto (fun n ↦ proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C₁, C₂, N₀, hC₁, hC₂, hmain⟩ := proc.eigenvalue_tail_decay_main reg
  let δmax : ℕ → ℝ := fun n ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
      Metric.diam (proc.voronoiCell (s n) i)
  have hδ_nn (n : ℕ) : 0 ≤ δmax n :=
    le_trans Metric.diam_nonneg
      (Finset.le_sup' (fun i : Fin (n + 1) ↦ Metric.diam (proc.voronoiCell (s n) i))
        (Finset.mem_univ ⟨0, Nat.succ_pos n⟩))
  have hc_tendsto : Tendsto (fun n ↦ proc.localCorrelation (δmax n)) atTop (𝓝 1) :=
    proc.tendsto_localCorrelation_nhdsWithin_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨reg.tendsto_deltaMax, Filter.Eventually.of_forall hδ_nn⟩)
  have hcorr_tendsto :
      Tendsto (fun n ↦ C₂ * (1 / proc.localCorrelation (δmax n) - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 1 / proc.localCorrelation (δmax n) - 1) atTop (𝓝 (1 / 1 - 1)) :=
      (tendsto_const_nhds.div hc_tendsto one_ne_zero).sub tendsto_const_nhds
    simpa using tendsto_const_nhds.mul h1
  have htail_tendsto : Tendsto (fun k : ℕ ↦ ∑' r : ℕ, proc.klEigenvalue (r + k)) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ∑' r : ℕ, proc.klEigenvalue (r + k)) =
        fun k : ℕ ↦
          (∑' r : ℕ, proc.klEigenvalue r) - ∑ r ∈ Finset.range k, proc.klEigenvalue r := by
      ext k
      have hsplit := proc.summable_klEigenvalue.sum_add_tsum_nat_add k
      linarith
    rw [heq]
    have hsum_tendsto := proc.summable_klEigenvalue.hasSum.tendsto_sum_nat
    simpa using (tendsto_const_nhds (x := ∑' r : ℕ, proc.klEigenvalue r)).sub hsum_tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htail_tendsto).2 (ε / (2 * C₁))
      (div_pos hε (mul_pos (by norm_num) hC₁)))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hcorr_tendsto).2 (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hidx_top.eventually_ge_atTop K)
  refine Filter.eventually_atTop.mpr ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_of_max_le_left hn
  have hn_N₁ : N₁ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn_N₂ : N₂ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hK_idx : K ≤ idx n := hN₂ n hn_N₂
  have hidx_n : idx n < n + 1 := hidx_lt n
  have hle_sum : proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ ≤
      ∑ i : Fin (n + 1) with K ≤ i.1, proc.sampleEigenvalues (s n) i :=
    Finset.single_le_sum (fun i _ ↦ proc.sampleEigenvalues_nonneg (s n) i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_idx⟩)
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hdiv_le : proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ) ≤
      (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (n + 1) with K ≤ i.1, proc.sampleEigenvalues (s n) i := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hle_sum hn_pos.le
  have hIco_le : ∑ i ∈ Finset.Ico K (n + 1), proc.klEigenvalue i ≤
      ∑' r : ℕ, proc.klEigenvalue (r + K) := by
    have hsplit := proc.summable_klEigenvalue.sum_add_tsum_nat_add K
    have hsplit2 := proc.summable_klEigenvalue.sum_add_tsum_nat_add (n + 1)
    have hrange : ∑ i ∈ Finset.range (n + 1), proc.klEigenvalue i =
        (∑ i ∈ Finset.range K, proc.klEigenvalue i) +
          ∑ i ∈ Finset.Ico K (n + 1), proc.klEigenvalue i :=
      (Finset.sum_range_add_sum_Ico _ (by omega : K ≤ n + 1)).symm
    have htsum_nn : 0 ≤ ∑' r : ℕ, proc.klEigenvalue (r + (n + 1)) :=
      tsum_nonneg fun r ↦ proc.klEigenvalue_nonneg _
    linarith
  have hterm1 : C₁ * (∑ i ∈ Finset.Ico K (n + 1), proc.klEigenvalue i) < ε / 2 := by
    have h1 : C₁ * (∑ i ∈ Finset.Ico K (n + 1), proc.klEigenvalue i) ≤
        C₁ * ∑' r : ℕ, proc.klEigenvalue (r + K) :=
      mul_le_mul_of_nonneg_left hIco_le hC₁.le
    have h2 : C₁ * ∑' r : ℕ, proc.klEigenvalue (r + K) < C₁ * (ε / (2 * C₁)) :=
      mul_lt_mul_of_pos_left (hK K le_rfl) hC₁
    have h3 : C₁ * (ε / (2 * C₁)) = ε / 2 := by field_simp
    linarith
  have hterm2 : C₂ * (1 / proc.localCorrelation (δmax n) - 1) < ε / 2 := hN₁ n hn_N₁
  have hbound := hmain n hn_N₀ K (by omega : K ≤ n + 1)
  have hnonneg : 0 ≤ proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ) :=
    div_nonneg (proc.sampleEigenvalues_nonneg (s n) _) hn_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  dsimp only [δmax] at hterm2
  linarith

/-- **Corollary 1, Part III** (`\label{eqn:cond-number}`, `JRSSB.tex:117-122`, `447-486`):
under `VoronoiRegularity`, for any index sequence $i_n < n + 1$ with $i_n \to \infty$ and
$\lambda_{n+1, i_n} > 0$, the ratio $\lambda_{n+1, 0} / \lambda_{n+1, i_n} \to \infty$, proving
asymptotic ill-conditioning of the sample covariance matrix $V_{n+1}$. -/
theorem condition_number_tendsto_atTop {s : ∀ n : ℕ, Fin (n + 1) → proc.domain}
    (reg : proc.VoronoiRegularity s) {idx : ℕ → ℕ} (hidx_lt : ∀ n, idx n < n + 1)
    (hidx_top : Tendsto idx atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩) :
    Tendsto
      (fun n ↦ proc.sampleEigenvalues (s n) 0 / proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩)
      atTop atTop := by
  obtain ⟨hlam0_pos, a, ha_pos, htop_ge⟩ := proc.largest_eigenvalue_div_n_liminf_pos reg
  have hbot_tendsto := proc.ith_eigenvalue_div_n_tendsto_zero reg hidx_lt hidx_top
  let c₀ : ℝ := a * proc.klEigenvalue 0
  have hc₀_pos : 0 < c₀ := mul_pos ha_pos hlam0_pos
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hev_small : ∀ᶠ n in atTop,
      proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ) < c₀ / M :=
    (tendsto_order.mp hbot_tendsto).2 (c₀ / M) (div_pos hc₀_pos hM_pos)
  filter_upwards [htop_ge, hpos, hev_small] with n hn_top heig_pos hn_small
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hdenom_pos : 0 < proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ) :=
    div_pos heig_pos hn_pos
  have hdiv_eq :
      proc.sampleEigenvalues (s n) 0 / proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ =
      (proc.sampleEigenvalues (s n) 0 / ((n + 1 : ℕ) : ℝ)) /
        (proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ)) := by
    field_simp
  rw [hdiv_eq]
  have h1 : M ≤ c₀ / (proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ)) := by
    rw [le_div_iff₀ hdenom_pos]
    have h2 := (lt_div_iff₀ hM_pos).mp hn_small
    nlinarith
  have h2 : c₀ / (proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ)) ≤
      (proc.sampleEigenvalues (s n) 0 / ((n + 1 : ℕ) : ℝ)) /
        (proc.sampleEigenvalues (s n) ⟨idx n, hidx_lt n⟩ / ((n + 1 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hn_top hdenom_pos.le
  exact (le_max_left B 1).trans (h1.trans h2)

end CenteredSpatialProcess

end Papers.arxiv_2311_03201
