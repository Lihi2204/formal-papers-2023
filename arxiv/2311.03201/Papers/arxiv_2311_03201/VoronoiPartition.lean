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
public import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Local Correlation, Appendix Lemma 1, and Voronoi Partition Regularity

This module formalizes the local correlation analysis, Appendix Lemma 1, and Voronoi partition
regularity condition from `arXiv:2311.03201v1` (`JRSSB.tex`,
Section 2 and Appendix; Theorem 1 and Corollary 1 are proved in `VoronoiDecay`):

1. **Local correlation function (`localCorrelation`)**: defines
   $c(\delta) = \inf\{(K(x_1, x_2)/K(x_2, x_2))^2 : \|x_1 - x_2\| \le \delta, x_1, x_2 \in D\}$,
   establishes $0 \le c(\delta) \le 1$, and proves $c(\delta) \to 1$ as $\delta \to 0^+$ from the
   uniform continuity of $K$ on the compact domain $D \times D$.
2. **Local projection error comparison (`lemma1_local_projection_bounds`)**: proves Appendix
   Lemma 1 (`\label{Lemma1}`), comparing the integrated projection error
   $\int_{\Omega_0} E\|Y(s) - \Pi[Y(s) \mid W]\|^2\,ds$ over a cell $\Omega_0 \ni s_0$ of radius
   $\le \delta$ to $c(\delta)|\Omega_0| E\|Y(s_0) - \Pi[Y(s_0) \mid W]\|^2$.
3. **Voronoi tessellation and regularity (`voronoiCell`, `VoronoiRegularity`)**: defines the
   closed Voronoi cells $D_{n,i} = \{x \in D : \|x - s_i\| = \min_j \|x - s_j\|\}$, proves their
   compactness, measurability, pairwise almost-everywhere disjointness via hyperplane Lebesgue
   nullity, and formalizes the quasi-uniformity condition (`\label{D-condition}`).

## Main declarations

* `CenteredSpatialProcess.localCorrelation`, `CenteredSpatialProcess.localCorrelation_nonneg`,
  `CenteredSpatialProcess.localCorrelation_le_one`,
  `CenteredSpatialProcess.tendsto_localCorrelation_nhdsWithin_zero`: local correlation function
  $c(\delta)$ and its limit at $0^+$.
* `CenteredSpatialProcess.lemma1_local_projection_bounds`: Appendix Lemma 1.
* `CenteredSpatialProcess.voronoiCell`, `CenteredSpatialProcess.VoronoiRegularity`,
  `CenteredSpatialProcess.cell_volume_bounds`: Voronoi partition and quasi-uniform sampling.

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 2, Equation (`\label{D-condition}`): `voronoiCell`, `VoronoiRegularity`,
  `cell_volume_bounds`.
* Appendix, Lemma 1 (`\label{Lemma1}`): `lemma1_local_projection_bounds`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Function

namespace Papers.arxiv_2311_03201

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  have hnn : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  linarith

private lemma starProjection_sub_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] (v : E) :
    ‖v - U.starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have horth : ⟪v - U.starProjection v, U.starProjection v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := U) v)
      (Submodule.le_orthogonal_orthogonal (K := U) (U.starProjection_apply_mem v))
  have hadd := norm_add_sq_real (v - U.starProjection v) (U.starProjection v)
  rw [sub_add_cancel, horth] at hadd
  nlinarith [sq_nonneg ‖U.starProjection v‖]

private lemma localCorrelation_pointwise_algebra {a b r c t x_sq : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (hcr : c ≤ r) (hcba : c * a ^ 2 ≤ r * b ^ 2) (hrb : r * b ≤ a)
    (hx_a : x_sq ≤ a) (hx_rt : (1 / 2 : ℝ) * x_sq ≤ r * t + (a - r * b)) :
    (1 / 2 : ℝ) * x_sq - (1 - c) * a ≤ c * t := by
  have hca_le_rb : c * a ≤ r * b := by
    by_cases hba : b ≤ a
    · have h1 : c * a ^ 2 ≤ (r * b) * a := by
        calc c * a ^ 2 ≤ r * b ^ 2 := hcba
          _ = (r * b) * b := by ring
          _ ≤ (r * b) * a := mul_le_mul_of_nonneg_left hba (mul_nonneg hr hb.le)
      nlinarith
    · push Not at hba
      have h1 : c * a ≤ r * a := mul_le_mul_of_nonneg_right hcr ha.le
      have h2 : r * a ≤ r * b := mul_le_mul_of_nonneg_left hba.le hr
      linarith
  by_cases hbranch : r * t ≤ c * t + (r * b - c * a)
  · linarith
  · push Not at hbranch
    by_cases hc_half : c ≤ 1 / 2
    · have h1 : (1 / 2 : ℝ) * x_sq - (1 - c) * a ≤ (c - 1 / 2) * a := by linarith
      have h2 : (c - 1 / 2) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      have h3 : 0 ≤ c * t := mul_nonneg hc0 ht0
      linarith
    · push Not at hc_half
      by_cases hrc_eq : r = c
      · subst hrc_eq
        nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb]
      · have hrc_pos : 0 < r - c := sub_pos.mpr (lt_of_le_of_ne hcr (Ne.symm hrc_eq))
        have hcr_le_one : c * r ≤ 1 := by
          have hpos_r : 0 < r :=
            lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_trans hc_half.le hcr)
          have hb_le : b ≤ a / r := (le_div_iff₀ hpos_r).mpr (by linarith)
          have h1 : c * a ^ 2 ≤ r * (a / r) ^ 2 := by
            calc c * a ^ 2 ≤ r * b ^ 2 := hcba
              _ ≤ r * (a / r) ^ 2 := by gcongr
          have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
          have h2 : c * a ^ 2 ≤ (1 / r) * a ^ 2 := by
            have hr_eq : r * (a / r) ^ 2 = (1 / r) * a ^ 2 := by field_simp
            linarith
          have hc_le_inv : c ≤ 1 / r := le_of_mul_le_mul_right h2 ha2
          exact (le_div_iff₀ hpos_r).mp hc_le_inv
        set u : ℝ := Real.sqrt c
        set v : ℝ := Real.sqrt r
        have hu_nn : 0 ≤ u := Real.sqrt_nonneg c
        have hv_nn : 0 ≤ v := Real.sqrt_nonneg r
        have hu_sq : u ^ 2 = c := Real.sq_sqrt hc0
        have hv_sq : v ^ 2 = r := Real.sq_sqrt hr
        have huv_le : u ≤ v := Real.sqrt_le_sqrt hcr
        have hu_le_one : u ≤ 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hc1
        have huv_prod_le : u * v ≤ 1 := by
          rw [← Real.sqrt_mul hc0 r, ← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hcr_le_one
        have hpoly : 0 ≤ 2 * u ^ 3 * v + v ^ 2 - 2 * u ^ 2 * v ^ 2 - u ^ 2 := by
          have hid : 2 * u ^ 3 * v + v ^ 2 - 2 * u ^ 2 * v ^ 2 - u ^ 2 =
              (v - u) * (v * (1 - u ^ 2) + u * (1 - u * v)) := by ring
          rw [hid]
          exact mul_nonneg (sub_nonneg.mpr huv_le)
            (add_nonneg (mul_nonneg hv_nn (sub_nonneg.mpr (by nlinarith)))
              (mul_nonneg hu_nn (sub_nonneg.mpr huv_prod_le)))
        have hb_ge : a * (u / v) ≤ b := by
          have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
          rw [← mul_div_assoc, div_le_iff₀ hv_pos]
          have hsq_le : (a * u) ^ 2 ≤ (b * v) ^ 2 := by
            calc (a * u) ^ 2 = u ^ 2 * a ^ 2 := by ring
              _ = c * a ^ 2 := by rw [hu_sq]
              _ ≤ r * b ^ 2 := hcba
              _ = (b * v) ^ 2 := by rw [← hv_sq]; ring
          nlinarith [mul_nonneg ha.le hu_nn, mul_nonneg hb.le hv_nn]
        have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
        have hcrb : c * r * b + (1 / 2 : ℝ) * r * a ≥ c * r * a + (1 / 2 : ℝ) * c * a := by
          have h1 : c * r * (a * (u / v)) ≤ c * r * b :=
            mul_le_mul_of_nonneg_left hb_ge (mul_nonneg hc0 hr)
          have h2 : c * r * (a * (u / v)) = a * (u ^ 3 * v) := by
            rw [← hu_sq, ← hv_sq]
            field_simp
          have h3 : (1 / 2 : ℝ) * r * a - c * r * a - (1 / 2 : ℝ) * c * a =
              a * ((1 / 2 : ℝ) * v ^ 2 - u ^ 2 * v ^ 2 - (1 / 2 : ℝ) * u ^ 2) := by
            rw [← hu_sq, ← hv_sq]
            ring
          nlinarith
        have hct_ge : (c - 1 / 2) * a ≤ c * t := by
          have hmul : (r - c) * ((c - 1 / 2) * a) ≤ (r - c) * (c * t) := by
            have h1 : (r - c) * (c * t) ≥ c * (r * b - c * a) := by nlinarith
            have h2 : c * (r * b - c * a) - (r - c) * ((c - 1 / 2) * a) =
                c * r * b + (1 / 2 : ℝ) * r * a - c * r * a - (1 / 2 : ℝ) * c * a := by ring
            linarith
          exact le_of_mul_le_mul_left hmul hrc_pos
        linarith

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

/-! ### 1. Local Correlation Function -/

/-- The local correlation function $c(\delta) = \inf\{(K(x_1, x_2)/K(x_2, x_2))^2 :
\|x_1 - x_2\| \le \delta, x_1, x_2 \in D\}$ (Equations (9) and (18) of `arXiv:2311.03201v1`). -/
noncomputable def localCorrelation (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x₁ x₂ : proc.domain, dist x₁ x₂ ≤ δ ∧
    r = (proc.covKernel (x₁, x₂) / proc.covKernel (x₂, x₂)) ^ 2}

/-- Unfolding equation for `CenteredSpatialProcess.localCorrelation`. -/
theorem localCorrelation_def (δ : ℝ) :
    proc.localCorrelation δ =
      sInf {r : ℝ | ∃ x₁ x₂ : proc.domain, dist x₁ x₂ ≤ δ ∧
        r = (proc.covKernel (x₁, x₂) / proc.covKernel (x₂, x₂)) ^ 2} := rfl

/-- Nonnegativity $c(\delta) \ge 0$. -/
theorem localCorrelation_nonneg (δ : ℝ) : 0 ≤ proc.localCorrelation δ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ sq_nonneg _

/-- Upper bound $c(\delta) \le 1$ for every $\delta \ge 0$. -/
theorem localCorrelation_le_one {δ : ℝ} (hδ : 0 ≤ δ) : proc.localCorrelation δ ≤ 1 := by
  let x₀ : proc.domain := Classical.arbitrary proc.domain
  have hbdd : BddBelow {r : ℝ | ∃ x₁ x₂ : proc.domain, dist x₁ x₂ ≤ δ ∧
      r = (proc.covKernel (x₁, x₂) / proc.covKernel (x₂, x₂)) ^ 2} :=
    ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
  refine csInf_le hbdd ⟨x₀, x₀, by simpa [dist_self] using hδ, ?_⟩
  rw [div_self (proc.diag_pos x₀).ne', one_pow]

/-- Lower bound $c(\delta) \le (K(x_1, x_2) / K(x_2, x_2))^2$ whenever
$\|x_1 - x_2\| \le \delta$. -/
theorem localCorrelation_le_sq_div {δ : ℝ} {x₁ x₂ : proc.domain} (hdist : dist x₁ x₂ ≤ δ) :
    proc.localCorrelation δ ≤ (proc.covKernel (x₁, x₂) / proc.covKernel (x₂, x₂)) ^ 2 :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨x₁, x₂, hdist, rfl⟩

/-- Continuity at $0^+$: $\lim_{\delta \to 0^+} c(\delta) = 1$ (`JRSSB.tex:343`). -/
theorem tendsto_localCorrelation_nhdsWithin_zero :
    Tendsto proc.localCorrelation (𝓝[≥] 0) (𝓝 1) := by
  obtain ⟨m, hm_pos, hm_le⟩ := proc.exists_diag_min
  have hunif : UniformContinuous proc.covKernel :=
    CompactSpace.uniformContinuous_of_continuous proc.covKernel.continuous
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := min (m / 2) (m * ε / 4)
  have hη_pos : 0 < η := lt_min (half_pos hm_pos) (div_pos (mul_pos hm_pos hε) (by norm_num))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hunif η hη_pos
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_nn hδ_lt ↦ ?_⟩
  rw [Set.mem_Ici] at hδ_nn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ_nn] at hδ_lt
  have hc_le : proc.localCorrelation δ ≤ 1 := proc.localCorrelation_le_one hδ_nn
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hc_le), neg_sub]
  let x₀ : proc.domain := Classical.arbitrary proc.domain
  have hne : {r : ℝ | ∃ x₁ x₂ : proc.domain, dist x₁ x₂ ≤ δ ∧
      r = (proc.covKernel (x₁, x₂) / proc.covKernel (x₂, x₂)) ^ 2}.Nonempty :=
    ⟨1, x₀, x₀, by simpa [dist_self] using hδ_nn,
      by rw [div_self (proc.diag_pos x₀).ne', one_pow]⟩
  have hlow : 1 - ε / 2 ≤ proc.localCorrelation δ := by
    refine le_csInf hne ?_
    rintro r ⟨x₁, x₂, hdist, rfl⟩
    have hp_dist : dist (x₁, x₂) (x₂, x₂) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_le_of_lt hdist hδ_lt
    have hk_diff : |proc.covKernel (x₁, x₂) - proc.covKernel (x₂, x₂)| < η := by
      simpa [Real.dist_eq] using hδ₀ hp_dist
    have hx₂_pos : 0 < proc.covKernel (x₂, x₂) := proc.diag_pos x₂
    have hm_x₂ : m ≤ proc.covKernel (x₂, x₂) := hm_le x₂
    have hη_le1 : η ≤ m / 2 := min_le_left _ _
    have hη_le2 : η ≤ m * ε / 4 := min_le_right _ _
    have hdiff_lower : -(m * ε / 4) ≤ proc.covKernel (x₁, x₂) - proc.covKernel (x₂, x₂) := by
      linarith [(abs_lt.mp hk_diff).1]
    have hdiff_half : -(m / 2) ≤ proc.covKernel (x₁, x₂) - proc.covKernel (x₂, x₂) := by
      linarith [(abs_lt.mp hk_diff).1]
    have hnum_pos : 0 ≤ proc.covKernel (x₁, x₂) := by linarith
    by_cases hε4 : 4 ≤ ε
    · have h1 : 1 - ε / 2 ≤ 0 := by linarith
      exact h1.trans (sq_nonneg _)
    · push Not at hε4
      have hq_ge : 1 - ε / 4 ≤ proc.covKernel (x₁, x₂) / proc.covKernel (x₂, x₂) := by
        rw [le_div_iff₀ hx₂_pos]
        have h1 : (1 - ε / 4) * proc.covKernel (x₂, x₂) =
            proc.covKernel (x₂, x₂) - (ε / 4) * proc.covKernel (x₂, x₂) := by ring
        have h2 : m * ε / 4 ≤ (ε / 4) * proc.covKernel (x₂, x₂) := by nlinarith
        linarith
      have h1_nonneg : 0 ≤ 1 - ε / 4 := by linarith
      calc 1 - ε / 2 ≤ (1 - ε / 4) ^ 2 := by nlinarith
        _ ≤ (proc.covKernel (x₁, x₂) / proc.covKernel (x₂, x₂)) ^ 2 := by gcongr
  linarith

/-! ### 2. Appendix Lemma 1: Local Projection Error Comparison -/

/-- **Lemma 1** (`\label{Lemma1}`, `JRSSB.tex:345-382`): for any measurable subset
$\Omega_0 \subset D$, point $s_0 \in \Omega_0$ with $\sup_{s \in \Omega_0} \|s - s_0\| \le \delta$,
and closed subspace $W \le H$,
$$(1/2)\int_{\Omega_0} E\|Y(s)-\Pi[Y(s)\mid W]\|^2\,ds - (1-c(\delta))\int_{\Omega_0} K(s,s)\,ds
  \le c(\delta)|\Omega_0| E\|Y(s_0)-\Pi[Y(s_0)\mid W]\|^2
  \le 2\int_{\Omega_0} E\|Y(s)-\Pi[Y(s)\mid W]\|^2\,ds + 2(1-c(\delta))\int_{\Omega_0} K(s,s)\,ds.$$
-/
theorem lemma1_local_projection_bounds {Ω₀ : Set proc.domain} (hΩ₀ : MeasurableSet Ω₀)
    {s₀ : proc.domain} (hs₀ : s₀ ∈ Ω₀) {δ : ℝ}
    (hdiam : ∀ s ∈ Ω₀, dist s s₀ ≤ δ) (W : Submodule ℝ proc.processHilbertSpace)
    [(W.map proc.processHilbertSpace.subtype).HasOrthogonalProjection] :
    (1 / 2 : ℝ) * (∫ s in Ω₀,
      ‖proc.field s - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field s)‖ ^ 2
        ∂proc.domainMeasure) -
      (1 - proc.localCorrelation δ) * (∫ s in Ω₀, proc.covKernel (s, s) ∂proc.domainMeasure) ≤
    proc.localCorrelation δ * (proc.domainMeasure.real Ω₀) *
      ‖proc.field s₀ -
        (W.map proc.processHilbertSpace.subtype).starProjection (proc.field s₀)‖ ^ 2 ∧
    proc.localCorrelation δ * (proc.domainMeasure.real Ω₀) *
      ‖proc.field s₀ -
        (W.map proc.processHilbertSpace.subtype).starProjection (proc.field s₀)‖ ^ 2 ≤
    2 * (∫ s in Ω₀,
      ‖proc.field s - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field s)‖ ^ 2
        ∂proc.domainMeasure) +
      2 * (1 - proc.localCorrelation δ) *
        (∫ s in Ω₀, proc.covKernel (s, s) ∂proc.domainMeasure) := by
  let W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype
  let Q : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := ContinuousLinearMap.id ℝ (Lp ℝ 2 P) - W_Lp.starProjection
  have hQ_apply (v : Lp ℝ 2 P) : Q v = v - W_Lp.starProjection v := rfl
  have hQ_le (v : Lp ℝ 2 P) : ‖Q v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    starProjection_sub_norm_sq_le W_Lp v
  let c : ℝ := proc.localCorrelation δ
  have hc0 : 0 ≤ c := proc.localCorrelation_nonneg δ
  have hc1 : c ≤ 1 := proc.localCorrelation_le_one (dist_nonneg.trans (hdiam s₀ hs₀))
  have hb_pos : 0 < proc.covKernel (s₀, s₀) := proc.diag_pos s₀
  let t : ℝ := ‖Q (proc.field s₀)‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have hpt (s : proc.domain) (hs : s ∈ Ω₀) :
      (1 / 2 : ℝ) * ‖Q (proc.field s)‖ ^ 2 - (1 - c) * proc.covKernel (s, s) ≤ c * t ∧
      c * t ≤ 2 * ‖Q (proc.field s)‖ ^ 2 + 2 * (1 - c) * proc.covKernel (s, s) := by
    have ha_pos : 0 < proc.covKernel (s, s) := proc.diag_pos s
    let ρ : ℝ := proc.covKernel (s, s₀) / proc.covKernel (s₀, s₀)
    let ε : Lp ℝ 2 P := proc.field s - ρ • proc.field s₀
    have hdecomp : Q (proc.field s) = ρ • Q (proc.field s₀) + Q ε := by
      have h1 : proc.field s = ρ • proc.field s₀ + ε := by simp [ε]
      rw [h1, map_add, map_smul]
    have hε_norm_sq : ‖ε‖ ^ 2 =
        proc.covKernel (s, s) - proc.covKernel (s, s₀) ^ 2 / proc.covKernel (s₀, s₀) := by
      dsimp only [ε, ρ]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
        ← real_inner_comm (proc.field s₀) (proc.field s),
        proc.inner_field_eq s s, proc.inner_field_eq s s₀, proc.inner_field_eq s₀ s₀]
      field_simp
      ring
    have hdist1 : dist s s₀ ≤ δ := hdiam s hs
    have hdist2 : dist s₀ s ≤ δ := by rwa [dist_comm]
    have hc_le1 : c ≤ ρ ^ 2 := proc.localCorrelation_le_sq_div hdist1
    have hc_le2 : c ≤ (proc.covKernel (s, s₀) / proc.covKernel (s, s)) ^ 2 := by
      simpa [proc.covKernel_symm s₀ s] using proc.localCorrelation_le_sq_div hdist2
    have hcs : proc.covKernel (s, s₀) ^ 2 ≤ proc.covKernel (s, s) * proc.covKernel (s₀, s₀) :=
      proc.covKernel_sq_le s s₀
    have hc_prod : c ≤ proc.covKernel (s, s₀) ^ 2 /
        (proc.covKernel (s, s) * proc.covKernel (s₀, s₀)) := by
      have hsq_le : c ^ 2 ≤
          (proc.covKernel (s, s₀) ^ 2 / (proc.covKernel (s, s) * proc.covKernel (s₀, s₀))) ^ 2 := by
        calc c ^ 2 = c * c := sq c
          _ ≤ ρ ^ 2 * (proc.covKernel (s, s₀) / proc.covKernel (s, s)) ^ 2 :=
              mul_le_mul hc_le1 hc_le2 hc0 (sq_nonneg _)
          _ = (proc.covKernel (s, s₀) ^ 2 /
              (proc.covKernel (s, s) * proc.covKernel (s₀, s₀))) ^ 2 := by
              dsimp only [ρ]
              field_simp
      have hq_nn : 0 ≤ proc.covKernel (s, s₀) ^ 2 /
          (proc.covKernel (s, s) * proc.covKernel (s₀, s₀)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg ha_pos.le hb_pos.le)
      nlinarith
    have hQε_le : ‖Q ε‖ ^ 2 ≤ (1 - c) * proc.covKernel (s, s) := by
      have h1 : ‖Q ε‖ ^ 2 ≤ ‖ε‖ ^ 2 := hQ_le ε
      have h2 :
          c * proc.covKernel (s, s) ≤ proc.covKernel (s, s₀) ^ 2 / proc.covKernel (s₀, s₀) := by
        rw [le_div_iff₀ hb_pos]
        have h3 := (le_div_iff₀ (mul_pos ha_pos hb_pos)).mp hc_prod
        nlinarith
      linarith
    have hsmul_norm : ‖ρ • Q (proc.field s₀)‖ ^ 2 = ρ ^ 2 * t := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hupper_tri : ‖Q (proc.field s)‖ ^ 2 ≤ 2 * (ρ ^ 2 * t) + 2 * ‖Q ε‖ ^ 2 := by
      rw [hdecomp, ← hsmul_norm]
      exact norm_add_sq_le_two_mul _ _
    have hlower_tri : ρ ^ 2 * t ≤ 2 * ‖Q (proc.field s)‖ ^ 2 + 2 * ‖Q ε‖ ^ 2 := by
      have hsub : ρ • Q (proc.field s₀) = Q (proc.field s) - Q ε :=
        eq_sub_of_add_eq hdecomp.symm
      rw [← hsmul_norm, hsub, sub_eq_add_neg]
      simpa only [norm_neg] using norm_add_sq_le_two_mul (Q (proc.field s)) (-Q ε)
    have hsecond : c * t ≤ 2 * ‖Q (proc.field s)‖ ^ 2 + 2 * (1 - c) * proc.covKernel (s, s) := by
      have hct_le : c * t ≤ ρ ^ 2 * t := mul_le_mul_of_nonneg_right hc_le1 ht0
      linarith
    have hx_a : ‖Q (proc.field s)‖ ^ 2 ≤ proc.covKernel (s, s) := by
      have h1 : ‖Q (proc.field s)‖ ^ 2 ≤ ‖proc.field s‖ ^ 2 := hQ_le (proc.field s)
      have h2 : ‖proc.field s‖ ^ 2 = proc.covKernel (s, s) := by
        rw [← real_inner_self_eq_norm_sq, proc.inner_field_eq]
      linarith
    have hrb : ρ ^ 2 * proc.covKernel (s₀, s₀) ≤ proc.covKernel (s, s) := by
      dsimp only [ρ]
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hb_pos)]
      nlinarith
    have hcba : c * proc.covKernel (s, s) ^ 2 ≤ ρ ^ 2 * proc.covKernel (s₀, s₀) ^ 2 := by
      have hc_le2' : c ≤ proc.covKernel (s, s₀) ^ 2 / proc.covKernel (s, s) ^ 2 := by
        rwa [div_pow] at hc_le2
      have h1 : c * proc.covKernel (s, s) ^ 2 ≤ proc.covKernel (s, s₀) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos ha_pos)).mp hc_le2'
      have h2 : ρ ^ 2 * proc.covKernel (s₀, s₀) ^ 2 = proc.covKernel (s, s₀) ^ 2 := by
        dsimp only [ρ]
        field_simp
      linarith
    have hx_rt : (1 / 2 : ℝ) * ‖Q (proc.field s)‖ ^ 2 ≤
        ρ ^ 2 * t + (proc.covKernel (s, s) - ρ ^ 2 * proc.covKernel (s₀, s₀)) := by
      have hε_eq : proc.covKernel (s, s) - ρ ^ 2 * proc.covKernel (s₀, s₀) = ‖ε‖ ^ 2 := by
        rw [hε_norm_sq]
        dsimp only [ρ]
        field_simp
      have h1 : ‖Q ε‖ ^ 2 ≤ ‖ε‖ ^ 2 := hQ_le ε
      linarith
    exact ⟨localCorrelation_pointwise_algebra ha_pos hb_pos (sq_nonneg ρ) hc0 hc1 ht0 hc_le1
      hcba hrb hx_a hx_rt, hsecond⟩
  have hint_Q : Integrable (fun s : proc.domain ↦ ‖Q (proc.field s)‖ ^ 2) proc.domainMeasure :=
    proc.integrable_continuous_domain
      ⟨fun s ↦ ‖Q (proc.field s)‖ ^ 2, (Q.continuous.comp proc.continuous_field_subtype).norm.pow 2⟩
  have hint_K : Integrable (fun s : proc.domain ↦ proc.covKernel (s, s)) proc.domainMeasure :=
    proc.integrable_continuous_domain ⟨fun s ↦ proc.covKernel (s, s),
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩
  have hint_const : Integrable (fun _ : proc.domain ↦ c * t) proc.domainMeasure :=
    integrable_const _
  have hconst_int : ∫ _ in Ω₀, c * t ∂proc.domainMeasure =
      c * (proc.domainMeasure.real Ω₀) * t := by
    rw [setIntegral_const, smul_eq_mul]
    ring
  have h1_int :
      ∫ s in Ω₀, ((1 / 2 : ℝ) * ‖Q (proc.field s)‖ ^ 2 - (1 - c) * proc.covKernel (s, s))
        ∂proc.domainMeasure ≤ ∫ _ in Ω₀, c * t ∂proc.domainMeasure := by
    refine setIntegral_mono_on ((hint_Q.const_mul _).sub (hint_K.const_mul _)).integrableOn
      hint_const.integrableOn hΩ₀ fun s hs ↦ (hpt s hs).1
  rw [integral_sub (hint_Q.integrableOn.const_mul _) (hint_K.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, hconst_int] at h1_int
  have h2_int :
      ∫ _ in Ω₀, c * t ∂proc.domainMeasure ≤
        ∫ s in Ω₀, (2 * ‖Q (proc.field s)‖ ^ 2 + 2 * (1 - c) * proc.covKernel (s, s))
          ∂proc.domainMeasure := by
    refine setIntegral_mono_on hint_const.integrableOn
      ((hint_Q.const_mul _).add (hint_K.const_mul _)).integrableOn hΩ₀ fun s hs ↦ (hpt s hs).2
  rw [integral_add (hint_Q.integrableOn.const_mul _) (hint_K.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul] at h2_int
  have h2_int' :
      c * (proc.domainMeasure.real Ω₀) * t ≤
        2 * ∫ s in Ω₀, ‖Q (proc.field s)‖ ^ 2 ∂proc.domainMeasure +
          2 * (1 - c) * ∫ s in Ω₀, proc.covKernel (s, s) ∂proc.domainMeasure := by
    linarith
  simpa only [hQ_apply, c, t] using ⟨h1_int, h2_int'⟩

/-! ### 3. Voronoi Partition and Regularity Condition -/

/-- Closed Voronoi cell $D_{n,i} = \{x \in D : \|x - s_i\| = \min_j \|x - s_j\|\}$ associated to
sampling location $s_i$ (`JRSSB.tex:96`). -/
def voronoiCell {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) : Set proc.domain :=
  {x : proc.domain | ∀ j : Fin n, dist x (s i) ≤ dist x (s j)}

/-- Membership characterization for `CenteredSpatialProcess.voronoiCell`. -/
@[simp] theorem mem_voronoiCell {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) (x : proc.domain) :
    x ∈ proc.voronoiCell s i ↔ ∀ j : Fin n, dist x (s i) ≤ dist x (s j) := Iff.rfl

/-- Compactness of every Voronoi cell $D_{n,i}$. -/
theorem isCompact_voronoiCell {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    IsCompact (proc.voronoiCell s i) := by
  have heq :
      proc.voronoiCell s i = ⋂ j : Fin n, {x : proc.domain | dist x (s i) ≤ dist x (s j)} := by
    ext x
    simp [voronoiCell]
  rw [heq]
  refine (isClosed_iInter fun j ↦ isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)).isCompact

/-- Borel measurability of every Voronoi cell $D_{n,i}$. -/
theorem measurableSet_voronoiCell {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    MeasurableSet (proc.voronoiCell s i) :=
  (proc.isCompact_voronoiCell s i).measurableSet

/-- Each site $s_i$ lies in its own Voronoi cell $D_{n,i}$. -/
theorem self_mem_voronoiCell {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    s i ∈ proc.voronoiCell s i := fun j ↦ by
  simp [dist_self, dist_nonneg]

/-- Covering property $\bigcup_{i=0}^{n-1} D_{n,i} = D$ for $n > 0$. -/
theorem iUnion_voronoiCell_eq {n : ℕ} (hn : 0 < n) (s : Fin n → proc.domain) :
    (⋃ i : Fin n, proc.voronoiCell s i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, voronoiCell, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j : Fin n ↦ dist x (s j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Distinct Voronoi cells intersect in a set of Lebesgue measure zero
(`domainMeasure (D_i ∩ D_j) = 0`) because their intersection lies inside the perpendicular
bisector hyperplane of $s_i$ and $s_j$. -/
theorem domainMeasure_voronoiCell_inter_eq_zero {n : ℕ} {s : Fin n → proc.domain}
    (hinj : Function.Injective s) {i j : Fin n} (hij : i ≠ j) :
    proc.domainMeasure (proc.voronoiCell s i ∩ proc.voronoiCell s j) = 0 := by
  let a : EuclideanSpace ℝ (Fin d) := (s i).1
  let b : EuclideanSpace ℝ (Fin d) := (s j).1
  have hab : a ≠ b := fun h ↦ hij (hinj (Subtype.ext h))
  let v : EuclideanSpace ℝ (Fin d) := a - b
  have hv : v ≠ 0 := sub_ne_zero.mpr hab
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  let rhs : ℝ := (‖a‖ ^ 2 - ‖b‖ ^ 2) / 2
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    AffineSubspace.comap f.toAffineMap (AffineSubspace.mk' rhs ⊥)
  have hsub_H : Subtype.val '' (proc.voronoiCell s i ∩ proc.voronoiCell s j) ⊆ (H : Set _) := by
    rintro _ ⟨x, ⟨hxi, hxj⟩, rfl⟩
    have hdist : dist x.1 a = dist x.1 b := le_antisymm (hxi j) (hxj i)
    have hnorm_sq : ‖x.1 - a‖ ^ 2 = ‖x.1 - b‖ ^ 2 := by
      simpa only [dist_eq_norm] using congrArg (fun r : ℝ ↦ r ^ 2) hdist
    rw [norm_sub_sq_real, norm_sub_sq_real] at hnorm_sq
    change f x.1 ∈ AffineSubspace.mk' rhs (⊥ : Submodule ℝ ℝ)
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero]
    dsimp only [f, v, rhs, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [inner_sub_left]
    rw [← real_inner_comm x.1 a, ← real_inner_comm x.1 b] at hnorm_sq
    linarith
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hv_norm_sq : ‖v‖ ^ 2 ≠ 0 := ne_of_gt hv_pos
    let p : EuclideanSpace ℝ (Fin d) := (rhs / ‖v‖ ^ 2) • v
    have hp : p ∈ H := by
      change f p ∈ AffineSubspace.mk' rhs (⊥ : Submodule ℝ ℝ)
      rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero]
      dsimp only [f, p, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hpv : p + v ∈ H := by
      rw [htop]
      trivial
    change f (p + v) ∈ AffineSubspace.mk' rhs (⊥ : Submodule ℝ ℝ) at hpv
    change f p ∈ AffineSubspace.mk' rhs (⊥ : Submodule ℝ ℝ) at hp
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hp hpv
    rw [map_add] at hpv
    have hfv : f v = ‖v‖ ^ 2 := by
      dsimp only [f, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      exact real_inner_self_eq_norm_sq v
    linarith
  have hvol_H : volume (H : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    MeasureTheory.Measure.addHaar_affineSubspace volume H hH_ne_top
  rw [proc.domainMeasure_def, proc.measurableEmbedding_domainVal.comap_apply]
  exact measure_mono_null hsub_H hvol_H

/-- Partition of total domain volume $\sum_{i=0}^{n-1} |D_{n,i}| = |D|$. -/
theorem sum_domainMeasure_real_voronoiCell {n : ℕ} (hn : 0 < n) {s : Fin n → proc.domain}
    (hinj : Function.Injective s) :
    ∑ i : Fin n, proc.domainMeasure.real (proc.voronoiCell s i) = volume.real proc.domain := by
  have hunion : (⋃ i ∈ Finset.univ, proc.voronoiCell s i) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using proc.iUnion_voronoiCell_eq hn s
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (AEDisjoint proc.domainMeasure on proc.voronoiCell s) := fun i _ j _ hij ↦
    proc.domainMeasure_voronoiCell_inter_eq_zero hinj hij
  have hm := MeasureTheory.measure_biUnion_finset₀ hdisj
    (fun i _ ↦ (proc.measurableSet_voronoiCell s i).nullMeasurableSet)
  rw [hunion, proc.domainMeasure_univ] at hm
  have hfin :
      ∀ i ∈ (Finset.univ : Finset (Fin n)), proc.domainMeasure (proc.voronoiCell s i) ≠ ⊤ :=
    fun i _ ↦ measure_ne_top proc.domainMeasure _
  have hreal := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_sum hfin] at hreal
  exact hreal.symm

/-- Additivity of integrals over the Voronoi partition:
$\sum_{i=0}^{n-1} \int_{D_{n,i}} f\,d\mu = \int_D f\,d\mu$. -/
theorem sum_setIntegral_voronoiCell {n : ℕ} (hn : 0 < n) {s : Fin n → proc.domain}
    (hinj : Function.Injective s) {f : proc.domain → ℝ} (hf : Integrable f proc.domainMeasure) :
    ∑ i : Fin n, ∫ x in proc.voronoiCell s i, f x ∂proc.domainMeasure =
      ∫ x : proc.domain, f x ∂proc.domainMeasure := by
  have hunion : (⋃ i ∈ Finset.univ, proc.voronoiCell s i) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using proc.iUnion_voronoiCell_eq hn s
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (AEDisjoint proc.domainMeasure on proc.voronoiCell s) := fun i _ j _ hij ↦
    proc.domainMeasure_voronoiCell_inter_eq_zero hinj hij
  have hint := TauCeti.MeasureTheory.integral_biUnion_finset₀ Finset.univ hdisj
    (fun i _ ↦ (proc.measurableSet_voronoiCell s i).nullMeasurableSet) hf.integrableOn
  rw [hunion, Measure.restrict_univ] at hint
  exact hint.symm

/-- Quasi-uniform Voronoi regularity condition (`\label{D-condition}`, `JRSSB.tex:100`) for a
sequence of $(n+1)$-point designs $s_n : \mathrm{Fin}(n+1) \to D$:
distinct sites, vanishing maximum Voronoi cell diameter $\delta_{\max}(n) \to 0$, and uniformly
bounded cell volume ratio $\max_i |D_{n,i}| / \min_i |D_{n,i}| < \gamma$. -/
structure VoronoiRegularity (s : ∀ n : ℕ, Fin (n + 1) → proc.domain) : Type where
  /-- Sampling sites at stage $n$ are pairwise distinct. -/
  injective : ∀ n : ℕ, Function.Injective (s n)
  /-- Vanishing maximum cell diameter $\max_i \Delta(D_{n,i}) \to 0$ as $n \to \infty$. -/
  tendsto_deltaMax : Tendsto
    (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
      Metric.diam (proc.voronoiCell (s n) i)) atTop (𝓝 0)
  /-- Uniform cell-volume ratio upper bound $\gamma > 0$. -/
  gamma : ℝ
  /-- Strict positivity $\gamma > 0$. -/
  gamma_pos : 0 < gamma
  /-- Every Voronoi cell has strictly positive Lebesgue volume $|D_{n,i}| > 0$. -/
  cell_volume_pos : ∀ (n : ℕ) (i : Fin (n + 1)),
    0 < proc.domainMeasure.real (proc.voronoiCell (s n) i)
  /-- Uniformly bounded ratio $\max_i |D_{n,i}| / \min_i |D_{n,i}| < \gamma$. -/
  volume_ratio_lt : ∀ n : ℕ,
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
      proc.domainMeasure.real (proc.voronoiCell (s n) i)) /
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) ↦
      proc.domainMeasure.real (proc.voronoiCell (s n) i)) < gamma

/-- Two-sided cell volume bounds $|D| / ((n+1)\gamma) \le |D_{n,i}| \le \gamma |D| / (n+1)$ under
`VoronoiRegularity`. -/
theorem cell_volume_bounds {s : ∀ n : ℕ, Fin (n + 1) → proc.domain}
    (reg : proc.VoronoiRegularity s) (n : ℕ) (i : Fin (n + 1)) :
    volume.real proc.domain ≤
      ((n + 1 : ℕ) : ℝ) * reg.gamma * proc.domainMeasure.real (proc.voronoiCell (s n) i) ∧
    ((n + 1 : ℕ) : ℝ) * proc.domainMeasure.real (proc.voronoiCell (s n) i) ≤
      reg.gamma * volume.real proc.domain := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦
    proc.domainMeasure.real (proc.voronoiCell (s n) j)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 1) ↦
    proc.domainMeasure.real (proc.voronoiCell (s n) j)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ reg.cell_volume_pos n j
  have hM_lt : M < reg.gamma * m := (div_lt_iff₀ hm_pos).mp (reg.volume_ratio_lt n)
  have hsum : ∑ j : Fin (n + 1), proc.domainMeasure.real (proc.voronoiCell (s n) j) =
      volume.real proc.domain :=
    proc.sum_domainMeasure_real_voronoiCell (Nat.succ_pos n) (reg.injective n)
  have hvol_le_M : volume.real proc.domain ≤ ((n + 1 : ℕ) : ℝ) * M := by
    rw [← hsum]
    calc ∑ j : Fin (n + 1), proc.domainMeasure.real (proc.voronoiCell (s n) j)
        ≤ ∑ _j : Fin (n + 1), M := Finset.sum_le_sum fun j _ ↦
          Finset.le_sup' (fun k : Fin (n + 1) ↦
            proc.domainMeasure.real (proc.voronoiCell (s n) k)) (Finset.mem_univ j)
      _ = ((n + 1 : ℕ) : ℝ) * M := by simp
  have hm_le_vol : ((n + 1 : ℕ) : ℝ) * m ≤ volume.real proc.domain := by
    rw [← hsum]
    calc ((n + 1 : ℕ) : ℝ) * m = ∑ _j : Fin (n + 1), m := by simp
      _ ≤ ∑ j : Fin (n + 1), proc.domainMeasure.real (proc.voronoiCell (s n) j) :=
          Finset.sum_le_sum fun j _ ↦
            Finset.inf'_le (fun k : Fin (n + 1) ↦
              proc.domainMeasure.real (proc.voronoiCell (s n) k)) (Finset.mem_univ j)
  have hm_le_i : m ≤ proc.domainMeasure.real (proc.voronoiCell (s n) i) :=
    Finset.inf'_le (fun k : Fin (n + 1) ↦
      proc.domainMeasure.real (proc.voronoiCell (s n) k)) (Finset.mem_univ i)
  have hi_le_M : proc.domainMeasure.real (proc.voronoiCell (s n) i) ≤ M :=
    Finset.le_sup' (fun k : Fin (n + 1) ↦
      proc.domainMeasure.real (proc.voronoiCell (s n) k)) (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hgamma_nn : 0 ≤ reg.gamma := reg.gamma_pos.le
  refine ⟨?_, ?_⟩
  · calc volume.real proc.domain ≤ ((n + 1 : ℕ) : ℝ) * M := hvol_le_M
      _ ≤ ((n + 1 : ℕ) : ℝ) * (reg.gamma * m) := by gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) *
            (reg.gamma * proc.domainMeasure.real (proc.voronoiCell (s n) i)) := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * reg.gamma *
            proc.domainMeasure.real (proc.voronoiCell (s n) i) := by
          ring
  · calc ((n + 1 : ℕ) : ℝ) * proc.domainMeasure.real (proc.voronoiCell (s n) i)
        ≤ ((n + 1 : ℕ) : ℝ) * M := by gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) * (reg.gamma * m) := by gcongr
      _ = reg.gamma * (((n + 1 : ℕ) : ℝ) * m) := by ring
      _ ≤ reg.gamma * volume.real proc.domain := by gcongr


end CenteredSpatialProcess

end Papers.arxiv_2311_03201
