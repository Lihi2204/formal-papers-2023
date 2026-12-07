module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.MedianReduction
public import Papers.arxiv_2310_13668.MedianLeftRight
public import Papers.arxiv_2310_13668.MedianExtensionUnion
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Papers.arxiv_2310_13668.StrongConvexity
import Papers.arxiv_2310_13668.MedianAffineDist
import Papers.arxiv_2310_13668.MedianUniqueCore

/-!
# Structure and Concentration of the Fréchet Median Set

Formalization of `thm:medianConcentration` and its geodesic extension-union corollaries
(Section 6.2, `sec_varineq_hadamard_median.tex`) of Christof Schötz, *Variance Inequalities for
Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v4`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Structure and concentration of the Fréchet median set (`thm:medianConcentration`) -/

section MedianConcentration

private lemma frechetMedians_eq {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    (P : Measure Ω) (Y : Ω → Q) (o : Q) :
    frechetMedians P Y o = transformedFrechetMeans id P Y o :=
  Set.ext fun _ ↦ mem_frechetMedians_iff.trans mem_transformedFrechetMeans_iff.symm

private lemma tauDeriv_id_eq_one {x : ℝ} (hx : 0 ≤ x) : tauDeriv id x = 1 := by
  rcases hx.eq_or_lt with rfl | hp
  · rw [tauDeriv_zero]
    exact (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp)).limUnder_eq
  · rw [tauDeriv_of_pos hp]; simp

/-- Any unit-speed geodesic parametrization of a closed, bounded, nontrivial set `M` must have
domain `I = Icc a b` with `a < b`. -/
lemma domain_eq_Icc_of_isClosed_isBounded_nontrivial {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    {M : Set Q} (hM_cl : IsClosed M) (hM_bdd : Bornology.IsBounded M) (hM_nt : M.Nontrivial)
    {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I) (hM_eq : γ '' I = M) :
    ∃ a b : ℝ, a < b ∧ I = Icc a b := by
  have hI_nt : I.Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hM_nt
    rw [← hM_eq] at hx hy
    obtain ⟨tx, htx, rfl⟩ := hx
    obtain ⟨ty, hty, rfl⟩ := hy
    exact ⟨tx, htx, ty, hty, fun h ↦ hxy (h ▸ rfl)⟩
  obtain ⟨t₀, ht₀⟩ := hI_nt.nonempty
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (γ t₀)).1 hM_bdd
  have hI_bdd_below : BddBelow I := ⟨t₀ - R, fun t ht ↦ by
    have hd := Metric.mem_closedBall.1 (hR (by rw [← hM_eq]; exact ⟨t, ht, rfl⟩))
    rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 t ht t₀ ht₀] at hd
    linarith [(abs_le.1 hd).1]⟩
  have hI_bdd_above : BddAbove I := ⟨t₀ + R, fun t ht ↦ by
    have hd := Metric.mem_closedBall.1 (hR (by rw [← hM_eq]; exact ⟨t, ht, rfl⟩))
    rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 t ht t₀ ht₀] at hd
    linarith [(abs_le.1 hd).2]⟩
  set a := sInf I
  set b := sSup I
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hst⟩ := hI_nt
    wlog hlt : s < t generalizing s t
    · exact this t ht s hs hst.symm (lt_of_le_of_ne (le_of_not_gt hlt) hst.symm)
    exact (csInf_le hI_bdd_below hs).trans_lt (hlt.trans_le (le_csSup hI_bdd_above ht))
  have ha_mem : a ∈ I := by
    have hex (n : ℕ) : ∃ u ∈ I, u < a + 1 / (n + 1 : ℝ) :=
      exists_lt_of_csInf_lt hI_nt.nonempty
        (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    let u : ℕ → ℝ := fun n ↦ (hex n).choose
    have hu_mem (n : ℕ) : u n ∈ I := (hex n).choose_spec.1
    have hu_lim : Tendsto u atTop (𝓝 a) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ csInf_le hI_bdd_below (hu_mem n)) (fun n ↦ (hex n).choose_spec.2.le)
    have h_cauchy : CauchySeq (fun n ↦ γ (u n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu_lim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 _ (hu_mem m) _ (hu_mem n)]
      exact hN m hm n hn
    obtain ⟨ma, hma_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
    have hma_M : ma ∈ M := hM_cl.mem_of_tendsto hma_lim
      (Eventually.of_forall fun n ↦ by rw [← hM_eq]; exact ⟨u n, hu_mem n, rfl⟩)
    rw [← hM_eq] at hma_M
    obtain ⟨ta, hta, rfl⟩ := hma_M
    have h1 : Tendsto (fun n ↦ dist (γ (u n)) (γ ta)) atTop (𝓝 0) := by
      simpa using hma_lim.dist (tendsto_const_nhds (x := γ ta))
    have h2 : Tendsto (fun n ↦ dist (γ (u n)) (γ ta)) atTop (𝓝 |a - ta|) :=
      ((hu_lim.sub tendsto_const_nhds).abs).congr fun n ↦
        ((isUnitSpeedGeodesicOn_iff.1 hγ).2 _ (hu_mem n) _ hta).symm
    have h0 : |a - ta| = 0 := tendsto_nhds_unique h2 h1
    rwa [sub_eq_zero.1 (abs_eq_zero.1 h0)]
  have hb_mem : b ∈ I := by
    have hex (n : ℕ) : ∃ u ∈ I, b - 1 / (n + 1 : ℝ) < u :=
      exists_lt_of_lt_csSup hI_nt.nonempty
        (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    let u : ℕ → ℝ := fun n ↦ (hex n).choose
    have hu_mem (n : ℕ) : u n ∈ I := (hex n).choose_spec.1
    have hu_lim : Tendsto u atTop (𝓝 b) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using
          (tendsto_const_nhds (x := b)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun n ↦ (hex n).choose_spec.2.le)
        (fun n ↦ le_csSup hI_bdd_above (hu_mem n))
    have h_cauchy : CauchySeq (fun n ↦ γ (u n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu_lim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 _ (hu_mem m) _ (hu_mem n)]
      exact hN m hm n hn
    obtain ⟨mb, hmb_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
    have hmb_M : mb ∈ M := hM_cl.mem_of_tendsto hmb_lim
      (Eventually.of_forall fun n ↦ by rw [← hM_eq]; exact ⟨u n, hu_mem n, rfl⟩)
    rw [← hM_eq] at hmb_M
    obtain ⟨tb, htb, rfl⟩ := hmb_M
    have h1 : Tendsto (fun n ↦ dist (γ (u n)) (γ tb)) atTop (𝓝 0) := by
      simpa using hmb_lim.dist (tendsto_const_nhds (x := γ tb))
    have h2 : Tendsto (fun n ↦ dist (γ (u n)) (γ tb)) atTop (𝓝 |b - tb|) :=
      ((hu_lim.sub tendsto_const_nhds).abs).congr fun n ↦
        ((isUnitSpeedGeodesicOn_iff.1 hγ).2 _ (hu_mem n) _ htb).symm
    have h0 : |b - tb| = 0 := tendsto_nhds_unique h2 h1
    rwa [sub_eq_zero.1 (abs_eq_zero.1 h0)]
  refine ⟨a, b, hab,
    Subset.antisymm (fun t ht ↦ ⟨csInf_le hI_bdd_below ht, le_csSup hI_bdd_above ht⟩)
      ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out ha_mem hb_mem)⟩

/-- Key dichotomy on any pair of distinct Fréchet medians `m₁, m₂ ∈ M` along
`γ := catZeroUnitGeodesic m₁ m₂`: almost surely `Y ω ∈ L(γ) ∪ R(γ)`, and
`(P.map Y).real (L(γ)) = (P.map Y).real (R(γ)) = 1 / 2` and
`(P.map Y).real (γ '' Ioo a b) = 0`. -/
private lemma median_left_right_probs_Icc {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y) (o : Q)
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b))
    (hsub : γ '' Icc a b ⊆ frechetMedians P Y o) :
    (∀ᵐ ω ∂P, Y ω ∈ geodesicLeftSet γ (Icc a b) ∪ geodesicRightSet γ (Icc a b)) ∧
      (P.map Y).real (geodesicLeftSet γ (Icc a b)) = 1 / 2 ∧
      (P.map Y).real (geodesicRightSet γ (Icc a b)) = 1 / 2 ∧
      (P.map Y).real (γ '' Ioo a b) = 0 := by
  let g : Q → ℝ → ℝ := fun y t ↦ dist y (γ t) - dist y (γ a)
  have hg_conv (y : Q) : ConvexOn ℝ (Icc a b) (g y) :=
    (convexOn_of_isGConvexOn (convex_Icc a b) (isGConvexOn_dist_geodesic hγ y)).sub
      (concaveOn_const (dist y (γ a)) (convex_Icc a b))
  have hint_z (z : Q) : Integrable (fun ω ↦ id (dist (Y ω) z) - id (dist (Y ω) o)) P :=
    integrable_dist_sub hY z o
  have hint (t : ℝ) (_ : t ∈ Icc a b) : Integrable (fun ω ↦ g (Y ω) t) P := by
    simpa [g] using integrable_dist_sub hY (γ t) (γ a)
  have hga : γ a ∈ frechetMedians P Y o := hsub ⟨a, left_mem_Icc.2 hab.le, rfl⟩
  have hgb : γ b ∈ frechetMedians P Y o := hsub ⟨b, right_mem_Icc.2 hab.le, rfl⟩
  have hG_a : ∫ ω, g (Y ω) a ∂P = 0 := by simp [g]
  have hG_b : ∫ ω, g (Y ω) b ∂P = 0 := by
    have h0_le : 0 ≤ varFunctional id P Y (γ a) (γ b) :=
      (isTransformedFrechetMean_iff_zero_le hint_z).1 (mem_frechetMedians_iff.1 hga) (γ b)
    have hb_le : varFunctional id P Y (γ a) (γ b) ≤ 0 := by
      have hba := (isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hgb)).2 (γ a)
      have hsub_eq := varFunctional_sub_eq (hint_z (γ b)) (hint_z (γ a))
      linarith
    simpa [g, varFunctional_def, id_eq] using le_antisymm hb_le h0_le
  have hmin : ∀ t ∈ Icc a b, ∫ ω, g (Y ω) a ∂P ≤ ∫ ω, g (Y ω) t ∂P := fun t _ ↦ by
    rw [hG_a]
    simpa [g, varFunctional_def, id_eq] using
      (isTransformedFrechetMean_iff_zero_le hint_z).1 (mem_frechetMedians_iff.1 hga) (γ t)
  obtain ⟨-, hae_aff⟩ :=
    ae_affine_of_convexOn_integral_const hab.le hg_conv hint hmin (hG_a.trans hG_b.symm)
  have hae_LR : ∀ᵐ ω ∂P,
      Y ω ∈ geodesicLeftSet γ (Icc a b) ∪ geodesicRightSet γ (Icc a b) := by
    filter_upwards [hae_aff] with ω hω
    set aω := (b * g (Y ω) a - a * g (Y ω) b) / (b - a)
    set bω := (g (Y ω) b - g (Y ω) a) / (b - a)
    have haff : ∀ t ∈ Icc a b, dist (Y ω) (γ t) = (dist (Y ω) (γ a) + aω) + bω * t := fun t ht ↦ by
      have h1 := hω t ht
      simp only [hab.ne, ↓reduceIte, g] at h1 ⊢
      linarith
    obtain ⟨t₀, ht₀, hdist_abs⟩ := (affineDist_of_affine hγ haff).2
    rw [interiorInterval_Icc hab, mem_Ioo, not_and_or, not_lt, not_lt] at ht₀
    rcases ht₀ with hta | hbt
    · left
      rw [mem_geodesicLeftSet_Icc_iff hab hγ,
        hdist_abs b (right_mem_Icc.2 hab.le), hdist_abs a (left_mem_Icc.2 hab.le),
        abs_of_nonneg (sub_nonneg.2 (hta.trans hab.le)), abs_of_nonneg (sub_nonneg.2 hta)]
      ring
    · right
      rw [mem_geodesicRightSet_Icc_iff hab hγ,
        hdist_abs a (left_mem_Icc.2 hab.le), hdist_abs b (right_mem_Icc.2 hab.le),
        abs_of_nonpos (sub_nonpos.2 (hab.le.trans hbt)), abs_of_nonpos (sub_nonpos.2 hbt)]
      ring
  let L : Set Ω := Y ⁻¹' geodesicLeftSet γ (Icc a b)
  let R : Set Ω := Y ⁻¹' geodesicRightSet γ (Icc a b)
  have hL_meas : MeasurableSet L := hY (isClosed_geodesicLeftSet_Icc hab hγ).measurableSet
  have hR_meas : MeasurableSet R := hY (isClosed_geodesicRightSet_Icc hab hγ).measurableSet
  have hLR_disj : Disjoint L R := (disjoint_left_right_Icc hab hγ).preimage Y
  have hPLR_sum : P.real L + P.real R = 1 := by
    rw [← measureReal_union hLR_disj hR_meas]
    have hcompl : P (L ∪ R)ᶜ = 0 := ae_iff.1 (by simpa [L, R] using hae_LR)
    have hcompl_real : P.real (L ∪ R)ᶜ = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).2 hcompl
    rw [measureReal_compl (hL_meas.union hR_meas), probReal_univ] at hcompl_real
    linarith
  have hae_diff : (fun ω ↦ dist (Y ω) (γ b) - dist (Y ω) (γ a)) =ᵐ[P]
      (L.indicator (fun _ ↦ b - a) + R.indicator (fun _ ↦ -(b - a))) := by
    filter_upwards [hae_LR] with ω hω
    rcases hω with hyL | hyR
    · have hnotR : ω ∉ R := fun hyR ↦ (disjoint_left_right_Icc hab hγ).le_bot ⟨hyL, hyR⟩
      have h1 := (mem_geodesicLeftSet_Icc_iff hab hγ).1 hyL
      simp only [Pi.add_apply, indicator_of_mem (show ω ∈ L from hyL),
        indicator_of_notMem hnotR, add_zero]
      exact h1
    · have hnotL : ω ∉ L := fun hyL ↦ (disjoint_left_right_Icc hab hγ).le_bot ⟨hyL, hyR⟩
      have h1 := (mem_geodesicRightSet_Icc_iff hab hγ).1 hyR
      simp only [Pi.add_apply, indicator_of_notMem hnotL, zero_add,
        indicator_of_mem (show ω ∈ R from hyR)]
      linarith
  have hint_diff_eq : ∫ ω, (dist (Y ω) (γ b) - dist (Y ω) (γ a)) ∂P =
      (b - a) * (P.real L - P.real R) := by
    have hiL : Integrable (L.indicator (fun _ ↦ b - a)) P := (integrable_const _).indicator hL_meas
    have hiR : Integrable (R.indicator (fun _ ↦ -(b - a))) P :=
      (integrable_const _).indicator hR_meas
    rw [integral_congr_ae hae_diff]
    change ∫ ω, L.indicator (fun _ ↦ b - a) ω + R.indicator (fun _ ↦ -(b - a)) ω ∂P = _
    rw [integral_add hiL hiR, integral_indicator hL_meas, integral_indicator hR_meas,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    ring
  have hPLR_eq : P.real L = P.real R := by
    have h0 : (b - a) * (P.real L - P.real R) = 0 := by
      rw [← hint_diff_eq]
      exact hG_b
    have := (mul_eq_zero.1 h0).resolve_left (sub_pos.2 hab).ne'
    linarith
  have hPL : (P.map Y).real (geodesicLeftSet γ (Icc a b)) = 1 / 2 := by
    have h1 : P.real L = (P.map Y).real (geodesicLeftSet γ (Icc a b)) := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply hY (isClosed_geodesicLeftSet_Icc hab hγ).measurableSet]
    linarith
  have hPR : (P.map Y).real (geodesicRightSet γ (Icc a b)) = 1 / 2 := by
    have h1 : P.real R = (P.map Y).real (geodesicRightSet γ (Icc a b)) := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply hY (isClosed_geodesicRightSet_Icc hab hγ).measurableSet]
    linarith
  have hP_int : (P.map Y).real (γ '' Ioo a b) = 0 := by
    have hcompl_sub : Y ⁻¹' (γ '' Ioo a b) ⊆ (L ∪ R)ᶜ := fun ω hω hLR ↦ by
      rcases hLR with hL | hR
      · exact (disjoint_left_interior_Icc hab hγ).le_bot ⟨hL, hω⟩
      · exact (disjoint_interior_right_Icc hab hγ).le_bot ⟨hω, hR⟩
    have hnull : P (L ∪ R)ᶜ = 0 := ae_iff.1 (by simpa [L, R] using hae_LR)
    rw [Measure.real_def,
      Measure.map_apply hY (measurableSet_image_Ioo_of_isUnitSpeedGeodesicOn hγ),
      measure_mono_null hcompl_sub hnull, ENNReal.toReal_zero]
  exact ⟨hae_LR, hPL, hPR, hP_int⟩

/-- Theorem `thm:medianConcentration` (`sec_varineq_hadamard_median.tex:186-197`): in a Hadamard
space $(\mathcal{Q}, d)$, let $M = \mathrm{frechetMedians}\ P\ Y\ o$. Then:
1. $M$ is a geodesic segment (`IsGeodesicSegmentSet M`).
2. Whenever $\#M > 1$ (`M.Nontrivial`), for any unit-speed geodesic $\gamma_M : I \to \mathcal{Q}$
   with $\gamma_M(I) = M$, we have $\mathbb{P}(Y \in L(\gamma_M)) = \mathbb{P}(Y \in R(\gamma_M))
   = \frac{1}{2}$ and $\mathbb{P}(Y \in \mathring\gamma_M) = 0$. -/
theorem medianConcentration {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [CompleteSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y) (o : Q) :
    IsGeodesicSegmentSet (frechetMedians P Y o) ∧
      ∀ (γM : ℝ → Q) (I : Set ℝ), IsUnitSpeedGeodesicOn γM I → γM '' I = frechetMedians P Y o →
        (frechetMedians P Y o).Nontrivial →
          (P.map Y).real (geodesicLeftSet γM I) = 1 / 2 ∧
            (P.map Y).real (geodesicRightSet γM I) = 1 / 2 ∧
            (P.map Y).real (γM '' interiorInterval I) = 0 := by
  have hint_id : Integrable (fun ω ↦ tauDeriv id (dist (Y ω) o)) P := by
    simp_rw [tauDeriv_id_eq_one dist_nonneg]; exact integrable_const 1
  have hM_ne : (frechetMedians P Y o).Nonempty := by
    rw [frechetMedians_eq]; exact nonempty_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_cl : IsClosed (frechetMedians P Y o) := by
    rw [frechetMedians_eq]; exact isClosed_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_bdd : Bornology.IsBounded (frechetMedians P Y o) := by
    rw [frechetMedians_eq]; exact isBounded_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_conv : IsGeodesicallyConvexSet (frechetMedians P Y o) := by
    rw [frechetMedians_eq]
    exact isGeodesicallyConvexSet_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hseg : IsGeodesicSegmentSet (frechetMedians P Y o) := by
    refine (geodesicSegmentFour_of_isUnitSpeedGeodesicOn hM_ne hM_cl hM_bdd hM_conv
      fun p₁ hp₁ p₂ hp₂ p₃ hp₃ ↦ ?_).1
    by_cases hdup : p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃
    · rcases hdup with rfl | rfl | rfl
      · exact ⟨catZeroUnitGeodesic p₁ p₃, Icc 0 (dist p₁ p₃),
          isUnitSpeedGeodesicOn_catZeroUnitGeodesic p₁ p₃,
          ⟨0, left_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_zero p₁ p₃⟩,
          ⟨0, left_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_zero p₁ p₃⟩,
          ⟨dist p₁ p₃, right_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_dist p₁ p₃⟩⟩
      · exact ⟨catZeroUnitGeodesic p₁ p₂, Icc 0 (dist p₁ p₂),
          isUnitSpeedGeodesicOn_catZeroUnitGeodesic p₁ p₂,
          ⟨0, left_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_zero p₁ p₂⟩,
          ⟨dist p₁ p₂, right_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_dist p₁ p₂⟩,
          ⟨0, left_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_zero p₁ p₂⟩⟩
      · exact ⟨catZeroUnitGeodesic p₁ p₂, Icc 0 (dist p₁ p₂),
          isUnitSpeedGeodesicOn_catZeroUnitGeodesic p₁ p₂,
          ⟨0, left_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_zero p₁ p₂⟩,
          ⟨dist p₁ p₂, right_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_dist p₁ p₂⟩,
          ⟨dist p₁ p₂, right_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_dist p₁ p₂⟩⟩
    push Not at hdup
    let p : Fin 3 → Q := ![p₁, p₂, p₃]
    have hp_mem (i : Fin 3) : p i ∈ frechetMedians P Y o := by fin_cases i <;> assumption
    have hp_ne {i j : Fin 3} (hij : i ≠ j) : p i ≠ p j := by
      fin_cases i <;> fin_cases j <;> simp_all [p, Ne.symm]
    have hae_pair (i j : Fin 3) (hij : i ≠ j) : ∀ᵐ ω ∂P,
        Y ω ∈ geodesicLeftSet (catZeroUnitGeodesic (p i) (p j)) (Icc 0 (dist (p i) (p j))) ∪
          geodesicRightSet (catZeroUnitGeodesic (p i) (p j)) (Icc 0 (dist (p i) (p j))) := by
      have hd_pos : 0 < dist (p i) (p j) := dist_pos.2 (hp_ne hij)
      have hsub : catZeroUnitGeodesic (p i) (p j) '' Icc 0 (dist (p i) (p j)) ⊆
          frechetMedians P Y o := by
        rintro _ ⟨t, ht, rfl⟩
        exact (isGeodesicallyConvexSet_iff.1 hM_conv) (p i) (hp_mem i) (p j) (hp_mem j)
          (hp_ne hij) t ht
      exact (median_left_right_probs_Icc hY o hd_pos
        (isUnitSpeedGeodesicOn_catZeroUnitGeodesic (p i) (p j)) hsub).1
    have hae_all : ∀ᵐ ω ∂P, ∀ i j : Fin 3, i ≠ j →
        Y ω ∈ geodesicLeftSet (catZeroUnitGeodesic (p i) (p j)) (Icc 0 (dist (p i) (p j))) ∪
          geodesicRightSet (catZeroUnitGeodesic (p i) (p j)) (Icc 0 (dist (p i) (p j))) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
        ae_all_iff.2 fun hij ↦ hae_pair i j hij
    obtain ⟨ω, hω⟩ := hae_all.exists
    let y := Y ω
    obtain ⟨l, -, -, hl⟩ := geodesicSegmentCharac_of_Icc Finset.univ Finset.univ_nonempty y p
      fun i _ j _ ↦ by
      by_cases hij : i = j
      · subst hij
        refine ⟨catZeroUnitGeodesic y (p i), dist y (p i), dist_nonneg,
          isUnitSpeedGeodesicOn_catZeroUnitGeodesic y (p i), catZeroUnitGeodesic_zero y (p i),
          ⟨dist y (p i), right_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_dist y (p i)⟩,
          ⟨dist y (p i), right_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_dist y (p i)⟩⟩
      · have hd_pos : 0 < dist (p i) (p j) := dist_pos.2 (hp_ne hij)
        have hcat := isUnitSpeedGeodesicOn_catZeroUnitGeodesic (p i) (p j)
        rcases hω i j hij with hyL | hyR
        · obtain ⟨hη, -, -⟩ := unitSpeedGeodesicOn_leftConcat hd_pos hcat hyL
          rw [catZeroUnitGeodesic_zero] at hη
          set T := dist (p i) (p j) + dist y (p i)
          let η' : ℝ → Q := fun s ↦ if s - dist y (p i) ≤ 0 then
            catZeroUnitGeodesic (p i) y (-(s - dist y (p i))) else
            catZeroUnitGeodesic (p i) (p j) (s - dist y (p i))
          have hη' : IsUnitSpeedGeodesicOn η' (Icc 0 T) := by
            rw [isUnitSpeedGeodesicOn_iff]
            refine ⟨convex_Icc 0 T, fun r hr s hs ↦ ?_⟩
            simpa [η', y, zero_sub] using (isUnitSpeedGeodesicOn_iff.1 hη).2
              (r - dist y (p i)) ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩
              (s - dist y (p i)) ⟨by linarith [hs.1], by dsimp [T] at hs; linarith [hs.2]⟩
          refine ⟨η', T, by dsimp [T]; positivity, hη', ?_, ?_, ?_⟩
          · dsimp [η']
            split_ifs with h
            · simp only [zero_sub, neg_neg, dist_comm y (p i), catZeroUnitGeodesic_dist]
            · exact absurd (sub_nonpos.2 dist_nonneg) h
          · refine ⟨dist y (p i),
              ⟨dist_nonneg, by dsimp [T]; linarith [dist_nonneg (x := p i) (y := p j)]⟩, ?_⟩
            dsimp [η']
            split_ifs with h
            · simp only [sub_self, neg_zero, catZeroUnitGeodesic_zero]
            · exact absurd (sub_self (dist y (p i))).le h
          · refine ⟨T, ⟨by dsimp [T]; positivity, le_rfl⟩, ?_⟩
            dsimp [η', T]
            split_ifs with h
            · linarith [hd_pos]
            · simp only [add_sub_cancel_right, catZeroUnitGeodesic_dist]
        · obtain ⟨hρ, -, -⟩ := unitSpeedGeodesicOn_rightConcat hd_pos hcat hyR
          rw [catZeroUnitGeodesic_dist] at hρ
          set t₁ := dist (p i) (p j) + dist y (p j)
          let ρ' : ℝ → Q := fun s ↦ if dist (p i) (p j) ≤ t₁ - s then
            catZeroUnitGeodesic (p j) y ((t₁ - s) - dist (p i) (p j)) else
            catZeroUnitGeodesic (p i) (p j) (t₁ - s)
          have hρ' : IsUnitSpeedGeodesicOn ρ' (Icc 0 t₁) := by
            rw [isUnitSpeedGeodesicOn_iff]
            refine ⟨convex_Icc 0 t₁, fun r hr s hs ↦ ?_⟩
            simpa [ρ', y, abs_sub_comm] using
              (isUnitSpeedGeodesicOn_iff.1 hρ).2 (t₁ - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
              (t₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
          refine ⟨ρ', t₁, by dsimp [t₁]; positivity, hρ', ?_, ?_, ?_⟩
          · dsimp [ρ', t₁]
            split_ifs with h
            · simp only [sub_zero, add_sub_cancel_left, dist_comm y (p j), catZeroUnitGeodesic_dist]
            · linarith [dist_nonneg (x := y) (y := p j)]
          · refine ⟨t₁, ⟨by dsimp [t₁]; positivity, le_rfl⟩, ?_⟩
            dsimp [ρ']
            split_ifs with h
            · linarith [hd_pos]
            · simp only [sub_self, catZeroUnitGeodesic_zero]
          · refine ⟨dist y (p j),
              ⟨dist_nonneg, by dsimp [t₁]; linarith [dist_nonneg (x := p i) (y := p j)]⟩, ?_⟩
            dsimp [ρ', t₁]
            split_ifs with h
            · simp only [add_sub_cancel_right, sub_self, catZeroUnitGeodesic_zero]
            · linarith
    refine ⟨catZeroUnitGeodesic y (p l), Icc 0 (dist y (p l)),
      isUnitSpeedGeodesicOn_catZeroUnitGeodesic y (p l),
      hl 0 (Finset.mem_univ 0), hl 1 (Finset.mem_univ 1), hl 2 (Finset.mem_univ 2)⟩
  refine ⟨hseg, fun γM I hγM hM_eq hM_nt ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ :=
    domain_eq_Icc_of_isClosed_isBounded_nontrivial hM_cl hM_bdd hM_nt hγM hM_eq
  obtain ⟨-, hPL, hPR, hP_int⟩ := median_left_right_probs_Icc hY o hab hγM hM_eq.subset
  rw [interiorInterval_Icc hab]
  exact ⟨hPL, hPR, hP_int⟩

/-- Remark `rem:nearmedianunique` (ii) (full-segment form): when $M = \gamma_M(I)$ has `#M > 1`,
`Y` is concentrated with probability `1` on the pairwise disjoint union
$\mathcal{Y}_{\gamma_M} = L(\gamma_M) \cup \mathring\gamma_M \cup R(\gamma_M)$. -/
theorem medianConcentration_extensionUnion_prob {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y) (o : Q)
    {γM : ℝ → Q} {I : Set ℝ} (hγM : IsUnitSpeedGeodesicOn γM I)
    (hM_eq : γM '' I = frechetMedians P Y o) (hM_nt : (frechetMedians P Y o).Nontrivial) :
    (P.map Y).real (geodesicExtensionUnion γM I) = 1 ∧
      geodesicExtensionUnion γM I =
        geodesicLeftSet γM I ∪ γM '' interiorInterval I ∪ geodesicRightSet γM I ∧
      Disjoint (geodesicLeftSet γM I) (γM '' interiorInterval I) ∧
      Disjoint (geodesicLeftSet γM I) (geodesicRightSet γM I) ∧
      Disjoint (γM '' interiorInterval I) (geodesicRightSet γM I) := by
  have hint_id : Integrable (fun ω ↦ tauDeriv id (dist (Y ω) o)) P := by
    simp_rw [tauDeriv_id_eq_one dist_nonneg]; exact integrable_const 1
  have hM_cl : IsClosed (frechetMedians P Y o) := by
    rw [frechetMedians_eq]; exact isClosed_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_bdd : Bornology.IsBounded (frechetMedians P Y o) := by
    rw [frechetMedians_eq]; exact isBounded_transformedFrechetMeans hY isClassS0Plus_id hint_id
  obtain ⟨a, b, hab, rfl⟩ :=
    domain_eq_Icc_of_isClosed_isBounded_nontrivial hM_cl hM_bdd hM_nt hγM hM_eq
  obtain ⟨hY_eq, -⟩ := geodesicExtensionUnion_Icc_eq hab hγM
  have hae_LR := (median_left_right_probs_Icc hY o hab hγM hM_eq.subset).1
  have hprob : (P.map Y).real (geodesicExtensionUnion γM (Icc a b)) = 1 := by
    have hae_sub : ∀ᵐ ω ∂P, Y ω ∈ geodesicExtensionUnion γM (Icc a b) :=
      hae_LR.mono fun ω hω ↦ by
        rw [hY_eq]
        rcases hω with hL | hR
        · exact Or.inl (Or.inl hL)
        · exact Or.inr hR
    have hnull : P (Y ⁻¹' geodesicExtensionUnion γM (Icc a b))ᶜ = 0 := ae_iff.1 hae_sub
    have hm := hY (measurableSet_geodesicExtensionUnion_Icc hab hγM)
    rw [Measure.real_def, Measure.map_apply hY (measurableSet_geodesicExtensionUnion_Icc hab hγM)]
    have hsum := measureReal_compl (μ := P) hm
    have h0 : P.real (Y ⁻¹' geodesicExtensionUnion γM (Icc a b))ᶜ = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).2 hnull
    rw [probReal_univ] at hsum
    change (P (Y ⁻¹' geodesicExtensionUnion γM (Icc a b))).toReal = 1
    rw [← Measure.real_def]
    linarith
  rw [interiorInterval_Icc hab]
  exact ⟨hprob, hY_eq, disjoint_left_interior_Icc hab hγM,
    disjoint_left_right_Icc hab hγM, disjoint_interior_right_Icc hab hγM⟩

/-- Remark `rem:nearmedianunique` (ii) (arbitrary-pair containment): for any `p, m ∈ M` with
`p ≠ m`, the full-segment union `geodesicExtensionUnion γM I` is contained in
`geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m))`, and `Y` belongs to the
latter with probability `1`. -/
theorem medianConcentration_subset_extensionUnion_of_pair {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y) (o : Q)
    {p m : Q} (hp : p ∈ frechetMedians P Y o) (hm : m ∈ frechetMedians P Y o) (hpm : p ≠ m)
    {γM : ℝ → Q} {I : Set ℝ} (hγM : IsUnitSpeedGeodesicOn γM I)
    (hM_eq : γM '' I = frechetMedians P Y o) :
    geodesicExtensionUnion γM I ⊆
        geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m)) ∧
      (P.map Y).real (geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m))) = 1 := by
  have hint_id : Integrable (fun ω ↦ tauDeriv id (dist (Y ω) o)) P := by
    simp_rw [tauDeriv_id_eq_one dist_nonneg]; exact integrable_const 1
  have hM_cl : IsClosed (frechetMedians P Y o) := by
    rw [frechetMedians_eq]; exact isClosed_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_bdd : Bornology.IsBounded (frechetMedians P Y o) := by
    rw [frechetMedians_eq]; exact isBounded_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_conv : IsGeodesicallyConvexSet (frechetMedians P Y o) := by
    rw [frechetMedians_eq]
    exact isGeodesicallyConvexSet_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_nt : (frechetMedians P Y o).Nontrivial := ⟨p, hp, m, hm, hpm⟩
  obtain ⟨a, b, hab, rfl⟩ :=
    domain_eq_Icc_of_isClosed_isBounded_nontrivial hM_cl hM_bdd hM_nt hγM hM_eq
  have hd_pos : 0 < dist p m := dist_pos.2 hpm
  have hpm_img : catZeroUnitGeodesic p m '' Icc 0 (dist p m) ⊆ γM '' Icc a b := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hM_eq]
    exact (isGeodesicallyConvexSet_iff.1 hM_conv) p hp m hm hpm t ht
  have hsub : geodesicExtensionUnion γM (Icc a b) ⊆
      geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m)) := by
    intro y hy
    have heq_m := (geodesicExtensionUnion_Icc_eq hab hγM).2
    have heq_pm := (geodesicExtensionUnion_Icc_eq hd_pos
      (isUnitSpeedGeodesicOn_catZeroUnitGeodesic p m)).2
    rw [heq_m] at hy
    rw [heq_pm]
    obtain ⟨γ', I', hγ', himg, hy_mem⟩ := hy
    exact ⟨γ', I', hγ', hpm_img.trans himg, hy_mem⟩
  have hae_LR := (median_left_right_probs_Icc hY o hd_pos
    (isUnitSpeedGeodesicOn_catZeroUnitGeodesic p m) (fun _ hx ↦ hM_eq ▸ hpm_img hx)).1
  have heq_pm1 := (geodesicExtensionUnion_Icc_eq hd_pos
    (isUnitSpeedGeodesicOn_catZeroUnitGeodesic p m)).1
  have hprob :
      (P.map Y).real (geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m))) = 1 := by
    have hae_sub : ∀ᵐ ω ∂P,
        Y ω ∈ geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m)) :=
      hae_LR.mono fun ω hω ↦ by
        rw [heq_pm1]
        rcases hω with hL | hR
        · exact Or.inl (Or.inl hL)
        · exact Or.inr hR
    have hnull :
        P (Y ⁻¹' geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m)))ᶜ = 0 :=
      ae_iff.1 hae_sub
    have hm_set := hY (measurableSet_geodesicExtensionUnion_Icc hd_pos
      (isUnitSpeedGeodesicOn_catZeroUnitGeodesic p m))
    have hsum := measureReal_compl (μ := P) hm_set
    have h0 :
        P.real (Y ⁻¹' geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m)))ᶜ = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).2 hnull
    rw [probReal_univ] at hsum
    rw [Measure.real_def, Measure.map_apply hY
      (measurableSet_geodesicExtensionUnion_Icc hd_pos
        (isUnitSpeedGeodesicOn_catZeroUnitGeodesic p m))]
    rw [← Measure.real_def]
    linarith
  exact ⟨hsub, hprob⟩

end MedianConcentration

end

end Papers.arxiv_2310_13668
