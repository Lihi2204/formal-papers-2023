module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2311_12870.CutoffOperators

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Support Absorption, Infrared Strip Vanishing, and Smooth Density

This module formalizes support absorption for cutoff annihilation operators
$\hat A^{R'-}_n$, $L^2$ vanishing of the infrared creation strip as $a \to \infty$, and smooth
compact-support $L^2$ density in each sector Hilbert space from Sections 6 and 8 of Mads J.
Damgaard, *Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v4`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 6, lines 1436–1450: `memLp_of_continuous_hasCompactSupport`,
  `memLp_aMinusSector_of_continuous_hasCompactSupport`, `memLp_indicator_ballBox_aPlusSector`,
  `exists_contDiff_hasCompactSupport_sectorHilbert_approx`.
* Section 8, Eq. `\label{cut_off_hat_As_v2}` and lines 2460–2564, 2670:
  `cutoffAMinusFn_eq_aMinusSector_of_support`, `cutoffAMinusLp_apply_ae_eq_aMinusSector`,
  `indicator_ballBox_aPlusSector_eq_cutoffAPlusFn_add_diff`,
  `tendsto_eLpNorm_ballBox_diff_annulusBox_aPlusSector_nat`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped Topology InnerProductSpace ContDiff Convolution

namespace Papers.arxiv_2311_12870

private abbrev annSet (n : ℕ) (r R : ℝ) : Set (ConfigSpace n) := annulusBox n r R ×ˢ Set.univ

private theorem norm_sq_eq_integral_norm_sq {n : ℕ} (f : SectorHilbert n) :
    ‖f‖ ^ 2 = ∫ x : ConfigSpace n, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

private theorem integral_norm_sq_of_memLp {n : ℕ} {f : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) : (∫ x : ConfigSpace n, ‖f x‖ ^ 2) = ‖hf.toLp f‖ ^ 2 := by
  rw [norm_sq_eq_integral_norm_sq (hf.toLp f)]
  exact integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- **Support Absorption (Pointwise)** (`main.tex` lines 2462–2476 & 2670): if
$g : \mathrm{ConfigSpace}\,(n + 1) \to \mathbb{C}$ vanishes outside
$\mathrm{annulusBox}\,(n + 1)\, r\, R \times \mathbb{R}^3$ and $r' \le r$, $R \le R'$, then
$\hat A^{(r',R')-}_{n+1} g = \hat A^-_{n+1} g$ everywhere. -/
theorem cutoffAMinusFn_eq_aMinusSector_of_support {n : ℕ} {r r' R R' : ℝ}
    (hr : r' ≤ r) (hR : R ≤ R') {g : ConfigSpace (n + 1) → ℂ}
    (hg : ∀ y : ConfigSpace (n + 1),
      y ∉ annulusBox (n + 1) r R ×ˢ (Set.univ : Set Vec3) → g y = 0) :
    cutoffAMinusFn n r' R' g = aMinusSector n g := by
  have hind_inner : (annSet (n + 1) r' R').indicator g = g := by
    ext y; by_cases hy : y ∈ annSet (n + 1) r' R'
    · exact Set.indicator_of_mem hy g
    · rw [Set.indicator_of_notMem hy]
      exact (hg y fun h ↦ hy ⟨annulusBox_mono hr hR h.1, trivial⟩).symm
  ext x
  rw [cutoffAMinusFn_apply, show annulusBox (n + 1) r' R' ×ˢ Set.univ = annSet (n + 1) r' R'
    from rfl, hind_inner]
  by_cases hx : x ∈ annSet n r' R'
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, aMinusSector_apply]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [aMinusTerm_apply]
    have hzero_q : ∀ q : Vec3,
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g (insertCoord i q x.1, x.2 - q) = 0 := fun q ↦ by
      have hnot : (insertCoord i q x.1, x.2 - q) ∉ annSet (n + 1) r R := fun hmem ↦
        hx ⟨annulusBox_mono hr hR ((insertCoord_mem_annulusBox_iff i r R q x.1).mp hmem.1).2,
          trivial⟩
      rw [hg _ hnot, mul_zero]
    simp_rw [hzero_q]; simp

/-- **Support Absorption ($L^2$ a.e.)**: if $g \in \mathrm{SectorHilbert}\,(n + 1)$ vanishes almost
everywhere outside $\mathrm{annulusBox}\,(n + 1)\, r\, R \times \mathbb{R}^3$ and $r' \le r$,
$R \le R'$, then $\hat A^{(r',R')-}_{n+1} g = \hat A^-_{n+1} g$ almost everywhere. -/
theorem cutoffAMinusLp_apply_ae_eq_aMinusSector {n : ℕ} {r r' R R' : ℝ}
    (hr : r' ≤ r) (hR : R ≤ R') {g : SectorHilbert (n + 1)}
    (hg : (annulusBox (n + 1) r R ×ˢ (Set.univ : Set Vec3)).indicator
      (g : ConfigSpace (n + 1) → ℂ) =ᵐ[volume] g) :
    cutoffAMinusLp n r' R' g =ᵐ[volume] aMinusSector n g := by
  set g₀ := (annSet (n + 1) r R).indicator (g : ConfigSpace (n + 1) → ℂ)
  calc (cutoffAMinusLp n r' R' g : ConfigSpace n → ℂ)
      =ᵐ[volume] cutoffAMinusFn n r' R' g := coeFn_cutoffAMinusLp n r' R' g
    _ =ᵐ[volume] cutoffAMinusFn n r' R' g₀ := cutoffAMinusFn_congr_ae r' R' hg.symm
    _ = aMinusSector n g₀ :=
        cutoffAMinusFn_eq_aMinusSector_of_support hr hR fun _ hy ↦ Set.indicator_of_notMem hy _
    _ =ᵐ[volume] aMinusSector n g := aMinusSector_congr_ae hg

/-- Pointwise decomposition of `ballBox` creation into `cutoffAPlusFn` plus the infrared strip
`ballBox \ annulusBox` (`main.tex` lines 2505–2528). -/
theorem indicator_ballBox_aPlusSector_eq_cutoffAPlusFn_add_diff
    (m : ℕ) (r R_m : ℝ) (g : ConfigSpace m → ℂ) :
    (ballBox (m + 1) R_m ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g) =
      cutoffAPlusFn m r R_m g +
        ((ballBox (m + 1) R_m \ annulusBox (m + 1) r R_m) ×ˢ
          (Set.univ : Set Vec3)).indicator (aPlusSector m g) := by
  ext x; by_cases hxB : x.1 ∈ ballBox (m + 1) R_m
  · by_cases hxA : x.1 ∈ annulusBox (m + 1) r R_m <;>
      simp [cutoffAPlusFn_apply, Set.indicator, hxB, hxA]
  · have hxnotA : x.1 ∉ annulusBox (m + 1) r R_m :=
      fun h ↦ hxB (annulusBox_subset_ballBox (m + 1) r R_m h)
    simp [cutoffAPlusFn_apply, Set.indicator, hxB, hxnotA]

private theorem ae_photon_coord_ne_zero (n : ℕ) :
    ∀ᵐ x : ConfigSpace n ∂volume, ∀ j : Fin n, x.1 j ≠ 0 := by
  induction n with
  | zero => exact Eventually.of_forall fun _ j ↦ Fin.elim0 j
  | succ m _ =>
    rw [eventually_all]; intro j; rw [ae_iff]
    have hpre : {x : ConfigSpace (m + 1) | ¬ x.1 j ≠ 0} =
        (fun x : ConfigSpace (m + 1) ↦ ((removeCoord j x.1, x.2 + x.1 j), x.1 j)) ⁻¹'
          ((Set.univ : Set (ConfigSpace m)) ×ˢ ({0} : Set Vec3)) := by ext x; simp
    rw [hpre, (measurePreserving_removeCoord_add_prod j).measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton (0 : Vec3))).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

/-- **Infrared Strip Vanishing** (`main.tex` lines 2505–2529): for $R_m > 1$ and
$g \in \mathrm{SectorHilbert}\, m$, the $L^2$ seminorm of $\hat A^+_m g$ restricted to the
infrared strip $(B_{R_m,3}^{m+1} \setminus (B_{R_m,3} \setminus B_{1/R_m^{a+1},3})^{m+1}) \times
\mathbb{R}^3$ converges to $0$ as $a \to \infty$. -/
theorem tendsto_eLpNorm_ballBox_diff_annulusBox_aPlusSector_nat
    {m : ℕ} {R_m : ℝ} (hR : 1 < R_m) (g : SectorHilbert m) :
    Tendsto
      (fun a : ℕ ↦ eLpNorm
        (((ballBox (m + 1) R_m \ annulusBox (m + 1) (1 / R_m ^ (a + 1)) R_m) ×ˢ
          (Set.univ : Set Vec3)).indicator (aPlusSector m g)) 2 volume)
      atTop (𝓝 0) := by
  set F : ConfigSpace (m + 1) → ℂ :=
    (ballBox (m + 1) R_m ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g)
  have hF_lp : MemLp F 2 volume := by
    rw [show F = cutoffAPlusFn m 0 R_m g by
      rw [cutoffAPlusFn_def, annulusBox_eq_ballBox_of_nonpos (m + 1) le_rfl R_m]]
    exact memLp_cutoffAPlusFn 0 R_m (Lp.memLp g)
  let S : ℕ → Set (ConfigSpace (m + 1)) := fun a ↦
    (ballBox (m + 1) R_m \ annulusBox (m + 1) (1 / R_m ^ (a + 1)) R_m) ×ˢ (Set.univ : Set Vec3)
  let f : ℕ → ConfigSpace (m + 1) → ℂ := fun a ↦ (S a).indicator (aPlusSector m g)
  have hf_eq_ind : ∀ a : ℕ, f a = (S a).indicator F := fun a ↦ by
    ext x; by_cases hx : x ∈ S a
    · have hxB : x ∈ ballBox (m + 1) R_m ×ˢ (Set.univ : Set Vec3) := ⟨hx.1.1, trivial⟩
      rw [Set.indicator_of_mem hx]; dsimp only [f, F]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxB]
    · simp [f, Set.indicator_of_notMem hx]
  have hf_lp : ∀ a : ℕ, MemLp (f a) 2 volume := fun a ↦ (hf_eq_ind a) ▸
    hF_lp.indicator (((measurableSet_ballBox (m + 1) R_m).diff
      (measurableSet_annulusBox (m + 1) (1 / R_m ^ (a + 1)) R_m)).prod
        MeasurableSet.univ).nullMeasurableSet
  have hinv_tendsto : Tendsto (fun a : ℕ ↦ 1 / R_m ^ (a + 1)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hR)).comp (tendsto_add_atTop_nat 1)).congr
        fun a ↦ by rw [Function.comp_apply, inv_pow, one_div]
  have hae_lim : ∀ᵐ x : ConfigSpace (m + 1) ∂volume,
      Tendsto (fun a : ℕ ↦ ‖f a x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_photon_coord_ne_zero (m + 1)] with x hx_ne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr fun j ↦
      (hinv_tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr (hx_ne j)))).mono fun _ ha ↦ ha.le]
      with a ha
    have hnotS : x ∉ S a := fun ⟨⟨hxB, hxA⟩, _⟩ ↦
      hxA ((mem_annulusBox_iff _ _ _ _).mpr fun j ↦ ⟨(mem_ballBox_iff _ _ _).mp hxB j, ha j⟩)
    simp [f, Set.indicator_of_notMem hnotS]
  have hint_tendsto : Tendsto (fun a : ℕ ↦ ∫ x : ConfigSpace (m + 1), ‖f a x‖ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖ ^ 2)
      (F := fun a x ↦ ‖f a x‖ ^ 2) (fun a ↦ (hf_lp a).aestronglyMeasurable.norm.pow 2)
      ((memLp_two_iff_integrable_sq_norm hF_lp.aestronglyMeasurable).mp hF_lp)
      (fun a ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hf_eq_ind a]
        have : ‖(S a).indicator F x‖ ≤ ‖F x‖ := norm_indicator_le_norm_self _ _; gcongr) hae_lim
  have ht := ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0).comp hint_tendsto
  rw [Function.comp_apply, Real.sqrt_zero, ENNReal.ofReal_zero] at ht
  refine ht.congr fun a ↦ ?_
  dsimp only [Function.comp_apply]
  rw [integral_norm_sq_of_memLp (hf_lp a), Real.sqrt_sq (norm_nonneg _),
    Lp.norm_toLp (f a) (hf_lp a), ENNReal.ofReal_toReal (hf_lp a).eLpNorm_lt_top.ne]

private theorem photon_coord_norm_le_config_norm {m : ℕ} (x : ConfigSpace m) (j : Fin m) :
    ‖x.1 j‖ ≤ ‖x‖ :=
  (norm_le_pi_norm x.1 j).trans (by rw [Prod.norm_def]; exact le_max_left _ _)

/-- Every continuous compactly supported function on `ConfigSpace m` belongs to
$L^2(\mathrm{ConfigSpace}\, m)$. -/
theorem memLp_of_continuous_hasCompactSupport {m : ℕ} {f : ConfigSpace m → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) : MemLp f 2 volume := by
  obtain ⟨C, hC⟩ := hf_supp.exists_bound_of_continuous hf_cont
  obtain ⟨R, _, hR_zero⟩ := hf_supp.exists_pos_le_norm
  set K : Set (ConfigSpace m) := Metric.closedBall 0 R
  have hdom : Integrable (K.indicator fun _ : ConfigSpace m ↦ max C 0 ^ 2) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
  refine hdom.mono' (hf_cont.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]; have : ‖f x‖ ≤ max C 0 := (hC x).trans (le_max_left C 0); gcongr
  · have hRx : R ≤ ‖x‖ := (not_le.mp (by simpa [K, dist_zero_right] using hx)).le
    rw [Set.indicator_of_notMem hx, hR_zero x hRx, norm_zero, sq, mul_zero]

/-- If $f : \mathrm{ConfigSpace}\,(m + 1) \to \mathbb{C}$ is continuous with compact support, then
its photon annihilation $\hat A^-_{m+1} f$ belongs to $L^2(\mathrm{ConfigSpace}\, m)$. -/
theorem memLp_aMinusSector_of_continuous_hasCompactSupport {m : ℕ}
    {f : ConfigSpace (m + 1) → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    MemLp (aMinusSector m f) 2 volume := by
  obtain ⟨R, _, hR_zero⟩ := hf_supp.exists_pos_le_norm
  have hsupp_ann : ∀ y : ConfigSpace (m + 1), y ∉ annSet (m + 1) 0 R → f y = 0 := fun y hy ↦ by
    rw [annSet, annulusBox_eq_ballBox_of_nonpos (m + 1) le_rfl R] at hy
    have hnotB : ¬ ∀ j : Fin (m + 1), ‖y.1 j‖ < R := fun h ↦
      hy ⟨(mem_ballBox_iff _ _ _).mpr h, trivial⟩
    push Not at hnotB; obtain ⟨j, hj⟩ := hnotB
    exact hR_zero y (hj.trans (photon_coord_norm_le_config_norm y j))
  rw [← cutoffAMinusFn_eq_aMinusSector_of_support le_rfl le_rfl hsupp_ann]
  exact memLp_cutoffAMinusFn 0 R (memLp_of_continuous_hasCompactSupport hf_cont hf_supp)

/-- Truncating $\hat A^+_m g$ ($g \in \mathrm{SectorHilbert}\, m$) to any bounded photon ball box
$B_{R',3}^{m+1} \times \mathbb{R}^3$ produces an $L^2$ function. -/
theorem memLp_indicator_ballBox_aPlusSector (m : ℕ) (R' : ℝ) (g : SectorHilbert m) :
    MemLp ((ballBox (m + 1) R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g)) 2 volume := by
  rw [← annulusBox_eq_ballBox_of_nonpos (m + 1) le_rfl R', ← cutoffAPlusFn_def]
  exact memLp_cutoffAPlusFn 0 R' (Lp.memLp g)

private theorem isAddHaarMeasure_volume_configSpace (m : ℕ) :
    (volume : Measure (ConfigSpace m)).IsAddHaarMeasure := by
  have hpi :=
    MeasureTheory.Measure.pi.isAddHaarMeasure (ι := Fin m) (fun _ ↦ (volume : Measure Vec3))
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact @MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _ _ _ _ _ _ _
    volume volume hpi inferInstance _ _ _

attribute [local instance] isAddHaarMeasure_volume_configSpace

private theorem isNegInvariant_volume_configSpace (m : ℕ) :
    (volume : Measure (ConfigSpace m)).IsNegInvariant :=
  ⟨by
    rw [Measure.neg_def, show (Neg.neg : ConfigSpace m → ConfigSpace m) = ((-1 : ℝ) • ·) from
      funext fun x ↦ (neg_one_smul ℝ x).symm,
      Measure.map_addHaar_smul (μ := (volume : Measure (ConfigSpace m))) (by norm_num)]
    simp⟩

attribute [local instance] isNegInvariant_volume_configSpace

private theorem regular_volume_configSpace (m : ℕ) :
    (volume : Measure (ConfigSpace m)).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume

attribute [local instance] regular_volume_configSpace

/-- **Smooth Compact-Support Density in Sector Hilbert Spaces** (`main.tex` Section 6, lines
1436–1438 & 1481): every $g \in \mathrm{SectorHilbert}\, m$ can be approximated within any
$\varepsilon > 0$ in $L^2$ norm by a smooth ($C^\infty$) compactly supported function $f$ whose
photon coordinates are supported strictly inside $B_{R,3}^m$ for some $R > 0$. -/
theorem exists_contDiff_hasCompactSupport_sectorHilbert_approx
    (m : ℕ) (g : SectorHilbert m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ConfigSpace m → ℂ) (R : ℝ),
      0 < R ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x : ConfigSpace m, (∃ j : Fin m, R ≤ ‖x.1 j‖) → f x = 0) ∧
      ∃ hf : MemLp f 2 volume, ‖hf.toLp f - g‖ < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g₀, hg₀_cs, hg₀_dist, hg₀_cont, hg₀_lp⟩ :=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr hε3).ne'
  obtain ⟨R₀, _, hR₀_zero⟩ := hg₀_cs.exists_pos_le_norm
  set K : Set (ConfigSpace m) := Metric.closedBall 0 (R₀ + 1)
  set K₂ : Set (ConfigSpace m) := Metric.closedBall 0 (R₀ + 2)
  set V_K : ℝ := ((volume : Measure (ConfigSpace m)) K).toReal
  set η : ℝ := (ε / 3) / (Real.sqrt V_K + 1); have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    ((ProperSpace.isCompact_closedBall (0 : ConfigSpace m)
      (R₀ + 2)).uniformContinuousOn_of_continuous hg₀_cont.continuousOn) η hη_pos
  let δ : ℝ := min δ₀ 1; have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  let φ : ContDiffBump (0 : ConfigSpace m) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let f : ConfigSpace m → ℂ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀
  have hf_smooth : ContDiff ℝ ∞ f :=
    HasCompactSupport.contDiff_convolution_left (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.hasCompactSupport_normed φ.contDiff_normed hg₀_cont.locallyIntegrable
  have hf_cs : HasCompactSupport f := HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ.hasCompactSupport_normed (μ := volume)) hg₀_cs
  have hf_lp := memLp_of_continuous_hasCompactSupport hf_smooth.continuous hf_cs
  have hf_zero_outside_K : ∀ x : ConfigSpace m, x ∉ K → f x = 0 := fun x hxK ↦ by
    by_contra hfx
    rcases Set.mem_add.mp (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hfx) with
      ⟨u, hu, v, hv, rfl⟩
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hu
    have hu1 : ‖u‖ < 1 := hu.trans_le (min_le_right δ₀ 1)
    have hvR₀ : ‖v‖ < R₀ := by by_contra hv_ge; exact hv (hR₀_zero v (not_lt.mp hv_ge))
    exact hxK (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_add_le u v])
  have hg₀_zero_outside_K : ∀ x : ConfigSpace m, x ∉ K → g₀ x = 0 := fun x hxK ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK; exact hR₀_zero x (by linarith)
  have hpw_dist : ∀ x : ConfigSpace m, ‖f x - g₀ x‖ ≤ η := fun x ↦ by
    rw [← dist_eq_norm]
    refine φ.dist_normed_convolution_le hg₀_cont.aestronglyMeasurable fun y hy ↦ ?_
    have hy_dist : dist y x < δ := by simpa [φ] using hy
    have hlt1 : ‖y - x‖ < 1 :=
      (by simpa [dist_eq_norm] using hy_dist : ‖y - x‖ < δ).trans_le (min_le_right _ _)
    by_cases hxK₁ : ‖x‖ ≤ R₀ + 1
    · have hxK₂ : x ∈ K₂ := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hyK₂ : y ∈ K₂ := by
        have h1 := norm_add_le x (y - x); rw [add_sub_cancel] at h1
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      exact (hδ₀ y hyK₂ x hxK₂ (hy_dist.trans_le (min_le_left _ _))).le
    · push Not at hxK₁
      have hy_ge : R₀ ≤ ‖y‖ := by
        have h1 := norm_sub_norm_le x (x - y); rw [sub_sub_cancel, norm_sub_rev] at h1; linarith
      rw [hR₀_zero y hy_ge, hR₀_zero x (by linarith), dist_self]; exact hη_pos.le
  have hconv_norm_le : ‖hf_lp.toLp f - hg₀_lp.toLp g₀‖ ≤ ε / 3 := by
    have hdom_K : Integrable (K.indicator fun _ : ConfigSpace m ↦ η ^ 2) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hsq_le : ‖hf_lp.toLp f - hg₀_lp.toLp g₀‖ ^ 2 ≤ (ε / 3) ^ 2 := by
      rw [← hf_lp.toLp_sub hg₀_lp, ← integral_norm_sq_of_memLp (hf_lp.sub hg₀_lp)]
      calc (∫ x : ConfigSpace m, ‖(f - g₀) x‖ ^ 2)
          ≤ ∫ x : ConfigSpace m, K.indicator (fun _ ↦ η ^ 2) x :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hdom_K
              (Eventually.of_forall fun x ↦ by
                dsimp only; by_cases hx : x ∈ K
                · rw [Set.indicator_of_mem hx, Pi.sub_apply]; have := hpw_dist x; gcongr
                · rw [Set.indicator_of_notMem hx, Pi.sub_apply, hf_zero_outside_K x hx,
                    hg₀_zero_outside_K x hx, sub_self, norm_zero, sq, mul_zero])
        _ = η ^ 2 * V_K := by
            rw [MeasureTheory.integral_indicator measurableSet_closedBall, setIntegral_const,
              smul_eq_mul, mul_comm, measureReal_def]
        _ ≤ η ^ 2 * (Real.sqrt V_K + 1) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
            have : V_K = Real.sqrt V_K ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
            nlinarith [Real.sqrt_nonneg V_K]
        _ = (ε / 3) ^ 2 := by
            dsimp [η]; have hne : Real.sqrt V_K + 1 ≠ 0 := by positivity
            field_simp [hne]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε3.le]; exact Real.sqrt_le_sqrt hsq_le
  have hg₀_norm_le : ‖hg₀_lp.toLp g₀ - g‖ ≤ ε / 3 := by
    rw [norm_sub_rev, ← Lp.toLp_coeFn g (Lp.memLp g), ← (Lp.memLp g).toLp_sub hg₀_lp, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_dist).trans_eq
      (ENNReal.toReal_ofReal hε3.le)
  refine ⟨f, R₀ + 2, by positivity, hf_smooth, hf_cs, fun x ⟨j, hj⟩ ↦ hf_zero_outside_K x ?_,
    hf_lp, ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hconv_norm_le hg₀_norm_le)).trans_lt (by linarith)⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le]
  linarith [photon_coord_norm_le_config_norm x j]

end Papers.arxiv_2311_12870
end
end
