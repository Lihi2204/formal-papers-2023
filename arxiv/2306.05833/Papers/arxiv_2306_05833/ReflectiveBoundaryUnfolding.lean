module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.ReflectiveFormulation3D
public import Papers.arxiv_2306_05833.UnfoldedOuterNormal

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reflected Boundary Change of Variables

Reflected boundary change-of-variables identity underlying Section 4 (Proposition 2
`\label{prop3}`, eqs. `\eqref{SEE1}` and `\eqref{REE1}`, compiled lines 349–408) of
Pironneau & Tournier (`arXiv:2306.05833v1`).

## Main declarations

- `integral_mirror_bdry_eq`: exact change-of-variables identity equating the spherical integral
  over `{ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ Γ₀}` of reflected boundary radiance to the
  `μHE[2]`-surface integral over `frontier Ω` parametrized by `mirrorBouncePoint n₀ d₀ x y`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

private lemma negPart_inner_div_norm_cubed_le
    {xRefl y u : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hyr₀ : r₀ ≤ ‖y - xRefl‖) (hu : ‖u‖ = 1) :
    negPart ⟪xRefl - y, u⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) ≤ r₀ ^ (-2 : ℝ) := by
  have hnp_le : negPart ⟪xRefl - y, u⟫_ℝ ≤ ‖y - xRefl‖ := by
    rw [negPart_def]; refine max_le (norm_nonneg _) ?_
    calc -⟪xRefl - y, u⟫_ℝ = ⟪y - xRefl, u⟫_ℝ := by rw [← inner_neg_left, neg_sub]
      _ ≤ ‖y - xRefl‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ‖y - xRefl‖ := by rw [hu, mul_one]
  have hpos_n : 0 < ‖y - xRefl‖ := hr₀.trans_le hyr₀
  calc negPart ⟪xRefl - y, u⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)
      ≤ ‖y - xRefl‖ / ‖y - xRefl‖ ^ (3 : ℕ) :=
        div_le_div_of_nonneg_right hnp_le (pow_nonneg hpos_n.le _)
    _ = ‖y - xRefl‖ ^ (-2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast ‖y - xRefl‖ 3, ← Real.rpow_neg hpos_n.le]
        conv_lhs => arg 1; rw [← Real.rpow_one ‖y - xRefl‖]
        rw [← Real.rpow_add hpos_n]; norm_num
    _ ≤ r₀ ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hr₀ hyr₀ (by norm_num)

private lemma frontier_dist_lower_bound
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hWo : IsOpen W)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ W) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ y ∈ frontier W, r₀ ≤ ‖y - x‖ := by
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hx)
  refine ⟨r₀, hr₀, fun y hy ↦ ?_⟩
  have hyW : y ∉ W := by have := hy.2; rwa [hWo.interior_eq] at this
  exact by_contra fun hlt ↦ hyW (hball0 (by simpa [mem_ball, dist_eq_norm] using hlt))

private lemma unfoldedDomain_setup
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (n₀ : UnitSphere 3) (d₀ : ℝ) :
    IsOpen (unfoldedDomain Ω n₀ d₀) ∧ Bornology.IsBounded (unfoldedDomain Ω n₀ d₀) ∧
      mirrorReflect n₀ d₀ x ∈ unfoldedDomain Ω n₀ d₀ :=
  ⟨isOpen_unfoldedDomain Ω n₀ d₀, isBounded_unfoldedDomain hΩb n₀ d₀,
    mem_unfoldedDomain_mirrorReflect hΩo n₀ d₀ hx⟩

private lemma integral_mirror_bdry_step_m
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : Convex ℝ W) (hWo : IsOpen W)
    (hWb : Bornology.IsBounded W) {xRefl : EuclideanSpace ℝ (Fin 3)} (hxRefl : xRefl ∈ W)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    {sb : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hsb_cont : Continuous sb)
    {χ_m : EuclideanSpace ℝ (Fin 3) → ℝ} (hχ_cont : Continuous χ_m)
    (hχ_range : ∀ y, 0 ≤ χ_m y ∧ χ_m y ≤ 1)
    {base : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hbase_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ base p.1 p.2)
    {M_base : ℝ}
    (hM_base : 0 ≤ M_base ∧ ∀ y ∈ closure W, ∀ ω' : UnitSphere 3, ‖base y ω'‖ ≤ M_base) :
    ∫ ω' : UnitSphere 3,
      K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (sb (backwardEntryPoint W xRefl ω')) *
        χ_m (backwardEntryPoint W xRefl ω') *
        base (backwardEntryPoint W xRefl ω') ω' ∂sphereMeasure 3 =
    ∫ y in frontier W,
      K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (sb y) * χ_m y *
        base y (radialDir y xRefl) *
        (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2] := by
  let μFW : Measure (EuclideanSpace ℝ (Fin 3)) := (μHE[2] : Measure _).restrict (frontier W)
  have hfinW : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier W) < ∞ := by
    simpa [finrank_euclideanSpace_fin] using
      hW.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hWo hWb
  have _ : IsFiniteMeasure μFW := ⟨by rw [Measure.restrict_apply_univ]; exact hfinW⟩
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hxRefl)
  have hdist_W : ∀ y ∈ frontier W, r₀ ≤ ‖y - xRefl‖ := by
    intro y hy
    have hyW : y ∉ W := by have := hy.2; rwa [hWo.interior_eq] at this
    exact by_contra fun hlt ↦ hyW (hball0 (by simpa [mem_ball, dist_eq_norm] using hlt))
  have hnorm_nW : ∀ᵐ y ∂μFW, ‖domainOuterNormal W y‖ = 1 :=
    ae_norm_domainOuterNormal_eq_one hW hWo
  have h_mn : ∀ n : ℕ,
      ∫ ω' : UnitSphere 3,
        (hK.isClosed.apprSeq n (sb (backwardEntryPoint W xRefl ω')) : ℝ) *
          χ_m (backwardEntryPoint W xRefl ω') *
          base (backwardEntryPoint W xRefl ω') ω' ∂sphereMeasure 3 =
      ∫ y in frontier W,
        (hK.isClosed.apprSeq n (sb y) : ℝ) * χ_m y * base y (radialDir y xRefl) *
          (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2] := by
    intro n
    have hF_mn : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
        (hK.isClosed.apprSeq n (sb p.1) : ℝ) * χ_m p.1 * base p.1 p.2 :=
      (((NNReal.continuous_coe.comp ((hK.isClosed.apprSeq n).continuous.comp hsb_cont)).comp
        continuous_fst).mul (hχ_cont.comp continuous_fst)).mul hbase_cont
    simpa only [mul_assoc] using
      integral_sphere_backwardEntryPoint_eq hW hWo hWb hxRefl
        (F := fun y ω' ↦ (hK.isClosed.apprSeq n (sb y) : ℝ) * χ_m y * base y ω') hF_mn
  have hlhs_lim : Tendsto (fun n ↦ ∫ ω' : UnitSphere 3,
      (hK.isClosed.apprSeq n (sb (backwardEntryPoint W xRefl ω')) : ℝ) *
        χ_m (backwardEntryPoint W xRefl ω') *
        base (backwardEntryPoint W xRefl ω') ω' ∂sphereMeasure 3) atTop
      (𝓝 (∫ ω' : UnitSphere 3,
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (sb (backwardEntryPoint W xRefl ω')) *
          χ_m (backwardEntryPoint W xRefl ω') *
          base (backwardEntryPoint W xRefl ω') ω' ∂sphereMeasure 3)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_base)
      (fun n ↦ (((NNReal.continuous_coe.comp ((hK.isClosed.apprSeq n).continuous.comp
        (hsb_cont.comp (continuous_backwardEntryPoint hW hWo hWb hxRefl)))).mul
        (hχ_cont.comp (continuous_backwardEntryPoint hW hWo hWb hxRefl))).mul
        (hbase_cont.comp ((continuous_backwardEntryPoint hW hWo hWb hxRefl).prodMk
          continuous_id))).aestronglyMeasurable)
      (integrable_const M_base)
      (fun n ↦ ae_of_all _ fun ω' ↦ by
        have hyW : backwardEntryPoint W xRefl ω' ∈ closure W :=
          (backwardEntryPoint_mem_frontier hW hWo hWb hxRefl ω').1
        have h0a : 0 ≤ (hK.isClosed.apprSeq n (sb (backwardEntryPoint W xRefl ω')) : ℝ) :=
          NNReal.coe_nonneg _
        have h1a : (hK.isClosed.apprSeq n (sb (backwardEntryPoint W xRefl ω')) : ℝ) ≤ 1 :=
          NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one _ n _)
        have h0b : 0 ≤ χ_m (backwardEntryPoint W xRefl ω') := (hχ_range _).1
        have h1b : χ_m (backwardEntryPoint W xRefl ω') ≤ 1 := (hχ_range _).2
        rw [norm_mul, norm_mul, Real.norm_of_nonneg h0a, Real.norm_of_nonneg h0b]
        calc _ ≤ 1 * 1 * M_base := mul_le_mul (mul_le_mul h1a h1b h0b zero_le_one)
              (hM_base.2 _ hyW ω') (norm_nonneg _) (by norm_num)
          _ = M_base := by ring)
      (ae_of_all _ fun ω' ↦ by
        have hlim := (NNReal.continuous_coe.tendsto _).comp
          (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hK.isClosed)
            (sb (backwardEntryPoint W xRefl ω')))
        have hlim' : Tendsto
            (fun n ↦ (hK.isClosed.apprSeq n (sb (backwardEntryPoint W xRefl ω')) : ℝ))
            atTop (𝓝 (K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
              (sb (backwardEntryPoint W xRefl ω')))) := by
          by_cases hmem : sb (backwardEntryPoint W xRefl ω') ∈ K
          · simp only [indicator_of_mem hmem, Pi.one_apply] at hlim ⊢; exact hlim
          · simp only [indicator_of_notMem hmem] at hlim ⊢; exact hlim
        exact (hlim'.mul_const _).mul_const _)
  have hrhs_lim : Tendsto (fun n ↦ ∫ y in frontier W,
      (hK.isClosed.apprSeq n (sb y) : ℝ) * χ_m y * base y (radialDir y xRefl) *
        (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2]) atTop
      (𝓝 (∫ y in frontier W,
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (sb y) * χ_m y *
          base y (radialDir y xRefl) *
          (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2])) := by
    have hw_meas : AEStronglyMeasurable
        (fun y ↦ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) μFW := by
      have haes_nW : AEStronglyMeasurable (domainOuterNormal W) μFW :=
        aestronglyMeasurable_domainOuterNormal hW hWo hWb
      have hinner_m : AEStronglyMeasurable
          (fun y ↦ ⟪xRefl - y, domainOuterNormal W y⟫_ℝ) μFW :=
        ((continuous_const.sub continuous_id).aestronglyMeasurable.restrict).inner haes_nW
      have hneg_m : AEStronglyMeasurable
          (fun y ↦ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ) μFW := by
        have heq : (fun y ↦ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ) =
            fun y ↦ max 0 (-⟪xRefl - y, domainOuterNormal W y⟫_ℝ) := funext fun _ ↦ negPart_def _
        rw [heq]; exact (continuous_const.max continuous_id.neg).comp_aestronglyMeasurable hinner_m
      have hden : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - xRefl‖ ^ (3 : ℕ) :=
        ((continuous_id.sub continuous_const).norm.pow 3).measurable
      exact hneg_m.mul (Measurable.aestronglyMeasurable (Measurable.inv hden))
    have hsub_ne : frontier W ⊆ ({xRefl}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun y hy (heq : y = xRefl) ↦
        absurd hxRefl (by have := hy.2; rwa [hWo.interior_eq, heq] at this)
    have hrad_m : AEStronglyMeasurable (fun y ↦ radialDir y xRefl) μFW := by
      have hcont : ContinuousOn (fun y ↦ radialDir y xRefl) ({xRefl}ᶜ : Set _) := by
        have hval : ContinuousOn (fun y ↦ (radialDir y xRefl).1) ({xRefl}ᶜ : Set _) :=
          (continuous_subtype_val.continuousOn.comp (continuousOn_radialDir xRefl)
            (mapsTo_univ _ _)).neg.congr fun _ hy ↦ radialDir_neg_eq hy
        rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
        exact hval.subtype_mk _
      exact (hcont.aestronglyMeasurable (measurableSet_singleton xRefl).compl).mono_measure
        (Measure.restrict_mono hsub_ne le_rfl)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_base * r₀ ^ (-2 : ℝ))
      (fun n ↦ by
        have h1_cont : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
            (hK.isClosed.apprSeq n (sb y) : ℝ) * χ_m y :=
          (NNReal.continuous_coe.comp ((hK.isClosed.apprSeq n).continuous.comp hsb_cont)).mul
            hχ_cont
        have h2 : AEStronglyMeasurable (fun y ↦ base y (radialDir y xRefl)) μFW :=
          hbase_cont.comp_aestronglyMeasurable
            ((Measurable.aestronglyMeasurable measurable_id).prodMk hrad_m)
        exact (h1_cont.aestronglyMeasurable.mul h2).mul hw_meas)
      (integrable_const _)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_frontier, hnorm_nW] with y hy hn1
        have hyr₀ : r₀ ≤ ‖y - xRefl‖ := hdist_W y hy
        have h0a : 0 ≤ (hK.isClosed.apprSeq n (sb y) : ℝ) := NNReal.coe_nonneg _
        have h1a : (hK.isClosed.apprSeq n (sb y) : ℝ) ≤ 1 :=
          NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one _ n _)
        have h0b : 0 ≤ χ_m y := (hχ_range y).1
        have h1b : χ_m y ≤ 1 := (hχ_range y).2
        have hw_nn : 0 ≤ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) :=
          div_nonneg (negPart_nonneg _) (pow_nonneg (norm_nonneg _) _)
        have hw_le : negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) ≤
            r₀ ^ (-2 : ℝ) :=
          negPart_inner_div_norm_cubed_le hr₀ hyr₀ hn1
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg h0a, Real.norm_of_nonneg h0b,
          Real.norm_of_nonneg hw_nn]
        have h11M : 0 ≤ 1 * 1 * M_base := mul_nonneg (mul_nonneg zero_le_one zero_le_one) hM_base.1
        calc _ ≤ (1 * 1 * M_base) * r₀ ^ (-2 : ℝ) :=
              mul_le_mul (mul_le_mul (mul_le_mul h1a h1b h0b zero_le_one)
                (hM_base.2 y hy.1 _) (norm_nonneg _) (mul_nonneg zero_le_one zero_le_one))
                hw_le hw_nn h11M
          _ = M_base * r₀ ^ (-2 : ℝ) := by ring)
      (ae_of_all _ fun y ↦ by
        have hlim := (NNReal.continuous_coe.tendsto _).comp
          (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hK.isClosed) (sb y))
        have hlim' : Tendsto (fun n ↦ (hK.isClosed.apprSeq n (sb y) : ℝ)) atTop
            (𝓝 (K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (sb y))) := by
          by_cases hmem : sb y ∈ K
          · simp only [indicator_of_mem hmem, Pi.one_apply] at hlim ⊢; exact hlim
          · simp only [indicator_of_notMem hmem] at hlim ⊢; exact hlim
        exact ((hlim'.mul_const _).mul_const _).mul_const _)
  simp_rw [h_mn] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

private def mirrorBdryBase (n₀ : UnitSphere 3) (d₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (ψ : UnitSphere 3 → ℝ) (y : EuclideanSpace ℝ (Fin 3)) (ω' : UnitSphere 3) : ℝ :=
  let sb := safeMirrorBouncePoint n₀ d₀ x y
  R sb (dirReflect n₀ ω') * Q y ω' *
    Real.exp (-(segmentOpticalDepth κ x sb + segmentOpticalDepth κ sb y)) *
    ψ (dirReflect n₀ ω')

private lemma continuous_mirrorBdryBase {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d₀)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ_cont : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {ψ : UnitSphere 3 → ℝ} (hψ_cont : Continuous ψ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
      mirrorBdryBase n₀ d₀ x κ R Q ψ p.1 p.2 := by
  have hsb_cont : Continuous (safeMirrorBouncePoint n₀ d₀ x) :=
    continuous_safeMirrorBouncePoint n₀ d₀ hx
  have hdir_cont : Continuous (dirReflect n₀) := continuous_dirReflect n₀
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
      R (safeMirrorBouncePoint n₀ d₀ x p.1) (dirReflect n₀ p.2) :=
    hR_cont.comp ((hsb_cont.comp continuous_fst).prodMk (hdir_cont.comp continuous_snd))
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
      Real.exp (-(segmentOpticalDepth κ x (safeMirrorBouncePoint n₀ d₀ x p.1) +
        segmentOpticalDepth κ (safeMirrorBouncePoint n₀ d₀ x p.1) p.1)) :=
    Real.continuous_exp.comp (((jointly_continuous_segmentOpticalDepth hκ_cont).comp
      (continuous_const.prodMk (hsb_cont.comp continuous_fst))).add
      ((jointly_continuous_segmentOpticalDepth hκ_cont).comp
        ((hsb_cont.comp continuous_fst).prodMk continuous_fst))).neg
  exact ((h1.mul hQ_cont).mul h2).mul (hψ_cont.comp (hdir_cont.comp continuous_snd))

private lemma continuous_mirrorBdryBase_comp {α : Type*} [TopologicalSpace α]
    {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d₀)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ_cont : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {ψ : UnitSphere 3 → ℝ} (hψ_cont : Continuous ψ)
    {f : α → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    {g : α → UnitSphere 3} (hg : Continuous g) :
    Continuous fun a ↦ mirrorBdryBase n₀ d₀ x κ R Q ψ (f a) (g a) := by
  have hsb_cont : Continuous (safeMirrorBouncePoint n₀ d₀ x) :=
    continuous_safeMirrorBouncePoint n₀ d₀ hx
  have hdir_cont : Continuous (dirReflect n₀) := continuous_dirReflect n₀
  have h1 : Continuous fun a ↦ R (safeMirrorBouncePoint n₀ d₀ x (f a)) (dirReflect n₀ (g a)) :=
    hR_cont.comp ((hsb_cont.comp hf).prodMk (hdir_cont.comp hg))
  have hQ' : Continuous fun a ↦ Q (f a) (g a) := hQ_cont.comp (hf.prodMk hg)
  have h2 : Continuous fun a ↦
      Real.exp (-(segmentOpticalDepth κ x (safeMirrorBouncePoint n₀ d₀ x (f a)) +
        segmentOpticalDepth κ (safeMirrorBouncePoint n₀ d₀ x (f a)) (f a))) :=
    Real.continuous_exp.comp (((jointly_continuous_segmentOpticalDepth hκ_cont).comp
      (continuous_const.prodMk (hsb_cont.comp hf))).add
      ((jointly_continuous_segmentOpticalDepth hκ_cont).comp
        ((hsb_cont.comp hf).prodMk hf))).neg
  exact ((h1.mul hQ').mul h2).mul (hψ_cont.comp (hdir_cont.comp hg))

private lemma aestronglyMeasurable_mirrorBdryBase_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d₀)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ_cont : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {ψ : UnitSphere 3 → ℝ} (hψ_cont : Continuous ψ)
    {f : α → EuclideanSpace ℝ (Fin 3)} (hf : AEStronglyMeasurable f μ)
    {g : α → UnitSphere 3} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a ↦ mirrorBdryBase n₀ d₀ x κ R Q ψ (f a) (g a)) μ := by
  have hsb_cont : Continuous (safeMirrorBouncePoint n₀ d₀ x) :=
    continuous_safeMirrorBouncePoint n₀ d₀ hx
  have hdir_cont : Continuous (dirReflect n₀) := continuous_dirReflect n₀
  have h1 : AEStronglyMeasurable
      (fun a ↦ R (safeMirrorBouncePoint n₀ d₀ x (f a)) (dirReflect n₀ (g a))) μ :=
    hR_cont.comp_aestronglyMeasurable
      ((hsb_cont.comp_aestronglyMeasurable hf).prodMk (hdir_cont.comp_aestronglyMeasurable hg))
  have hQ' : AEStronglyMeasurable (fun a ↦ Q (f a) (g a)) μ :=
    hQ_cont.comp_aestronglyMeasurable (hf.prodMk hg)
  have h2 : AEStronglyMeasurable (fun a ↦
      Real.exp (-(segmentOpticalDepth κ x (safeMirrorBouncePoint n₀ d₀ x (f a)) +
        segmentOpticalDepth κ (safeMirrorBouncePoint n₀ d₀ x (f a)) (f a)))) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (((jointly_continuous_segmentOpticalDepth hκ_cont).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk (hsb_cont.comp_aestronglyMeasurable hf))).add
        ((jointly_continuous_segmentOpticalDepth hκ_cont).comp_aestronglyMeasurable
          ((hsb_cont.comp_aestronglyMeasurable hf).prodMk hf))).neg
  exact ((h1.mul hQ').mul h2).mul
    (hψ_cont.comp_aestronglyMeasurable (hdir_cont.comp_aestronglyMeasurable hg))

private def mirrorBdryCutoff (n₀ : UnitSphere 3) (d₀ : ℝ) (m : ℕ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition ((d₀ - ⟪y, n₀.1⟫_ℝ) * ((m : ℝ) + 1))

private lemma continuous_mirrorBdryCutoff (n₀ : UnitSphere 3) (d₀ : ℝ) (m : ℕ) :
    Continuous (mirrorBdryCutoff n₀ d₀ m) :=
  Real.smoothTransition.continuous.comp
    ((continuous_const.sub (continuous_id.inner continuous_const)).mul continuous_const)

private lemma tendsto_mirrorBdryCutoff (n₀ : UnitSphere 3) (d₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun m ↦ mirrorBdryCutoff n₀ d₀ m y) atTop
      (𝓝 ({z : EuclideanSpace ℝ (Fin 3) | ⟪z, n₀.1⟫_ℝ < d₀}.indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ) y)) := by
  by_cases hyH : ⟪y, n₀.1⟫_ℝ < d₀
  · rw [indicator_of_mem hyH, Pi.one_apply]
    have hpos : 0 < d₀ - ⟪y, n₀.1⟫_ℝ := sub_pos.mpr hyH
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / (d₀ - ⟪y, n₀.1⟫_ℝ))) ?_
    intro m hm
    have hm1 : 1 / (d₀ - ⟪y, n₀.1⟫_ℝ) ≤ (m : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans hm (Nat.le_add_right m 1))
    rw [div_le_iff₀ hpos, mul_comm] at hm1
    exact Real.smoothTransition.one_of_one_le hm1
  · rw [indicator_of_notMem hyH]
    refine tendsto_const_nhds.congr fun m ↦ ?_
    symm; exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hyH)) (by positivity))

private lemma tendsto_mirrorBdryCutoff_mul2 {α : Type*} (n₀ : UnitSphere 3) (d₀ : ℝ)
    (a b : α → ℝ) (y : EuclideanSpace ℝ (Fin 3)) (u : α) :
    Tendsto (fun m ↦ a u * mirrorBdryCutoff n₀ d₀ m y * b u) atTop
      (𝓝 (a u * {z : EuclideanSpace ℝ (Fin 3) | ⟪z, n₀.1⟫_ℝ < d₀}.indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ) y * b u)) :=
  ((tendsto_mirrorBdryCutoff n₀ d₀ y).const_mul (a u)).mul_const (b u)

private lemma tendsto_mirrorBdryCutoff_mul3 (n₀ : UnitSphere 3) (d₀ : ℝ)
    (a b c : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun m ↦ a y * mirrorBdryCutoff n₀ d₀ m y * b y * c y) atTop
      (𝓝 (a y * {z : EuclideanSpace ℝ (Fin 3) | ⟪z, n₀.1⟫_ℝ < d₀}.indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ) y * b y * c y)) :=
  (((tendsto_mirrorBdryCutoff n₀ d₀ y).const_mul (a y)).mul_const (b y)).mul_const (c y)

private lemma integral_mirror_bdry_lhs_m
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ₀_sub : Γ₀ ⊆ frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ = d₀})
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (hW : Convex ℝ (unfoldedDomain Ω n₀ d₀))
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ_cont : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {ψ : UnitSphere 3 → ℝ} (hψ_cont : Continuous ψ)
    (h_refl : ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ Γ₀ →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKΓ : K ⊆ Γ₀) :
    Tendsto (fun m : ℕ ↦ ∫ ω' : UnitSphere 3,
      K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
        (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint (unfoldedDomain Ω n₀ d₀)
          (mirrorReflect n₀ d₀ x) ω')) *
        mirrorBdryCutoff n₀ d₀ m (backwardEntryPoint (unfoldedDomain Ω n₀ d₀)
          (mirrorReflect n₀ d₀ x) ω') *
        mirrorBdryBase n₀ d₀ x κ R Q ψ (backwardEntryPoint (unfoldedDomain Ω n₀ d₀)
          (mirrorReflect n₀ d₀ x) ω') ω' ∂sphereMeasure 3) atTop
      (𝓝 (∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ K},
        R (backwardEntryPoint Ω x ω) ω *
          Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
            (dirReflect n₀ ω) *
          Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
            segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
              (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)))) *
          ψ ω ∂sphereMeasure 3)) := by
  let W := unfoldedDomain Ω n₀ d₀
  let xRefl := mirrorReflect n₀ d₀ x
  obtain ⟨hWo, hWb, hxRefl⟩ := unfoldedDomain_setup hΩo hΩb hx n₀ d₀
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪z, n₀.1⟫_ℝ < d₀}
  let me : UnitSphere 3 ≃ᵐ UnitSphere 3 :=
    { toEquiv := (dirReflect_involutive n₀).toPerm
      measurable_toFun := (measurePreserving_dirReflect n₀).measurable
      measurable_invFun := (measurePreserving_dirReflect n₀).measurable }
  let DK : Set (UnitSphere 3) := {ω | backwardEntryPoint Ω x ω ∈ K}
  have hDK : MeasurableSet DK :=
    (continuous_backwardEntryPoint hΩ hΩo hΩb hx).measurable hK.measurableSet
  have hsb_cont : Continuous (safeMirrorBouncePoint n₀ d₀ x) :=
    continuous_safeMirrorBouncePoint n₀ d₀ (hΩ_lt x hx)
  obtain ⟨M_base, hM_base⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ closure W, ∀ ω' : UnitSphere 3,
        ‖mirrorBdryBase n₀ d₀ x κ R Q ψ y ω'‖ ≤ M := by
    have hcomp : IsCompact (closure W ×ˢ (Set.univ : Set (UnitSphere 3))) :=
      hWb.isCompact_closure.prod isCompact_univ
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_mirrorBdryBase (hΩ_lt x hx) hκ_cont hR_cont hQ_cont hψ_cont).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y hy ω' ↦ (hM (y, ω') ⟨hy, mem_univ _⟩).trans
      (le_max_left _ _)⟩
  have h_target : ∫ ω in DK,
      R (backwardEntryPoint Ω x ω) ω *
        Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
          (dirReflect n₀ ω) *
        Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
          segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
            (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)))) *
        ψ ω ∂sphereMeasure 3 =
      ∫ ω' : UnitSphere 3,
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
            (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω')) *
          H.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (backwardEntryPoint W xRefl ω') *
          mirrorBdryBase n₀ d₀ x κ R Q ψ (backwardEntryPoint W xRefl ω') ω' ∂sphereMeasure 3 := by
    rw [← integral_indicator hDK, ← (measurePreserving_dirReflect n₀).integral_comp' (f := me)]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    dsimp only; have hme : me ω' = dirReflect n₀ ω' := rfl; rw [hme]
    set ω := dirReflect n₀ ω'
    have hω'_eq : dirReflect n₀ ω = ω' := dirReflect_involutive n₀ ω'
    by_cases hω : ω ∈ DK
    · have hωΓ : backwardEntryPoint Ω x ω ∈ Γ₀ := hKΓ hω
      obtain ⟨hT_W, _, h_in_Ω⟩ :=
        mirror_ray_unfolding hΩ hΩo hΩb hΓ₀_sub hx hΩ_lt hW hωΓ (h_refl ω hωΓ)
      rw [hω'_eq] at hT_W h_in_Ω
      set x' := backwardEntryPoint Ω x ω; set s₁ := backwardExitTime Ω x ω
      set s₂ := boundaryExitTime Ω x' ω'
      have hs₁ : 0 < s₁ := backwardExitTime_pos hΩo hΩb hx ω
      have hs₂ : 0 < s₂ := by dsimp only [s₂, x']; rw [← hω'_eq]; exact h_refl ω hωΓ
      have hy_eq : backwardEntryPoint W xRefl ω' = boundaryEntryPoint Ω x' ω' := by
        have h1 := (h_in_Ω (s₂ / 2) ⟨half_pos hs₂, half_lt_self hs₂⟩).1
        have h3 : xRefl - s₁ • ω'.1 = x' := by
          have h4 := h1; rw [add_smul, ← sub_sub] at h4
          exact sub_left_inj.mp h4
        rw [backwardEntryPoint_def, hT_W, add_smul, ← sub_sub, h3, ← boundaryEntryPoint_def]
      have hy_lt : ⟪boundaryEntryPoint Ω x' ω', n₀.1⟫_ℝ < d₀ := by
        rw [boundaryEntryPoint_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          (hΓ₀_sub hωΓ).2]
        have hω'_pos : 0 < ⟪ω'.1, n₀.1⟫_ℝ := by
          rw [← hω'_eq, inner_dirReflect]
          have h1 : ⟪x - s₁ • ω.1, n₀.1⟫_ℝ = d₀ := by
            rw [← backwardEntryPoint_def]; exact (hΓ₀_sub hωΓ).2
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h1
          have hxlt : ⟪x, n₀.1⟫_ℝ < d₀ := hΩ_lt x hx; nlinarith
        nlinarith
      have hbp_x' : safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω') = x' := by
        rw [hy_eq, safeMirrorBouncePoint_eq_of_le n₀ d₀ (hΩ_lt x hx) hy_lt.le]
        have hseg : xRefl + (s₁ / (s₁ + s₂)) • (boundaryEntryPoint Ω x' ω' - xRefl) = x' := by
          have h1 := (h_in_Ω (s₂ / 2) ⟨half_pos hs₂, half_lt_self hs₂⟩).1
          have h3 : xRefl - s₁ • ω'.1 = x' := by
            have h4 := h1; rw [add_smul, ← sub_sub] at h4
            exact sub_left_inj.mp h4
          have h2 : boundaryEntryPoint Ω x' ω' = xRefl - (s₁ + s₂) • ω'.1 := by
            rw [boundaryEntryPoint_def]
            change x' - s₂ • ω'.1 = xRefl - (s₁ + s₂) • ω'.1
            rw [← h3, sub_sub, ← add_smul]
          rw [h2, sub_sub_cancel_left, smul_neg, smul_smul,
            show (s₁ / (s₁ + s₂)) * (s₁ + s₂) = s₁ by
              field_simp [(add_pos hs₁ hs₂).ne'],
            ← sub_eq_add_neg, h3]
        have hinner_seg :
            ⟪xRefl + (s₁ / (s₁ + s₂)) • (boundaryEntryPoint Ω x' ω' - xRefl), n₀.1⟫_ℝ = d₀ := by
          rw [hseg]; exact (hΓ₀_sub hωΓ).2
        rw [← eq_mirrorBouncePoint_of_mem_segment_hyperplane (hΩ_lt x hx) hy_lt hinner_seg, hseg]
      rw [indicator_of_mem hω, hy_eq, H.indicator_of_mem hy_lt, ← hy_eq, hbp_x',
        K.indicator_of_mem hω]
      simp only [Pi.one_apply, one_mul]; dsimp only [mirrorBdryBase]; rw [hbp_x', hy_eq, hω'_eq]
    · rw [indicator_of_notMem hω]; symm
      by_cases hyH : backwardEntryPoint W xRefl ω' ∈ H
      · rw [indicator_of_mem hyH]
        by_cases hmemK : safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω') ∈ K
        · exfalso
          set yW := backwardEntryPoint W xRefl ω'
          have hsb_eq : safeMirrorBouncePoint n₀ d₀ x yW = mirrorBouncePoint n₀ d₀ x yW :=
            safeMirrorBouncePoint_eq_of_le n₀ d₀ (hΩ_lt x hx) hyH.le
          have hx'_K : mirrorBouncePoint n₀ d₀ x yW ∈ K := hsb_eq ▸ hmemK
          have hx'_Γ : mirrorBouncePoint n₀ d₀ x yW ∈ Γ₀ := hKΓ hx'_K
          obtain ⟨t, ht, hseg⟩ := mirrorBouncePoint_mem_segment (hΩ_lt x hx) hyH
          have hxRefl_yW : xRefl ≠ yW := fun h ↦ by
            have hi := inner_mirrorReflect n₀ d₀ x
            rw [show mirrorReflect n₀ d₀ x = xRefl from rfl, h] at hi
            linarith [show ⟪yW, n₀.1⟫_ℝ < d₀ from hyH, hΩ_lt x hx]
          have hx'_xRefl : xRefl ≠ mirrorBouncePoint n₀ d₀ x yW := fun h ↦ by
            rw [hseg, left_eq_add, smul_eq_zero] at h
            rcases h with rfl | h0
            · exact lt_irrefl 0 ht.1
            · exact hxRefl_yW (sub_eq_zero.mp h0).symm
          have hdir_eq : radialDir yW xRefl = radialDir (mirrorBouncePoint n₀ d₀ x yW) xRefl := by
            refine Subtype.ext ?_
            have hdiff : xRefl - mirrorBouncePoint n₀ d₀ x yW = t • (xRefl - yW) := by
              rw [hseg]; module
            rw [coe_radialDir_of_ne hx'_xRefl, coe_radialDir_of_ne hxRefl_yW, hdiff, norm_smul,
              Real.norm_of_nonneg ht.1.le, mul_inv, smul_smul,
              show t⁻¹ * ‖xRefl - yW‖⁻¹ * t = ‖xRefl - yW‖⁻¹ by field_simp [ht.1.ne']]
          have hω'_rad : ω' = radialDir yW xRefl :=
            (radialDir_backwardEntryPoint_eq hW hWo hWb hxRefl ω').symm
          have hω_rad : ω = radialDir (mirrorBouncePoint n₀ d₀ x yW) x := by
            dsimp only [ω]; rw [hω'_rad, hdir_eq, dirReflect_radialDir n₀ d₀ hx'_xRefl,
              mirrorReflect_mirrorBouncePoint (hΩ_lt x hx) hyH, mirrorReflect_involutive n₀ d₀ x]
          have hbp_x : backwardEntryPoint Ω x ω = mirrorBouncePoint n₀ d₀ x yW := by
            rw [hω_rad]; exact backwardEntryPoint_radialDir_eq hΩ hΩo hΩb hx (hΓ₀_sub hx'_Γ).1
          exact hω (show ω ∈ DK by dsimp only [DK]; rw [mem_ofPred_eq, hbp_x]; exact hx'_K)
        · rw [indicator_of_notMem hmemK]; simp
      · rw [indicator_of_notMem hyH]; simp
  have hbp_m : Measurable (backwardEntryPoint W xRefl) :=
    (continuous_backwardEntryPoint hW hWo hWb hxRefl).measurable
  let F_m : ℕ → UnitSphere 3 → ℝ := fun m ω' ↦
    K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
      (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω')) *
    mirrorBdryCutoff n₀ d₀ m (backwardEntryPoint W xRefl ω') *
    mirrorBdryBase n₀ d₀ x κ R Q ψ (backwardEntryPoint W xRefl ω') ω'
  let f_lim : UnitSphere 3 → ℝ := fun ω' ↦
    K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
      (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω')) *
    H.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (backwardEntryPoint W xRefl ω') *
    mirrorBdryBase n₀ d₀ x κ R Q ψ (backwardEntryPoint W xRefl ω') ω'
  rw [h_target]
  change Tendsto (fun m ↦ ∫ ω' : UnitSphere 3, F_m m ω' ∂sphereMeasure 3) atTop
    (𝓝 (∫ ω' : UnitSphere 3, f_lim ω' ∂sphereMeasure 3))
  have hF_m : ∀ m : ℕ, AEStronglyMeasurable (F_m m) (sphereMeasure 3) := by
    intro m
    have hm1 : Measurable fun ω' : UnitSphere 3 ↦
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω')) :=
      Measurable.comp (measurable_const.indicator hK.measurableSet)
        (hsb_cont.measurable.comp hbp_m)
    have hm2 : Measurable fun ω' : UnitSphere 3 ↦
        mirrorBdryCutoff n₀ d₀ m (backwardEntryPoint W xRefl ω') :=
      (continuous_mirrorBdryCutoff n₀ d₀ m).measurable.comp hbp_m
    have hm3 : Continuous fun ω' : UnitSphere 3 ↦
        mirrorBdryBase n₀ d₀ x κ R Q ψ (backwardEntryPoint W xRefl ω') ω' :=
      continuous_mirrorBdryBase_comp (hΩ_lt x hx) hκ_cont hR_cont hQ_cont hψ_cont
        (continuous_backwardEntryPoint hW hWo hWb hxRefl) continuous_id
    exact ((Measurable.aestronglyMeasurable hm1).mul
      (Measurable.aestronglyMeasurable hm2)).mul hm3.aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (F := F_m) (f := f_lim)
    (fun _ ↦ M_base) hF_m
    (integrable_const M_base)
    (fun m ↦ ae_of_all _ fun ω' ↦ by
      dsimp only [F_m]
      have hyW : backwardEntryPoint W xRefl ω' ∈ closure W :=
        (backwardEntryPoint_mem_frontier hW hWo hWb hxRefl ω').1
      have h0a : 0 ≤ K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω')) := by
        by_cases hmem : safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω') ∈ K <;>
          simp [hmem]
      have h1a : K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω')) ≤ 1 := by
        by_cases hmem : safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω') ∈ K <;>
          simp [hmem]
      have h0b : 0 ≤ mirrorBdryCutoff n₀ d₀ m (backwardEntryPoint W xRefl ω') :=
        Real.smoothTransition.nonneg _
      have h1b : mirrorBdryCutoff n₀ d₀ m (backwardEntryPoint W xRefl ω') ≤ 1 :=
        Real.smoothTransition.le_one _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h0a, Real.norm_of_nonneg h0b]
      calc _ ≤ 1 * 1 * M_base := mul_le_mul (mul_le_mul h1a h1b h0b zero_le_one)
            (hM_base.2 (backwardEntryPoint W xRefl ω') hyW ω') (norm_nonneg _) (by norm_num)
        _ = M_base := by ring)
    (ae_of_all _ fun ω' ↦
      tendsto_mirrorBdryCutoff_mul2 n₀ d₀
        (fun u : UnitSphere 3 ↦ K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl u)))
        (fun u : UnitSphere 3 ↦ mirrorBdryBase n₀ d₀ x κ R Q ψ
          (backwardEntryPoint W xRefl u) u)
        (backwardEntryPoint W xRefl ω') ω')

private lemma integral_mirror_bdry_compact_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ₀_sub : Γ₀ ⊆ frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ = d₀})
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (hW : Convex ℝ (unfoldedDomain Ω n₀ d₀))
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ_cont : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {ψ : UnitSphere 3 → ℝ} (hψ_cont : Continuous ψ)
    (h_refl : ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ Γ₀ →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKΓ : K ⊆ Γ₀) :
    ∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ K},
      R (backwardEntryPoint Ω x ω) ω *
        Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
          (dirReflect n₀ ω) *
        Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
          segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
            (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)))) *
        ψ ω ∂sphereMeasure 3 =
    ∫ y in frontier Ω,
      K.indicator (fun x' ↦
        R x' (radialDir x' x) * Q y (radialDir y x') *
          (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
            (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
          ψ (radialDir x' x))
        (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2] := by
  let W := unfoldedDomain Ω n₀ d₀
  let xRefl := mirrorReflect n₀ d₀ x
  obtain ⟨hWo, hWb, hxRefl⟩ := unfoldedDomain_setup hΩo hΩb hx n₀ d₀
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪z, n₀.1⟫_ℝ < d₀}
  have hH_open : IsOpen H := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  let μFW : Measure (EuclideanSpace ℝ (Fin 3)) := (μHE[2] : Measure _).restrict (frontier W)
  have hfinW : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier W) < ∞ := by
    simpa [finrank_euclideanSpace_fin] using
      hW.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hWo hWb
  have _ : IsFiniteMeasure μFW := ⟨by rw [Measure.restrict_apply_univ]; exact hfinW⟩
  obtain ⟨r₀, hr₀, hdist_W⟩ := frontier_dist_lower_bound hWo hxRefl
  have hnorm_nW : ∀ᵐ y ∂μFW, ‖domainOuterNormal W y‖ = 1 :=
    ae_norm_domainOuterNormal_eq_one hW hWo
  have hsb_cont : Continuous (safeMirrorBouncePoint n₀ d₀ x) :=
    continuous_safeMirrorBouncePoint n₀ d₀ (hΩ_lt x hx)
  obtain ⟨M_base, hM_base⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ closure W, ∀ ω' : UnitSphere 3,
        ‖mirrorBdryBase n₀ d₀ x κ R Q ψ y ω'‖ ≤ M := by
    have hcomp : IsCompact (closure W ×ˢ (Set.univ : Set (UnitSphere 3))) :=
      hWb.isCompact_closure.prod isCompact_univ
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_mirrorBdryBase (hΩ_lt x hx) hκ_cont hR_cont hQ_cont hψ_cont).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y hy ω' ↦ (hM (y, ω') ⟨hy, mem_univ _⟩).trans
      (le_max_left _ _)⟩
  have hstep_m : ∀ m : ℕ,
      ∫ ω' : UnitSphere 3,
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
            (safeMirrorBouncePoint n₀ d₀ x (backwardEntryPoint W xRefl ω')) *
          mirrorBdryCutoff n₀ d₀ m (backwardEntryPoint W xRefl ω') *
          mirrorBdryBase n₀ d₀ x κ R Q ψ (backwardEntryPoint W xRefl ω') ω' ∂sphereMeasure 3 =
      ∫ y in frontier W,
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (safeMirrorBouncePoint n₀ d₀ x y) *
          mirrorBdryCutoff n₀ d₀ m y *
          mirrorBdryBase n₀ d₀ x κ R Q ψ y (radialDir y xRefl) *
          (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2] :=
    fun m ↦ integral_mirror_bdry_step_m hW hWo hWb hxRefl hK hsb_cont
      (continuous_mirrorBdryCutoff n₀ d₀ m)
      (fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (continuous_mirrorBdryBase (hΩ_lt x hx) hκ_cont hR_cont hQ_cont hψ_cont) hM_base
  have hlhs_m := integral_mirror_bdry_lhs_m hΩ hΩo hΩb hx hΓ₀_sub hΩ_lt hW hκ_cont hR_cont
    hQ_cont hψ_cont h_refl hK hKΓ
  have hrhs_m : Tendsto (fun m ↦ ∫ y in frontier W,
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (safeMirrorBouncePoint n₀ d₀ x y) *
          mirrorBdryCutoff n₀ d₀ m y *
          mirrorBdryBase n₀ d₀ x κ R Q ψ y (radialDir y xRefl) *
          (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2]) atTop
        (𝓝 (∫ y in frontier Ω,
          K.indicator (fun x' ↦
            R x' (radialDir x' x) * Q y (radialDir y x') *
              (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
              ψ (radialDir x' x))
            (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2])) := by
      have hw_meas : AEStronglyMeasurable
          (fun y ↦ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) μFW := by
        have haes_nW : AEStronglyMeasurable (domainOuterNormal W) μFW :=
          aestronglyMeasurable_domainOuterNormal hW hWo hWb
        have hinner_m : AEStronglyMeasurable
            (fun y ↦ ⟪xRefl - y, domainOuterNormal W y⟫_ℝ) μFW :=
          ((continuous_const.sub continuous_id).aestronglyMeasurable.restrict).inner haes_nW
        have hnegp : AEStronglyMeasurable
            (fun y ↦ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ) μFW := by
          have heq : (fun y ↦ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ) =
              fun y ↦ max 0 (-⟪xRefl - y, domainOuterNormal W y⟫_ℝ) :=
            funext fun _ ↦ negPart_def _
          rw [heq]
          exact (continuous_const.max continuous_id.neg).comp_aestronglyMeasurable hinner_m
        have hden : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - xRefl‖ ^ (3 : ℕ) :=
          ((continuous_id.sub continuous_const).norm.pow 3).measurable
        exact hnegp.mul (Measurable.aestronglyMeasurable (Measurable.inv hden))
      have hsub_ne : frontier W ⊆ ({xRefl}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
        fun y hy (heq : y = xRefl) ↦
          absurd hxRefl (by have := hy.2; rwa [hWo.interior_eq, heq] at this)
      have hrad_m : AEStronglyMeasurable (fun y ↦ radialDir y xRefl) μFW := by
        have hcont : ContinuousOn (fun y ↦ radialDir y xRefl) ({xRefl}ᶜ : Set _) := by
          have hval : ContinuousOn (fun y ↦ (radialDir y xRefl).1) ({xRefl}ᶜ : Set _) :=
            (continuous_subtype_val.continuousOn.comp (continuousOn_radialDir xRefl)
              (mapsTo_univ _ _)).neg.congr fun _ hy ↦ radialDir_neg_eq hy
          rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
          exact hval.subtype_mk _
        exact (hcont.aestronglyMeasurable (measurableSet_singleton xRefl).compl).mono_measure
          (Measure.restrict_mono hsub_ne le_rfl)
      let G_m : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun m y ↦
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (safeMirrorBouncePoint n₀ d₀ x y) *
          mirrorBdryCutoff n₀ d₀ m y *
          mirrorBdryBase n₀ d₀ x κ R Q ψ y (radialDir y xRefl) *
          (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ))
      let g_lim : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
        K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (safeMirrorBouncePoint n₀ d₀ x y) *
          H.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) y *
          mirrorBdryBase n₀ d₀ x κ R Q ψ y (radialDir y xRefl) *
          (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ))
      have hG_m : ∀ m : ℕ, AEStronglyMeasurable (G_m m) μFW := by
        intro m
        have hm1 : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
            K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (safeMirrorBouncePoint n₀ d₀ x y) :=
          Measurable.comp (measurable_const.indicator hK.measurableSet) hsb_cont.measurable
        have h1 : AEStronglyMeasurable
            (fun y ↦ K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
              (safeMirrorBouncePoint n₀ d₀ x y) * mirrorBdryCutoff n₀ d₀ m y) μFW :=
          (Measurable.aestronglyMeasurable hm1).mul
            (continuous_mirrorBdryCutoff n₀ d₀ m).aestronglyMeasurable
        have h2 : AEStronglyMeasurable
            (fun y ↦ mirrorBdryBase n₀ d₀ x κ R Q ψ y (radialDir y xRefl)) μFW :=
          aestronglyMeasurable_mirrorBdryBase_comp (hΩ_lt x hx) hκ_cont hR_cont hQ_cont hψ_cont
            (Measurable.aestronglyMeasurable measurable_id) hrad_m
        exact (h1.mul h2).mul hw_meas
      have hrhs_limW : Tendsto (fun m ↦ ∫ y in frontier W, G_m m y ∂μHE[2]) atTop
          (𝓝 (∫ y in frontier W, g_lim y ∂μHE[2])) :=
        tendsto_integral_of_dominated_convergence (F := G_m) (f := g_lim)
          (fun _ ↦ M_base * r₀ ^ (-2 : ℝ)) hG_m
          (integrable_const _)
          (fun m ↦ by
            dsimp only [G_m]
            filter_upwards [ae_restrict_mem measurableSet_frontier, hnorm_nW] with y hy hn1
            have hyr₀ : r₀ ≤ ‖y - xRefl‖ := hdist_W y hy
            have h0a : 0 ≤ K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
                (safeMirrorBouncePoint n₀ d₀ x y) := by
              by_cases hmem : safeMirrorBouncePoint n₀ d₀ x y ∈ K <;> simp [hmem]
            have h1a : K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
                (safeMirrorBouncePoint n₀ d₀ x y) ≤ 1 := by
              by_cases hmem : safeMirrorBouncePoint n₀ d₀ x y ∈ K <;> simp [hmem]
            have h0b : 0 ≤ mirrorBdryCutoff n₀ d₀ m y := Real.smoothTransition.nonneg _
            have h1b : mirrorBdryCutoff n₀ d₀ m y ≤ 1 := Real.smoothTransition.le_one _
            have hw_nn : 0 ≤ negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) :=
              div_nonneg (negPart_nonneg _) (pow_nonneg (norm_nonneg _) _)
            have hw_le : negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) ≤
                r₀ ^ (-2 : ℝ) :=
              negPart_inner_div_norm_cubed_le hr₀ hyr₀ hn1
            rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg h0a, Real.norm_of_nonneg h0b,
              Real.norm_of_nonneg hw_nn]
            have h11M : 0 ≤ 1 * 1 * M_base :=
              mul_nonneg (mul_nonneg zero_le_one zero_le_one) hM_base.1
            calc _ ≤ (1 * 1 * M_base) * r₀ ^ (-2 : ℝ) :=
                  mul_le_mul (mul_le_mul (mul_le_mul h1a h1b h0b zero_le_one)
                    (hM_base.2 y hy.1 (radialDir y xRefl)) (norm_nonneg _) (by norm_num))
                    hw_le hw_nn h11M
              _ = M_base * r₀ ^ (-2 : ℝ) := by ring)
          (ae_of_all _ fun y ↦
            tendsto_mirrorBdryCutoff_mul3 n₀ d₀
              (fun z ↦ K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
                (safeMirrorBouncePoint n₀ d₀ x z))
              (fun z ↦ mirrorBdryBase n₀ d₀ x κ R Q ψ z (radialDir z xRefl))
              (fun z ↦ negPart ⟪xRefl - z, domainOuterNormal W z⟫_ℝ / ‖z - xRefl‖ ^ (3 : ℕ)) y)
      have h_id_W_Ω : ∫ y in frontier W, g_lim y ∂μHE[2] =
          ∫ y in frontier Ω,
            K.indicator (fun x' ↦
              R x' (radialDir x' x) * Q y (radialDir y x') *
                (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                  (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
                Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
                ψ (radialDir x' x))
              (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2] := by
        dsimp only [g_lim]
        have hW_restrict : ∫ y in frontier W,
            K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (safeMirrorBouncePoint n₀ d₀ x y) *
              H.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) y *
              mirrorBdryBase n₀ d₀ x κ R Q ψ y (radialDir y xRefl) *
              (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2] =
            ∫ y in frontier W ∩ H,
              K.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (safeMirrorBouncePoint n₀ d₀ x y) *
                mirrorBdryBase n₀ d₀ x κ R Q ψ y (radialDir y xRefl) *
                (negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ)) ∂μHE[2] := by
          rw [← integral_indicator measurableSet_frontier,
            ← integral_indicator (measurableSet_frontier.inter hH_open.measurableSet)]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          by_cases hyH : y ∈ H
          · by_cases hyF : y ∈ frontier W <;> simp [hyF, hyH]
          · have hyF : y ∉ frontier W ∩ H := fun h ↦ hyH h.2
            simp [hyH, hyF]
        have hΩ_restrict : ∫ y in frontier Ω,
            K.indicator (fun x' ↦
              R x' (radialDir x' x) * Q y (radialDir y x') *
                (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                  (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
                Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
                ψ (radialDir x' x))
              (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2] =
            ∫ y in frontier Ω ∩ H,
              K.indicator (fun x' ↦
                R x' (radialDir x' x) * Q y (radialDir y x') *
                  (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                    (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
                  Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
                  ψ (radialDir x' x))
                (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2] := by
          rw [← integral_indicator measurableSet_frontier,
            ← integral_indicator (measurableSet_frontier.inter hH_open.measurableSet)]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          by_cases hyF : y ∈ frontier Ω
          · have hy_cl : ⟪y, n₀.1⟫_ℝ ≤ d₀ :=
              closure_minimal (fun z hz ↦ (hΩ_lt z hz).le)
                (isClosed_le (continuous_id.inner continuous_const) continuous_const) hyF.1
            by_cases hyH : y ∈ H
            · simp [hyF, hyH]
            · have hy_eq_d₀ : ⟪y, n₀.1⟫_ℝ = d₀ := le_antisymm hy_cl (le_of_not_gt hyH)
              have hmb_eq_y : mirrorBouncePoint n₀ d₀ x y = y := by
                rw [mirrorBouncePoint_def, hy_eq_d₀]
                have hden : 2 * d₀ - ⟪x, n₀.1⟫_ℝ - d₀ ≠ 0 := by linarith [hΩ_lt x hx]
                rw [show (d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - d₀) = 1 by
                  rw [div_eq_one_iff_eq hden]; ring, one_smul, add_sub_cancel]
              have hyFH : y ∉ frontier Ω ∩ H := fun h ↦ hyH h.2
              by_cases hmemK : y ∈ K
              · simp [hyF, hyFH, hmb_eq_y, hmemK]
              · simp [hyF, hyFH, hmb_eq_y, hmemK]
          · have hyFH : y ∉ frontier Ω ∩ H := fun h ↦ hyF h.1
            simp [hyF, hyFH]
        rw [hW_restrict, hΩ_restrict, frontier_unfoldedDomain_inter_halfSpace hΩ hΩo hx hΩ_lt]
        refine integral_congr_ae ?_
        filter_upwards [ae_domainOuterNormal_unfoldedDomain_eq hΩ hΩo hΩb hx hΩ_lt hW,
          ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)] with y hn_eq hyFH
        have hyH : y ∈ H := hyFH.2
        have hsb_eq : safeMirrorBouncePoint n₀ d₀ x y = mirrorBouncePoint n₀ d₀ x y :=
          safeMirrorBouncePoint_eq_of_le n₀ d₀ (hΩ_lt x hx) hyH.le
        rw [hsb_eq]
        by_cases hmemK : mirrorBouncePoint n₀ d₀ x y ∈ K
        · simp only [indicator_of_mem hmemK, Pi.one_apply, one_mul]
          set x' := mirrorBouncePoint n₀ d₀ x y
          obtain ⟨t, ht, hseg⟩ := mirrorBouncePoint_mem_segment (hΩ_lt x hx) hyH
          have h1t : 0 < 1 - t := sub_pos.mpr ht.2
          have hx'y_vec : x' - y = (1 - t) • (xRefl - y) := by
            dsimp only [x', xRefl]; rw [hseg]; module
          have hxRefly_vec : xRefl - y = (1 - t)⁻¹ • (x' - y) := by
            rw [hx'y_vec, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
          have hnorm_xRefly : ‖y - xRefl‖ = (1 - t)⁻¹ * ‖x' - y‖ := by
            rw [norm_sub_rev, hxRefly_vec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
          have hlen_xRefly : ‖y - xRefl‖ = ‖x - x'‖ + ‖x' - y‖ := by
            rw [norm_sub_rev, ← brokenRayLength_eq_mirrorDist (hΩ_lt x hx) hyH]
          have hnp_eq : negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ =
              (1 - t)⁻¹ * negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ := by
            rw [hn_eq, hxRefly_vec, inner_smul_left, RCLike.conj_to_real, negPart_def, negPart_def]
            have hinv : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr h1t.le
            by_cases hle : ⟪x' - y, domainOuterNormal Ω y⟫_ℝ ≤ 0
            · have hle' : (1 - t)⁻¹ * ⟪x' - y, domainOuterNormal Ω y⟫_ℝ ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hinv hle
              rw [max_eq_right (neg_nonneg.mpr hle), max_eq_right (neg_nonneg.mpr hle')]; ring
            · push Not at hle
              have hgt' : 0 < (1 - t)⁻¹ * ⟪x' - y, domainOuterNormal Ω y⟫_ℝ :=
                mul_pos (inv_pos.mpr h1t) hle
              rw [max_eq_left (neg_nonpos.mpr hle.le), max_eq_left (neg_nonpos.mpr hgt'.le),
                mul_zero]
          have hweight : negPart ⟪xRefl - y, domainOuterNormal W y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) =
              negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ)) := by
            have hcube : ‖y - xRefl‖ ^ (3 : ℕ) =
                ((1 - t)⁻¹ * ‖x' - y‖) * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) := by
              calc ‖y - xRefl‖ ^ (3 : ℕ) = ‖y - xRefl‖ * ‖y - xRefl‖ ^ (2 : ℕ) := by ring
                _ = ((1 - t)⁻¹ * ‖x' - y‖) * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) := by
                    conv_lhs => arg 1; rw [hnorm_xRefly]
                    rw [hlen_xRefly]
            rw [hnp_eq, hcube]
            have hinv_ne : (1 - t)⁻¹ ≠ 0 := inv_ne_zero h1t.ne'
            field_simp [hinv_ne]
          have hdir_right : radialDir y xRefl = radialDir y x' :=
            (radialDir_right_mirrorBouncePoint (hΩ_lt x hx) hyH).symm
          have hdir_left : dirReflect n₀ (radialDir y xRefl) = radialDir x' x := by
            change dirReflect n₀ (radialDir y (mirrorReflect n₀ d₀ x)) = radialDir x' x
            exact (radialDir_left_mirrorBouncePoint (hΩ_lt x hx) hyH).symm
          dsimp only [mirrorBdryBase]
          rw [hsb_eq, ← hdir_right, hdir_left, hweight]; ring
        · rw [indicator_of_notMem hmemK, indicator_of_notMem hmemK]; simp only [zero_mul]
      rwa [h_id_W_Ω] at hrhs_limW
  dsimp only [W, xRefl] at hstep_m
  simp_rw [hstep_m] at hlhs_m
  exact tendsto_nhds_unique hlhs_m hrhs_m

/-- Scalar unfolded boundary change-of-variables identity for a single planar mirror patch `Γ₀`. -/
theorem integral_mirror_bdry_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ₀_sub : Γ₀ ⊆ frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ = d₀})
    (hΓ₀_meas : MeasurableSet Γ₀) (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (hW : Convex ℝ (unfoldedDomain Ω n₀ d₀))
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ_cont : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {ψ : UnitSphere 3 → ℝ} (hψ_cont : Continuous ψ)
    (h_refl : ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ Γ₀ →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)) :
    ∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ Γ₀},
      R (backwardEntryPoint Ω x ω) ω *
        Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
          (dirReflect n₀ ω) *
        Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
          segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
            (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)))) *
        ψ ω ∂sphereMeasure 3 =
    ∫ y in frontier Ω,
      (Γ₀).indicator (fun x' ↦
        R x' (radialDir x' x) * Q y (radialDir y x') *
          (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
            (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
          ψ (radialDir x' x))
        (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2] := by
  let W := unfoldedDomain Ω n₀ d₀
  let xRefl := mirrorReflect n₀ d₀ x
  obtain ⟨hWo, hWb, hxRefl⟩ := unfoldedDomain_setup hΩo hΩb hx n₀ d₀
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪z, n₀.1⟫_ℝ < d₀}
  have hH_open : IsOpen H := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  let μF : Measure (EuclideanSpace ℝ (Fin 3)) := (μHE[2] : Measure _).restrict (frontier Ω)
  have hfinΩ : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier Ω) < ∞ := by
    simpa [finrank_euclideanSpace_fin] using
      hΩ.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hΩo hΩb
  have _ : IsFiniteMeasure μF := ⟨by rw [Measure.restrict_apply_univ]; exact hfinΩ⟩
  obtain ⟨r₀, hr₀, hdist_W⟩ := frontier_dist_lower_bound hWo hxRefl
  have hnorm_nΩ : ∀ᵐ y ∂μF, ‖domainOuterNormal Ω y‖ = 1 :=
    ae_norm_domainOuterNormal_eq_one hΩ hΩo
  have hdirReflect_cont : Continuous (dirReflect n₀) := continuous_dirReflect n₀
  have hmb_m : Measurable (mirrorBouncePoint n₀ d₀ x) := by
    have heq : mirrorBouncePoint n₀ d₀ x = fun y ↦ mirrorReflect n₀ d₀ x +
        ((d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ)) •
          (y - mirrorReflect n₀ d₀ x) := funext (mirrorBouncePoint_def n₀ d₀ x)
    rw [heq]
    have hcoef : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
        (d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ) :=
      Measurable.div measurable_const
        (Measurable.sub measurable_const (continuous_id.inner continuous_const).measurable)
    exact Measurable.add measurable_const
      (Measurable.smul (f := fun y : EuclideanSpace ℝ (Fin 3) ↦
        (d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ))
        (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ y - mirrorReflect n₀ d₀ x)
        hcoef (Measurable.sub measurable_id measurable_const))
  let μ_push : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (sphereMeasure 3).map (backwardEntryPoint Ω x)
  have hfin_push : μ_push Set.univ < ∞ := by
    rw [Measure.map_apply (continuous_backwardEntryPoint hΩ hΩo hΩb hx).measurable
      MeasurableSet.univ, preimage_univ]
    exact measure_lt_top (sphereMeasure 3) Set.univ
  let μ_push_mb : Measure (EuclideanSpace ℝ (Fin 3)) := μF.map (mirrorBouncePoint n₀ d₀ x)
  have hfin_push_mb : μ_push_mb Set.univ < ∞ := by
    rw [Measure.map_apply hmb_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    exact hfinΩ
  let μ_tot : Measure (EuclideanSpace ℝ (Fin 3)) := μF + μ_push + μ_push_mb
  have _ : IsFiniteMeasure μ_tot := ⟨by
    simp only [μ_tot, add_apply]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨by rw [Measure.restrict_apply_univ]; exact hfinΩ, hfin_push⟩,
        hfin_push_mb⟩⟩
  have _ : μ_tot.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ_tot
  have hex_K : ∀ j : ℕ, ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      K ⊆ Γ₀ ∧ IsCompact K ∧ μ_tot (Γ₀ \ K) < ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun j ↦
    hΓ₀_meas.exists_isCompact_sdiff_lt (measure_ne_top μ_tot Γ₀) (by positivity)
  choose K_seq hK_sub hK_comp hK_lt using hex_K
  let C_seq : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ ⋃ i ∈ Finset.range (j + 1), K_seq i
  have hC_sub : ∀ j, C_seq j ⊆ Γ₀ := fun j ↦ iUnion₂_subset fun i _ ↦ hK_sub i
  have hC_comp : ∀ j, IsCompact (C_seq j) := fun j ↦
    (Finset.finite_toSet _).isCompact_biUnion fun i _ ↦ hK_comp i
  have hC_mono : Monotone C_seq := fun a b hab ↦
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hab 1))
  have hC_null : μ_tot (Γ₀ \ ⋃ j, C_seq j) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε.toReal)
    have hsub : Γ₀ \ (⋃ m, C_seq m) ⊆ Γ₀ \ K_seq j := by
      refine sdiff_subset_sdiff_right ?_
      exact (subset_biUnion_of_mem (Finset.self_mem_range_succ j)).trans (subset_iUnion C_seq j)
    have hlt_j : μ_tot (Γ₀ \ K_seq j) < ε := by
      rcases eq_top_or_lt_top ε with rfl | hε_top
      · exact (hK_lt j).trans_le le_top
      · refine (hK_lt j).trans ?_
        have hpos_j : 0 < (j : ℝ) + 1 := by positivity
        have hgt : 1 / ((j : ℝ) + 1) < ε.toReal := by
          rw [div_lt_iff₀ hpos_j, mul_comm, ← div_lt_iff₀ (ENNReal.toReal_pos hε.ne' hε_top.ne)]
          linarith
        rw [← ENNReal.ofReal_toReal hε_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hε_top.ne)).mpr hgt
    exact ((measure_mono hsub).trans hlt_j.le).trans (by simp)
  have hC_ae_mb : ∀ᵐ y ∂μF,
      Tendsto (fun j ↦ (C_seq j).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (mirrorBouncePoint n₀ d₀ x y)) atTop
        (𝓝 (Γ₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (mirrorBouncePoint n₀ d₀ x y))) := by
    have hnull_mb : μ_push_mb (Γ₀ \ ⋃ j, C_seq j) = 0 := by
      have hle : μ_push_mb (Γ₀ \ ⋃ j, C_seq j) ≤ μ_tot (Γ₀ \ ⋃ j, C_seq j) := by
        simp only [μ_tot, add_apply]; exact le_add_self
      exact le_antisymm (hle.trans hC_null.le) bot_le
    have hae_mb : ∀ᵐ z ∂μ_push_mb,
        Tendsto (fun j ↦ (C_seq j).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) z) atTop
          (𝓝 (Γ₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) z)) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull_mb] with z hz
      by_cases hyΓ : z ∈ Γ₀
      · have hyU : z ∈ ⋃ j, C_seq j := by_contra fun hnot ↦ hz ⟨hyΓ, hnot⟩
        obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hyU
        rw [indicator_of_mem hyΓ, Pi.one_apply]
        refine tendsto_atTop_of_eventually_const (i₀ := j₀) fun j hj ↦ ?_
        rw [indicator_of_mem (hC_mono hj hj₀), Pi.one_apply]
      · rw [indicator_of_notMem hyΓ]
        exact tendsto_const_nhds.congr fun j ↦
          (indicator_of_notMem (fun h ↦ hyΓ (hC_sub j h)) (1 : EuclideanSpace ℝ (Fin 3) → ℝ)).symm
    exact ae_of_ae_map hmb_m.aemeasurable hae_mb
  have hC_ae_sph : ∀ᵐ ω ∂sphereMeasure 3,
      Tendsto (fun j ↦ (C_seq j).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (backwardEntryPoint Ω x ω)) atTop
        (𝓝 (Γ₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (backwardEntryPoint Ω x ω))) := by
    have hnull_push : μ_push (Γ₀ \ ⋃ j, C_seq j) = 0 := by
      have hle : μ_push (Γ₀ \ ⋃ j, C_seq j) ≤ μ_tot (Γ₀ \ ⋃ j, C_seq j) := by
        simp only [μ_tot, add_apply]; exact le_add_self.trans le_self_add
      exact le_antisymm (hle.trans hC_null.le) bot_le
    have hae_push : ∀ᵐ y ∂μ_push,
        Tendsto (fun j ↦ (C_seq j).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) y) atTop
          (𝓝 (Γ₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) y)) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull_push] with y hy
      by_cases hyΓ : y ∈ Γ₀
      · have hyU : y ∈ ⋃ j, C_seq j := by_contra fun hnot ↦ hy ⟨hyΓ, hnot⟩
        obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hyU
        rw [indicator_of_mem hyΓ, Pi.one_apply]
        refine tendsto_atTop_of_eventually_const (i₀ := j₀) fun j hj ↦ ?_
        rw [indicator_of_mem (hC_mono hj hj₀), Pi.one_apply]
      · rw [indicator_of_notMem hyΓ]
        exact tendsto_const_nhds.congr fun j ↦
          (indicator_of_notMem (fun h ↦ hyΓ (hC_sub j h)) (1 : EuclideanSpace ℝ (Fin 3) → ℝ)).symm
    exact ae_of_ae_map (continuous_backwardEntryPoint hΩ hΩo hΩb hx).measurable.aemeasurable
      hae_push
  let f_sph : UnitSphere 3 → ℝ := fun ω ↦
    R (backwardEntryPoint Ω x ω) ω *
      Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
        (dirReflect n₀ ω) *
      Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
        segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
          (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)))) *
      ψ ω
  have hbp1_meas : Measurable (backwardEntryPoint Ω x) :=
    (continuous_backwardEntryPoint hΩ hΩo hΩb hx).measurable
  have hbp1_cl_meas : Measurable fun ω : UnitSphere 3 ↦
      (⟨backwardEntryPoint Ω x ω,
        (backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx ω).1⟩ : closure Ω) :=
    ((continuous_backwardEntryPoint hΩ hΩo hΩb hx).subtype_mk _).measurable
  have hbp2_meas : Measurable fun ω : UnitSphere 3 ↦
      boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) := by
    have heq : (fun ω : UnitSphere 3 ↦
        boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)) =
        fun ω ↦ backwardEntryPoint Ω x ω -
          boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) •
            (dirReflect n₀ ω).1 := funext fun _ ↦ boundaryEntryPoint_def _ _ _
    rw [heq]
    have ht_m : Measurable fun ω : UnitSphere 3 ↦
        boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) :=
      Measurable.comp (measurable_boundaryExitTime_on_closure hΩ hΩo hΩb)
        (Measurable.prodMk hbp1_cl_meas hdirReflect_cont.measurable)
    exact Measurable.sub hbp1_meas
      (Measurable.smul (f := fun ω : UnitSphere 3 ↦
          boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
        (g := fun ω : UnitSphere 3 ↦ (dirReflect n₀ ω).1)
        ht_m (Measurable.comp measurable_subtype_coe hdirReflect_cont.measurable))
  have hf_sph_meas : AEStronglyMeasurable f_sph (sphereMeasure 3) := by
    have h1 : Measurable fun ω : UnitSphere 3 ↦ R (backwardEntryPoint Ω x ω) ω :=
      Measurable.comp hR_cont.measurable (Measurable.prodMk hbp1_meas measurable_id)
    have h2 : Measurable fun ω : UnitSphere 3 ↦
        Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
          (dirReflect n₀ ω) :=
      Measurable.comp hQ_cont.measurable (Measurable.prodMk hbp2_meas hdirReflect_cont.measurable)
    have h3 : Measurable fun ω : UnitSphere 3 ↦
        Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
          segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
            (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)))) := by
      have hseg_m : Measurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            segmentOpticalDepth κ p.1 p.2) :=
        (jointly_continuous_segmentOpticalDepth hκ_cont).measurable
      exact Real.continuous_exp.measurable.comp
        (continuous_neg.measurable.comp
          (Measurable.add
            (Measurable.comp
              (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                segmentOpticalDepth κ p.1 p.2)
              hseg_m (Measurable.prodMk measurable_const hbp1_meas))
            (Measurable.comp
              (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                segmentOpticalDepth κ p.1 p.2)
              hseg_m (Measurable.prodMk hbp1_meas hbp2_meas))))
    exact Measurable.aestronglyMeasurable
      (Measurable.mul (Measurable.mul (Measurable.mul h1 h2) h3) hψ_cont.measurable)
  obtain ⟨M_sph, hM_sph⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : UnitSphere 3, ‖f_sph ω‖ ≤ M := by
    have hcomp1 : IsCompact (closure Ω ×ˢ (Set.univ : Set (UnitSphere 3))) :=
      hΩb.isCompact_closure.prod isCompact_univ
    have hcomp2 : IsCompact (closure Ω ×ˢ closure Ω) :=
      hΩb.isCompact_closure.prod hΩb.isCompact_closure
    obtain ⟨MR, hMR⟩ := hcomp1.exists_bound_of_continuousOn hR_cont.continuousOn
    obtain ⟨MQ, hMQ⟩ := hcomp1.exists_bound_of_continuousOn hQ_cont.continuousOn
    have hexp_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-(segmentOpticalDepth κ x p.1 + segmentOpticalDepth κ p.1 p.2)) :=
      Real.continuous_exp.comp (((jointly_continuous_segmentOpticalDepth hκ_cont).comp
        (continuous_const.prodMk continuous_fst)).add
        (jointly_continuous_segmentOpticalDepth hκ_cont)).neg
    obtain ⟨ME, hME⟩ := hcomp2.exists_bound_of_continuousOn hexp_cont.continuousOn
    obtain ⟨Mψ, hMψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
    let M : ℝ := max MR 0 * max MQ 0 * max ME 0 * max Mψ 0
    refine ⟨M, by positivity, fun ω ↦ ?_⟩
    have hx'cl : backwardEntryPoint Ω x ω ∈ closure Ω :=
      (backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx ω).1
    have hycl : boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) ∈ closure Ω :=
      boundaryEntryPoint_mem_closure_of_mem_closure hΩb hx'cl (dirReflect n₀ ω)
    have hR_le : ‖R (backwardEntryPoint Ω x ω) ω‖ ≤ max MR 0 :=
      (hMR (backwardEntryPoint Ω x ω, ω) ⟨hx'cl, mem_univ _⟩).trans (le_max_left MR 0)
    have hQ_le : ‖Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
        (dirReflect n₀ ω)‖ ≤ max MQ 0 :=
      (hMQ (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω),
        dirReflect n₀ ω) ⟨hycl, mem_univ _⟩).trans (le_max_left MQ 0)
    have hE_le : ‖Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
        segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
          (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))))‖ ≤ max ME 0 :=
      (hME (backwardEntryPoint Ω x ω,
        boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
        ⟨hx'cl, hycl⟩).trans (le_max_left ME 0)
    have hψ_le : ‖ψ ω‖ ≤ max Mψ 0 := (hMψ ω (mem_univ _)).trans (le_max_left Mψ 0)
    dsimp only [f_sph, M]
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul hR_le hQ_le (norm_nonneg _) (le_max_right _ _))
      hE_le (norm_nonneg _) (by positivity)) hψ_le (norm_nonneg _) (by positivity)
  have hlhs_j : Tendsto (fun j ↦ ∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ C_seq j},
      f_sph ω ∂sphereMeasure 3) atTop
      (𝓝 (∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ Γ₀},
        f_sph ω ∂sphereMeasure 3)) := by
    have hD_meas : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet S →
        MeasurableSet {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ S} := fun S hS ↦
      hbp1_meas hS
    simp_rw [← integral_indicator (hD_meas _ (hC_comp _).measurableSet),
      ← integral_indicator (hD_meas Γ₀ hΓ₀_meas)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_sph)
      (fun j ↦ hf_sph_meas.indicator (hD_meas _ (hC_comp j).measurableSet))
      (integrable_const M_sph)
      (fun j ↦ ae_of_all _ fun ω ↦ by
        by_cases hmem : backwardEntryPoint Ω x ω ∈ C_seq j
        · simp only [mem_ofPred_eq, hmem, indicator_of_mem]; exact hM_sph.2 ω
        · simp [hmem, hM_sph.1])
      (by
        filter_upwards [hC_ae_sph] with ω hlim
        have hcongr : (fun j ↦ ({ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ C_seq j}).indicator
            f_sph ω) = fun j ↦ (C_seq j).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
              (backwardEntryPoint Ω x ω) * f_sph ω := funext fun j ↦ by
          by_cases hmem : backwardEntryPoint Ω x ω ∈ C_seq j <;> simp [hmem]
        have hlim' : Tendsto (fun j ↦ (C_seq j).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
            (backwardEntryPoint Ω x ω) * f_sph ω) atTop
            (𝓝 (Γ₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
              (backwardEntryPoint Ω x ω) * f_sph ω)) :=
          hlim.mul_const _
        rw [hcongr]
        convert hlim' using 2
        by_cases hmem : backwardEntryPoint Ω x ω ∈ Γ₀ <;> simp [hmem])
  let f_bdry : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    let x' := mirrorBouncePoint n₀ d₀ x y
    R x' (radialDir x' x) * Q y (radialDir y x') *
      (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
        (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
      Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
      ψ (radialDir x' x)
  have hf_bdry_meas : AEStronglyMeasurable f_bdry μF := by
    have hrad_m : ∀ (a b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        Measurable a → Measurable b → Measurable fun y ↦ radialDir (a y) (b y) := by
      intro a b ha hb
      classical
      have hm : Measurable fun y ↦ ‖b y - a y‖⁻¹ • (b y - a y) :=
        Measurable.smul (f := fun y ↦ ‖b y - a y‖⁻¹) (g := fun y ↦ b y - a y)
          (Measurable.inv (Measurable.norm (Measurable.sub hb ha)))
          (Measurable.sub hb ha)
      have hset : MeasurableSet {y | b y = a y} := measurableSet_eq_fun hb ha
      have hpw' : Measurable (Set.piecewise {y | b y = a y}
          (fun _ : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.single 0 1)
          (fun y ↦ ‖b y - a y‖⁻¹ • (b y - a y))) :=
        measurable_const.piecewise hset hm
      have hval : Measurable fun y ↦ (radialDir (a y) (b y)).1 := by
        have heq : (fun y ↦ (radialDir (a y) (b y)).1) =
            Set.piecewise {y | b y = a y}
              (fun _ : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.single 0 1)
              (fun y ↦ ‖b y - a y‖⁻¹ • (b y - a y)) := by
          ext y; by_cases hy : b y = a y
          · simp [Set.piecewise, hy, coe_radialDir_self]
          · simp [Set.piecewise, hy]
        rwa [heq]
      exact Measurable.subtype_mk hval
    have haes_nΩ : AEStronglyMeasurable (domainOuterNormal Ω) μF :=
      aestronglyMeasurable_domainOuterNormal hΩ hΩo hΩb
    have hR_m : Measurable fun y ↦
        R (mirrorBouncePoint n₀ d₀ x y) (radialDir (mirrorBouncePoint n₀ d₀ x y) x) :=
      Measurable.comp hR_cont.measurable
        (Measurable.prodMk hmb_m (hrad_m _ _ hmb_m measurable_const))
    have hQ_m : Measurable fun y ↦ Q y (radialDir y (mirrorBouncePoint n₀ d₀ x y)) :=
      Measurable.comp hQ_cont.measurable
        (Measurable.prodMk measurable_id (hrad_m _ _ measurable_id hmb_m))
    have hw_m : AEStronglyMeasurable (fun y ↦
        negPart ⟪mirrorBouncePoint n₀ d₀ x y - y, domainOuterNormal Ω y⟫_ℝ /
          (‖mirrorBouncePoint n₀ d₀ x y - y‖ *
            (‖x - mirrorBouncePoint n₀ d₀ x y‖ +
              ‖mirrorBouncePoint n₀ d₀ x y - y‖) ^ (2 : ℕ))) μF := by
      have hinner : AEStronglyMeasurable
          (fun y ↦ ⟪mirrorBouncePoint n₀ d₀ x y - y, domainOuterNormal Ω y⟫_ℝ) μF :=
        (Measurable.aestronglyMeasurable (Measurable.sub hmb_m measurable_id)).inner haes_nΩ
      have hnum : AEStronglyMeasurable
          (fun y ↦ negPart ⟪mirrorBouncePoint n₀ d₀ x y - y, domainOuterNormal Ω y⟫_ℝ) μF := by
        have heq : (fun y ↦ negPart ⟪mirrorBouncePoint n₀ d₀ x y - y, domainOuterNormal Ω y⟫_ℝ) =
            fun y ↦ max 0 (-⟪mirrorBouncePoint n₀ d₀ x y - y, domainOuterNormal Ω y⟫_ℝ) :=
          funext fun _ ↦ negPart_def _
        rw [heq]; exact (continuous_const.max continuous_id.neg).comp_aestronglyMeasurable hinner
      have hden : Measurable fun y ↦ ‖mirrorBouncePoint n₀ d₀ x y - y‖ *
          (‖x - mirrorBouncePoint n₀ d₀ x y‖ +
            ‖mirrorBouncePoint n₀ d₀ x y - y‖) ^ (2 : ℕ) :=
        Measurable.mul (Measurable.norm (Measurable.sub hmb_m measurable_id))
          (Measurable.pow_const
            (Measurable.add (Measurable.norm (Measurable.sub measurable_const hmb_m))
              (Measurable.norm (Measurable.sub hmb_m measurable_id))) 2)
      exact hnum.mul (Measurable.aestronglyMeasurable (Measurable.inv hden))
    have hE_m : Measurable fun y ↦
        Real.exp (-(segmentOpticalDepth κ x (mirrorBouncePoint n₀ d₀ x y) +
          segmentOpticalDepth κ (mirrorBouncePoint n₀ d₀ x y) y)) := by
      have hseg_m : Measurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            segmentOpticalDepth κ p.1 p.2) :=
        (jointly_continuous_segmentOpticalDepth hκ_cont).measurable
      exact Real.continuous_exp.measurable.comp
        (continuous_neg.measurable.comp
          (Measurable.add
            (Measurable.comp
              (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                segmentOpticalDepth κ p.1 p.2)
              hseg_m (Measurable.prodMk measurable_const hmb_m))
            (Measurable.comp
              (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                segmentOpticalDepth κ p.1 p.2)
              hseg_m (Measurable.prodMk hmb_m measurable_id))))
    have hψ_m : Measurable fun y ↦ ψ (radialDir (mirrorBouncePoint n₀ d₀ x y) x) :=
      Measurable.comp hψ_cont.measurable (hrad_m _ _ hmb_m measurable_const)
    exact ((((Measurable.aestronglyMeasurable (Measurable.mul hR_m hQ_m)).mul hw_m).mul
      (Measurable.aestronglyMeasurable hE_m)).mul (Measurable.aestronglyMeasurable hψ_m))
  obtain ⟨M_bdry, hM_bdry⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ y ∂μF, ‖Γ₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
        (mirrorBouncePoint n₀ d₀ x y) * f_bdry y‖ ≤ M := by
    have hcomp1 : IsCompact (closure Ω ×ˢ (Set.univ : Set (UnitSphere 3))) :=
      hΩb.isCompact_closure.prod isCompact_univ
    have hcomp2 : IsCompact (closure Ω ×ˢ closure Ω) :=
      hΩb.isCompact_closure.prod hΩb.isCompact_closure
    obtain ⟨MR, hMR⟩ := hcomp1.exists_bound_of_continuousOn hR_cont.continuousOn
    obtain ⟨MQ, hMQ⟩ := hcomp1.exists_bound_of_continuousOn hQ_cont.continuousOn
    have hexp_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-(segmentOpticalDepth κ x p.1 + segmentOpticalDepth κ p.1 p.2)) :=
      Real.continuous_exp.comp (((jointly_continuous_segmentOpticalDepth hκ_cont).comp
        (continuous_const.prodMk continuous_fst)).add
        (jointly_continuous_segmentOpticalDepth hκ_cont)).neg
    obtain ⟨ME, hME⟩ := hcomp2.exists_bound_of_continuousOn hexp_cont.continuousOn
    obtain ⟨Mψ, hMψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
    let M : ℝ := max MR 0 * max MQ 0 * r₀ ^ (-2 : ℝ) * max ME 0 * max Mψ 0
    refine ⟨M, by positivity, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_frontier, hnorm_nΩ] with y hy hn1
    by_cases hx'Γ : mirrorBouncePoint n₀ d₀ x y ∈ Γ₀
    · simp only [indicator_of_mem hx'Γ, Pi.one_apply, one_mul]
      set x' := mirrorBouncePoint n₀ d₀ x y
      have hy_cl : ⟪y, n₀.1⟫_ℝ ≤ d₀ :=
        closure_minimal (fun z hz ↦ (hΩ_lt z hz).le)
          (isClosed_le (continuous_id.inner continuous_const) continuous_const) hy.1
      by_cases hyH : y ∈ H
      · have hyFW : y ∈ frontier W := by
          have hmem : y ∈ frontier W ∩ H := by
            rw [frontier_unfoldedDomain_inter_halfSpace hΩ hΩo hx hΩ_lt]; exact ⟨hy, hyH⟩
          exact hmem.1
        have hyr₀ : r₀ ≤ ‖y - xRefl‖ := hdist_W y hyFW
        obtain ⟨t, ht, hseg⟩ := mirrorBouncePoint_mem_segment (hΩ_lt x hx) hyH
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hx'y_vec : x' - y = (1 - t) • (xRefl - y) := by dsimp only [x']; rw [hseg]; module
        have hxRefly_vec : xRefl - y = (1 - t)⁻¹ • (x' - y) := by
          rw [hx'y_vec, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
        have hnorm_xRefly : ‖y - xRefl‖ = (1 - t)⁻¹ * ‖x' - y‖ := by
          rw [norm_sub_rev, hxRefly_vec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
        have hlen_xRefly : ‖y - xRefl‖ = ‖x - x'‖ + ‖x' - y‖ := by
          rw [norm_sub_rev, ← brokenRayLength_eq_mirrorDist (hΩ_lt x hx) hyH]
        have hnp_eq : negPart ⟪xRefl - y, domainOuterNormal Ω y⟫_ℝ =
            (1 - t)⁻¹ * negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ := by
          rw [hxRefly_vec, inner_smul_left, RCLike.conj_to_real, negPart_def, negPart_def]
          have hinv : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr h1t.le
          by_cases hle : ⟪x' - y, domainOuterNormal Ω y⟫_ℝ ≤ 0
          · have hle' : (1 - t)⁻¹ * ⟪x' - y, domainOuterNormal Ω y⟫_ℝ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hinv hle
            rw [max_eq_right (neg_nonneg.mpr hle), max_eq_right (neg_nonneg.mpr hle')]; ring
          · push Not at hle
            have hgt' : 0 < (1 - t)⁻¹ * ⟪x' - y, domainOuterNormal Ω y⟫_ℝ :=
              mul_pos (inv_pos.mpr h1t) hle
            rw [max_eq_left (neg_nonpos.mpr hle.le), max_eq_left (neg_nonpos.mpr hgt'.le), mul_zero]
        have hw_eq : negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
              (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ)) =
            negPart ⟪xRefl - y, domainOuterNormal Ω y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) := by
          have hcube : ‖y - xRefl‖ ^ (3 : ℕ) =
              ((1 - t)⁻¹ * ‖x' - y‖) * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) := by
            calc ‖y - xRefl‖ ^ (3 : ℕ) = ‖y - xRefl‖ * ‖y - xRefl‖ ^ (2 : ℕ) := by ring
              _ = ((1 - t)⁻¹ * ‖x' - y‖) * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) := by
                  conv_lhs => arg 1; rw [hnorm_xRefly]
                  rw [hlen_xRefly]
          rw [hnp_eq, hcube]
          have hinv_ne : (1 - t)⁻¹ ≠ 0 := inv_ne_zero h1t.ne'
          field_simp [hinv_ne]
        have hw_nn : 0 ≤ negPart ⟪xRefl - y, domainOuterNormal Ω y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) :=
          div_nonneg (negPart_nonneg _) (pow_nonneg (norm_nonneg _) _)
        have hw_le : negPart ⟪xRefl - y, domainOuterNormal Ω y⟫_ℝ / ‖y - xRefl‖ ^ (3 : ℕ) ≤
            r₀ ^ (-2 : ℝ) :=
          negPart_inner_div_norm_cubed_le hr₀ hyr₀ hn1
        have hx'cl : x' ∈ closure Ω := (hΓ₀_sub hx'Γ).1.1
        have hR_le : ‖R x' (radialDir x' x)‖ ≤ max MR 0 :=
          (hMR (x', radialDir x' x) ⟨hx'cl, mem_univ _⟩).trans (le_max_left MR 0)
        have hQ_le : ‖Q y (radialDir y x')‖ ≤ max MQ 0 :=
          (hMQ (y, radialDir y x') ⟨hy.1, mem_univ _⟩).trans (le_max_left MQ 0)
        have hE_le : ‖Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y))‖ ≤
            max ME 0 :=
          (hME (x', y) ⟨hx'cl, hy.1⟩).trans (le_max_left ME 0)
        have hψ_le : ‖ψ (radialDir x' x)‖ ≤ max Mψ 0 :=
          (hMψ (radialDir x' x) (mem_univ _)).trans (le_max_left Mψ 0)
        dsimp only [f_bdry, M]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hw_eq, Real.norm_of_nonneg hw_nn]
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hR_le hQ_le (norm_nonneg _)
          (le_max_right _ _)) hw_le hw_nn (by positivity)) hE_le (norm_nonneg _)
          (by positivity)) hψ_le (norm_nonneg _) (by positivity)
      · have hy_eq_d₀ : ⟪y, n₀.1⟫_ℝ = d₀ := le_antisymm hy_cl (le_of_not_gt hyH)
        have hx'_eq_y : x' = y := by
          dsimp only [x']; rw [mirrorBouncePoint_def, hy_eq_d₀]
          have hden : 2 * d₀ - ⟪x, n₀.1⟫_ℝ - d₀ ≠ 0 := by linarith [hΩ_lt x hx]
          rw [show (d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - d₀) = 1 by
            rw [div_eq_one_iff_eq hden]; ring, one_smul, add_sub_cancel]
        have hf0 : f_bdry y = 0 := by
          dsimp only [f_bdry]
          rw [show mirrorBouncePoint n₀ d₀ x y = y from hx'_eq_y]
          simp
        rw [hf0, norm_zero]; positivity
    · simp only [indicator_of_notMem hx'Γ, zero_mul, norm_zero]; positivity
  have hrhs_j : Tendsto (fun j ↦ ∫ y in frontier Ω,
      (C_seq j).indicator (fun x' ↦
        R x' (radialDir x' x) * Q y (radialDir y x') *
          (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
            (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
          ψ (radialDir x' x))
        (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2]) atTop
      (𝓝 (∫ y in frontier Ω,
        (Γ₀).indicator (fun x' ↦
          R x' (radialDir x' x) * Q y (radialDir y x') *
            (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
              (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
            Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
            ψ (radialDir x' x))
          (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2])) := by
    have hcongr_j : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)),
        S.indicator (fun x' ↦
          R x' (radialDir x' x) * Q y (radialDir y x') *
            (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
              (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
            Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
            ψ (radialDir x' x))
          (mirrorBouncePoint n₀ d₀ x y) =
        S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (mirrorBouncePoint n₀ d₀ x y) * f_bdry y := by
      intro S y; by_cases hmem : mirrorBouncePoint n₀ d₀ x y ∈ S <;> simp [hmem, f_bdry]
    simp_rw [hcongr_j]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_bdry)
      (fun j ↦ (Measurable.aestronglyMeasurable
        (Measurable.comp (measurable_const.indicator (hC_comp j).measurableSet) hmb_m)).mul
        hf_bdry_meas)
      (integrable_const M_bdry)
      (fun j ↦ by
        filter_upwards [hM_bdry.2] with y hyM
        by_cases hmem : mirrorBouncePoint n₀ d₀ x y ∈ C_seq j
        · have hmemΓ : mirrorBouncePoint n₀ d₀ x y ∈ Γ₀ := hC_sub j hmem
          simpa [hmem, hmemΓ] using hyM
        · simp [hmem, hM_bdry.1])
      (by
        filter_upwards [hC_ae_mb] with y hlim
        exact hlim.mul_const _)
  have h_eq_j : ∀ j : ℕ,
      ∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x ω ∈ C_seq j}, f_sph ω ∂sphereMeasure 3 =
      ∫ y in frontier Ω,
        (C_seq j).indicator (fun x' ↦
          R x' (radialDir x' x) * Q y (radialDir y x') *
            (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
              (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
            Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) *
            ψ (radialDir x' x))
          (mirrorBouncePoint n₀ d₀ x y) ∂μHE[2] := fun j ↦
    integral_mirror_bdry_compact_eq hΩ hΩo hΩb hx hΓ₀_sub hΩ_lt hW hκ_cont hR_cont hQ_cont
      hψ_cont h_refl (hC_comp j) (hC_sub j)
  simp_rw [h_eq_j] at hlhs_j
  exact tendsto_nhds_unique hlhs_j hrhs_j

end Papers.arxiv_2306_05833
