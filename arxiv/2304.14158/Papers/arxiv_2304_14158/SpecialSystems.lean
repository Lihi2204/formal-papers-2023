module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2304_14158.DissipativeDynamics

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Dissipation and Rayleigh Dissipation

This module formalizes smooth dissipation and Rayleigh dissipation in Section 4 of Marius Buliga,
*Dissipation and the information content of the deviation from hamiltonian dynamics*
(`arXiv:2304.14158v1`, Version: 27.04.2023):

* **Smooth dissipation (`\label{smoothdis}`, `main.tex:545-560`)**: on any real topological dual
  pair `(Q, P, B)`, for a Bastiani `C¹` convex potential `f : Q × P → ℝ`, `∂_ω^R f(z') = {Xf(z')}`;
  on locally convex dual pairs, `sepRightLikelihood ω f` is tempered iff
  `0 ≤ f(z') + f^{*R}_ω(z'')`, and `(c, η)` solves the dissipative system iff
  `c'(t) = XH(c(t), t) + Xf(c'(t))`.
* **Position-only potentials and general Rayleigh dissipation (`main.tex:560-576`)**: for
  `f(q, p) = φ(q)`, `Xf(q', p') = (0, -∂φ/∂q(q'))`, `f^{*R}_ω(q'', p'') = χ_0(q'') + φ^*(-p'')`,
  `b_ω((q', p'), (q'', p'')) = φ(q') + φ^*(-p'') + χ_0(q'')`, temperedness reduces to
  `0 ≤ φ(q) + φ^*(p)`, and the system becomes `q' = ∂H/∂p`, `p' = -∂H/∂q - ∂φ/∂q(q')`.
* **Quadratic Rayleigh dissipation on Hilbert spaces (`main.tex:569-576`)**: any complete real
  inner product space `G` forms a topological dual pair `isTopDualPair_innerₗ` via
  `InnerProductSpace.toDual ℝ G`; for `φ(q) = (a / 2) ‖q‖²` (`a > 0`), `φ^*(-p) = (1 / (2a)) ‖p‖²`,
  `sepRightLikelihood` is tempered, and `q' = ∂H/∂p`, `p' = -∂H/∂q - a q'`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open TauCeti

/-! ### Private algebraic and directional-derivative helpers -/

section Helpers

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  calc f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ :=
        hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    _ ≤ a * r₁ + b * r₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)

private lemma ereal_sub_add_cancel (x : EReal) (r : ℝ) : x - (r : EReal) + (r : EReal) = x := by
  induction x with
  | bot => simp
  | top => rw [EReal.top_sub_coe r, EReal.top_add_of_ne_bot (EReal.coe_ne_bot r)]
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

private lemma lowerSemicontinuous_coe_fst {Q P : Type*} [TopologicalSpace Q] [TopologicalSpace P]
    {φ : Q → ℝ} (hφ : LowerSemicontinuous φ) :
    LowerSemicontinuous fun z : Q × P ↦ (φ z.1 : EReal) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro r; induction r with
  | bot => rw [show _ ⁻¹' Set.Iic ⊥ = ∅ by ext; simp]; exact isClosed_empty
  | top => rw [show _ ⁻¹' Set.Iic ⊤ = Set.univ by ext; simp]; exact isClosed_univ
  | coe r =>
    rw [show (fun z : Q × P ↦ (φ z.1 : EReal)) ⁻¹' Set.Iic (r : EReal) =
      Prod.fst ⁻¹' (φ ⁻¹' Set.Iic r) by ext; simp [EReal.coe_le_coe_iff]]
    exact (lowerSemicontinuous_iff_isClosed_preimage.1 hφ r).preimage continuous_fst

private lemma mem_rightSubgradient_symp_iff_of_hasDirectionalDeriv
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {z' z'' : Q × P} {DF : (Q × P) →L[ℝ] ℝ}
    (hDF : ∀ w : Q × P, LocallyConvex.HasDirectionalDerivAt f (DF w) z' w) :
    z'' ∈ rightSubgradient (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal)) z' ↔
      z'' = symplecticGradient B (fun w _ ↦ f w) z' 0 := by
  obtain ⟨dp, hdp_eq, _⟩ := hPair.existsUnique_left (DF.comp (ContinuousLinearMap.inr ℝ Q P))
  obtain ⟨dq, hdq_eq, _⟩ := hPair.existsUnique_right (DF.comp (ContinuousLinearMap.inl ℝ Q P))
  have hdp : HasPartialP B (fun w _ ↦ f w) z'.1 z'.2 0 dp := fun p' ↦ by
    rw [hasDerivAt_iff_hasDirectionalDerivAt_one, hdp_eq]
    have h0 := hDF (0, p'); rw [LocallyConvex.hasDirectionalDerivAt_def] at h0
    rw [show (fun ε : ℝ ↦ f (z'.1, z'.2 + ε • p')) = fun ε : ℝ ↦ f (z' + ε • (0, p')) by
      funext ε; congr 1; ext <;> simp, LocallyConvex.hasDirectionalDerivAt_def]
    simpa only [zero_add, smul_eq_mul, mul_one, zero_smul, add_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using h0
  have hdq : HasPartialQ B (fun w _ ↦ f w) z'.1 z'.2 0 dq := fun q' ↦ by
    rw [hasDerivAt_iff_hasDirectionalDerivAt_one, hdq_eq]
    have h0 := hDF (q', 0); rw [LocallyConvex.hasDirectionalDerivAt_def] at h0
    rw [show (fun ε : ℝ ↦ f (z'.1 + ε • q', z'.2)) = fun ε : ℝ ↦ f (z' + ε • (q', 0)) by
      funext ε; congr 1; ext <;> simp, LocallyConvex.hasDirectionalDerivAt_def]
    simpa only [zero_add, smul_eq_mul, mul_one, zero_smul, add_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using h0
  have hgrad : ∀ w : Q × P, dualitySymplecticForm hPair.nondegenerate w
      (symplecticGradient B (fun w _ ↦ f w) z' 0) = DF w := fun w ↦ by
    rw [dualitySymplecticForm_symplecticGradient,
      partialP_eq_of_hasPartialP hPair.separatingLeft hdp,
      partialQ_eq_of_hasPartialQ hPair.separatingRight hdq, hdp_eq, hdq_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inl_apply]
    conv_rhs => rw [show w = (0, w.2) + (w.1, 0) by ext <;> simp, map_add]
  have heq_dual : z'' = symplecticGradient B (fun w _ ↦ f w) z' 0 ↔
      ∀ w : Q × P, dualitySymplecticForm hPair.nondegenerate w z'' = DF w := by
    refine ⟨fun h w ↦ by rw [h, hgrad w], fun h ↦ ?_⟩
    obtain ⟨_, _, hx_uniq⟩ := dualitySymplecticForm_represents_dual hPair DF
    rw [hx_uniq z'' h, hx_uniq _ hgrad]
  rw [heq_dual, mem_rightSubgradient_iff]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have htend : ∀ u : Q × P, Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (z' + t • u) - f z'))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (DF u)) := fun u ↦ by
    simpa [LocallyConvex.hasDirectionalDerivAt_def, smul_eq_mul] using
      (hDF u).mono_left (nhdsWithin_mono 0 (fun (t : ℝ) (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt ht))
  constructor
  · intro hle u
    have hbound : ∀ v : Q × P, dualitySymplecticForm hPair.nondegenerate v z'' ≤ DF v := fun v ↦ by
      refine ge_of_tendsto (htend v) (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
      have ht0 : (0 : ℝ) < t := Set.mem_Ioi.1 ht
      have h0 := hle (z' + t • v)
      have hlin : (dualitySymplecticForm hPair.nondegenerate).toBilinForm ((z' + t • v) - z') z'' =
          t * dualitySymplecticForm hPair.nondegenerate v z'' := by
        rw [add_sub_cancel_left]
        exact LinearMap.map_smul ((dualitySymplecticForm hPair.nondegenerate).toBilinForm.flip z'')
          t v
      change f z' + (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        ((z' + t • v) - z') z'' ≤ f (z' + t • v) at h0
      rw [hlin] at h0; rw [mul_comm t⁻¹, ← div_eq_mul_inv, le_div_iff₀ ht0]; linarith
    have h1 := hbound u; have h2 := hbound (-u)
    have hneg : dualitySymplecticForm hPair.nondegenerate (-u) z'' =
        -(dualitySymplecticForm hPair.nondegenerate u z'') :=
      LinearMap.map_neg ((dualitySymplecticForm hPair.nondegenerate).toBilinForm.flip z'') u
    rw [hneg, map_neg] at h2; linarith
  · intro hω w
    have hslope : DF (w - z') ≤ f w - f z' := by
      refine le_of_tendsto (htend (w - z'))
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
      have hcomb := hf_conv.2 (Set.mem_univ z') (Set.mem_univ w) (sub_nonneg.2 ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      rw [show (1 - t) • z' + t • w = z' + t • (w - z') by rw [smul_sub, sub_smul, one_smul]; abel,
        smul_eq_mul, smul_eq_mul] at hcomb
      rw [inv_mul_le_iff₀ ht.1]; linarith
    have hω' : (dualitySymplecticForm hPair.nondegenerate).toBilinForm (w - z') z'' =
        DF (w - z') := hω (w - z')
    linarith

private lemma mem_rightSubgradient_add_rightPolar_iff
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ) {f : (Q × P) → ℝ} (z' z'' : Q × P) :
    z'' ∈ rightSubgradient d (fun w ↦ (f w : EReal)) z' ↔
      z'' ∈ rightSubgradient d
        (fun w ↦ (f w : EReal) + rightPolar d (fun u ↦ (f u : EReal)) z'') z' := by
  have hbot : rightPolar d (fun u ↦ (f u : EReal)) z'' ≠ ⊥ :=
    fenchelConjugate_ne_bot (f := fun u ↦ (f u : EReal)) d (EReal.coe_ne_top (f 0)) z''
  constructor
  · intro hmem
    have heq := (fenchel_right_eq_iff d).2 hmem
    have hntop : rightPolar d (fun u ↦ (f u : EReal)) z'' ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at heq; exact EReal.top_ne_coe _ heq
    obtain ⟨r, hr⟩ : ∃ r : ℝ, rightPolar d (fun u ↦ (f u : EReal)) z'' = r :=
      ⟨_, (EReal.coe_toReal hntop hbot).symm⟩
    rw [mem_rightSubgradient_iff] at hmem ⊢
    refine ⟨by rw [hr, ← EReal.coe_add]; exact EReal.coe_ne_bot _,
      by rw [hr, ← EReal.coe_add]; exact EReal.coe_ne_top _, fun w ↦ ?_⟩
    have hw := hmem.2.2 w; rw [hr]; simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hw ⊢
    linarith
  · rw [mem_rightSubgradient_iff, mem_rightSubgradient_iff]; rintro ⟨_, hntop, hle⟩
    have hntop' : rightPolar d (fun u ↦ (f u : EReal)) z'' ≠ ⊤ := fun htop ↦
      hntop (by rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
    obtain ⟨r, hr⟩ : ∃ r : ℝ, rightPolar d (fun u ↦ (f u : EReal)) z'' = r :=
      ⟨_, (EReal.coe_toReal hntop' hbot).symm⟩
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ ?_⟩
    have hw := hle w; rw [hr] at hw; simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hw ⊢
    linarith

end Helpers

/-! ### Smooth dissipation -/

section SmoothDissipation

attribute [local instance] Classical.propDecidable

/-- **Smooth dissipation subdifferential**: on any real topological dual
pair `(Q, P, B)`, the right symplectic subdifferential of a convex Bastiani `C¹` function
`f : Q × P → ℝ` on an open set `U` is `{Xf(z')}` at every `z' ∈ U`. -/
theorem mem_rightSubgradient_symp_iff_eq_symplecticGradient
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {U : Set (Q × P)} (hU : IsOpen U)
    (hf_diff : LocallyConvex.ContDiffBastianiOn 1 f U) {z' z'' : Q × P} (hz' : z' ∈ U) :
    z'' ∈ rightSubgradient (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal)) z' ↔
      z'' = symplecticGradient B (fun w _ ↦ f w) z' 0 :=
  mem_rightSubgradient_symp_iff_of_hasDirectionalDeriv hPair hf_conv
    (DF := LocallyConvex.bastianiDerivCLM hf_diff hU hz') fun w ↦ by
      rw [LocallyConvex.bastianiDerivCLM_apply]; exact hf_diff.hasDirectionalDerivAt hz' w

/-- Normed-space `DifferentiableAt` corollary of
`mem_rightSubgradient_symp_iff_eq_symplecticGradient` (without finite-dimensionality). -/
theorem mem_rightSubgradient_symp_iff_eq_symplecticGradient_of_differentiableAt
    {Q P : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {z' z'' : Q × P} (hf_diff : DifferentiableAt ℝ f z') :
    z'' ∈ rightSubgradient (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun w ↦ (f w : EReal)) z' ↔
      z'' = symplecticGradient B (fun w _ ↦ f w) z' 0 :=
  mem_rightSubgradient_symp_iff_of_hasDirectionalDeriv hPair hf_conv (DF := fderiv ℝ f z')
    fun w ↦ hf_diff.hasFDerivAt.hasDirectionalDerivAt w

/-- Temperedness criterion for `sepRightLikelihood` (`main.tex:547`): on any locally convex dual
pair `(Q, P, B)`, `sepRightLikelihood ω f` is tempered iff `0 ≤ f(z') + f^{*R}_ω(z'')`. -/
theorem isTemperedLikelihood_sepRightLikelihood_iff
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q] [AddCommGroup P] [Module ℝ P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤) :
    IsTemperedLikelihood hPair.nondegenerate
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm f) ↔
      ∀ z' z'' : Q × P, 0 ≤ f z' +
        rightPolar (dualitySymplecticForm hPair.nondegenerate).toBilinForm f z'' := by
  have hlik := isLikelihood_sepRightLikelihood_symp hPair hf_conv hf_lsc hf_bot hf_top
  rw [isTemperedLikelihood_iff_sympBipotential_nonneg hPair.nondegenerate hlik]
  have hb_eq : ∀ z z' z'' : Q × P, sympBipotential hPair.nondegenerate
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm f) z z' z'' =
      f z' + rightPolar (dualitySymplecticForm hPair.nondegenerate).toBilinForm f z'' :=
    fun z z' z'' ↦ by
      rw [sympBipotential_def, infoContent3_sepRightLikelihood _ hf_bot hf_top z z' z'',
        EReal.sub_add_cancel]
  simp_rw [hb_eq]; exact ⟨fun h z' z'' ↦ h 0 z' z'', fun h _ z' z'' ↦ h z' z''⟩

private lemma isDissipativeSolution_smooth_iff_aux
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q] [AddCommGroup P] [Module ℝ P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {H : (Q × P) → ℝ → ℝ} {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hsub : ∀ z' z'' : Q × P,
      z'' ∈ rightSubgradient (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun w ↦ (f w : EReal)) z' ↔ z'' = symplecticGradient B (fun w _ ↦ f w) z' 0)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H (sepRightLikelihood
        (dualitySymplecticForm hPair.nondegenerate).toBilinForm (fun w ↦ (f w : EReal)))
        z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          dc t = symplecticGradient B H (c t) t +
            symplecticGradient B (fun w _ ↦ f w) (dc t) 0) := by
  have : T2Space Q := hPair.t2Space_left; have : T2Space P := hPair.t2Space_right
  have hf_lsc : LowerSemicontinuous (fun w : Q × P ↦ (f w : EReal)) :=
    (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
  have hlik := isLikelihood_sepRightLikelihood_symp hPair (convex_epigraph_coe_of_convexOn hf_conv)
    hf_lsc (fun _ ↦ EReal.coe_ne_bot _) (z₀ := 0) (EReal.coe_ne_top _)
  rw [isDissipativeSolution_iff_rightInclusion (dualitySymplecticForm_continuous_left hPair)
    (dualitySymplecticForm_continuous_right hPair) hlik hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  set hd := (dualitySymplecticForm hPair.nondegenerate).toBilinForm
  have hb_eq : ∀ w, bipotentialOf hd (sepRightLikelihood hd (fun u ↦ (f u : EReal))) (c t) w
      (dc t - symplecticGradient B H (c t) t) = (f w : EReal) + rightPolar hd
        (fun u ↦ (f u : EReal)) (dc t - symplecticGradient B H (c t) t) := fun w ↦ by
    rw [bipotentialOf_def, infoContent3_sepRightLikelihood hd
      (fun _ ↦ EReal.coe_ne_bot _) (z₀ := 0) (EReal.coe_ne_top _)]; exact ereal_sub_add_cancel _ _
  simp_rw [hb_eq]
  rw [← mem_rightSubgradient_add_rightPolar_iff hd (dc t) (dc t - symplecticGradient B H (c t) t),
    hsub (dc t) (dc t - symplecticGradient B H (c t) t), sub_eq_iff_eq_add', add_comm]

/-- **Smooth dissipation equation**: on any locally convex dual pair
`(Q, P, B)`, for a Bastiani `C¹` convex potential `f : Q × P → ℝ`, `(c, η)` solves the
dissipative system iff `c(0) = z₀`, `η(t) = c'(t) - XH(c(t), t)`, and
`c'(t) = XH(c(t), t) + Xf(c'(t))`. -/
theorem isDissipativeSolution_smooth_iff
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q] [AddCommGroup P] [Module ℝ P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {H : (Q × P) → ℝ → ℝ} {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : LocallyConvex.ContDiffBastianiOn 1 f Set.univ)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H (sepRightLikelihood
        (dualitySymplecticForm hPair.nondegenerate).toBilinForm (fun w ↦ (f w : EReal)))
        z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, dc t = symplecticGradient B H (c t) t +
          symplecticGradient B (fun w _ ↦ f w) (dc t) 0) :=
  isDissipativeSolution_smooth_iff_aux hPair hf_conv
    (continuousOn_univ.1 (hf_diff.continuousOn isOpen_univ))
    (fun z' _ ↦ mem_rightSubgradient_symp_iff_eq_symplecticGradient hPair hf_conv isOpen_univ
      hf_diff (Set.mem_univ z')) hdc

/-- Normed-space `Differentiable` corollary of `isDissipativeSolution_smooth_iff` (without
finite-dimensionality). -/
theorem isDissipativeSolution_smooth_iff_of_differentiable
    {Q P : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) {H : (Q × P) → ℝ → ℝ} {f : (Q × P) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H (sepRightLikelihood
        (dualitySymplecticForm hPair.nondegenerate).toBilinForm (fun w ↦ (f w : EReal)))
        z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, dc t = symplecticGradient B H (c t) t +
          symplecticGradient B (fun w _ ↦ f w) (dc t) 0) :=
  isDissipativeSolution_smooth_iff_aux hPair hf_conv hf_diff.continuous
    (fun z' _ ↦ mem_rightSubgradient_symp_iff_eq_symplecticGradient_of_differentiableAt hPair
      hf_conv (hf_diff z')) hdc

end SmoothDissipation

/-! ### Position-only potentials and general Rayleigh dissipation -/

section PositionOnlyAndGeneralRayleigh

attribute [local instance] Classical.propDecidable

/-- For a position-only potential `f(q, p) = φ(q)`, `∂f/∂p = 0`. -/
theorem partialP_fst_eq_zero
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hsep : B.SeparatingLeft) (φ : Q → ℝ) (q' : Q) (p' : P) :
    partialP B (fun z _ ↦ φ z.1) q' p' 0 = 0 :=
  partialP_eq_of_hasPartialP hsep fun p'' ↦ by
    simpa only [map_zero, LinearMap.zero_apply] using hasDerivAt_const (0 : ℝ) (φ q')

/-- For a position-only potential `f(q, p) = φ(q)`, `Xf(q', p') = (0, -∂φ/∂q(q'))`
(`main.tex:561`). -/
theorem symplecticGradient_fst_eq
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (φ : Q → ℝ) (q' : Q) (p' : P) :
    symplecticGradient B (fun z _ ↦ φ z.1) (q', p') 0 =
      (0, -partialQ B (fun z _ ↦ φ z.1) q' p' 0) := by
  rw [symplecticGradient_def, partialP_fst_eq_zero hB.1 φ q' p']

/-- For a position-only potential `f(q, p) = φ(q)`, the right symplectic polar decomposes as
`f^{*R}_ω(q'', p'') = χ_0(q'') + φ^*(-p'')` (`main.tex:564`). -/
theorem rightPolar_symp_fst
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (φ : Q → ℝ) (q'' : Q) (p'' : P) :
    rightPolar (dualitySymplecticForm hB).toBilinForm (fun z : Q × P ↦ (φ z.1 : EReal))
        (q'', p'') =
      (if q'' = 0 then (0 : EReal) else ⊤) +
        fenchelConjugate B (fun q : Q ↦ (φ q : EReal)) (-p'') := by
  rw [rightPolar_def, fenchelConjugate_apply, fenchelConjugate_apply]
  by_cases hq'' : q'' = 0
  · subst hq''; simp only [ite_true, zero_add]
    refine le_antisymm (iSup_le fun ⟨q, p⟩ ↦ ?_) (iSup_le fun q ↦ ?_)
    · rw [show (dualitySymplecticForm hB).toBilinForm (q, p) (0, p'') = B q (-p'') by
        simp [dualitySymplecticForm_apply]]
      exact le_iSup (fun q : Q ↦ ((B q (-p'') : ℝ) : EReal) - (φ q : EReal)) q
    · rw [show ((B q (-p'') : ℝ) : EReal) - (φ q : EReal) = ((dualitySymplecticForm hB).toBilinForm
        (q, 0) (0, p'') : EReal) - (φ (q, (0 : P)).1 : EReal) by simp [dualitySymplecticForm_apply]]
      exact le_iSup (fun z : Q × P ↦ ((dualitySymplecticForm hB).toBilinForm z (0, p'') : EReal) -
        (φ z.1 : EReal)) (q, 0)
  · simp only [hq'', reduceIte]
    have htop : (⨆ z : Q × P, ((dualitySymplecticForm hB).toBilinForm z (q'', p'') : EReal) -
        (φ z.1 : EReal)) = ⊤ := by
      refine eq_top_iff.2 (le_of_forall_lt fun r hr ↦ ?_)
      induction r with
      | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe (-φ 0)) (le_trans (by
          simp [dualitySymplecticForm_apply]) (le_iSup (fun z : Q × P ↦
            ((dualitySymplecticForm hB).toBilinForm z (q'', p'') : EReal) - (φ z.1 : EReal))
            (0, 0)))
      | top => exact absurd hr (lt_irrefl _)
      | coe r =>
        obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P, B q'' p₀ ≠ 0 := by
          by_contra hall; exact hq'' (hB.1 q'' fun p₀ ↦ by_contra fun hne ↦ hall ⟨p₀, hne⟩)
        set t : ℝ := (r + φ 0 + 1) / B q'' p₀
        have hlt : r < B q'' (t • p₀) - φ 0 := by
          have hmul : B q'' (t • p₀) = r + φ 0 + 1 := by
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp₀]
          linarith
        refine lt_of_lt_of_le (b := ((B q'' (t • p₀) - φ 0 : ℝ) : EReal))
          (EReal.coe_lt_coe_iff.2 hlt) ?_
        rw [show ((B q'' (t • p₀) - φ 0 : ℝ) : EReal) = ((dualitySymplecticForm hB).toBilinForm
          (0, t • p₀) (q'', p'') : EReal) - (φ (0, t • p₀).1 : EReal) by
          simp [dualitySymplecticForm_apply, EReal.coe_sub]]
        exact le_iSup (fun z : Q × P ↦ ((dualitySymplecticForm hB).toBilinForm z (q'', p'') :
          EReal) - (φ z.1 : EReal)) (0, t • p₀)
    rw [htop]
    exact (EReal.top_add_of_ne_bot (by
      rw [← fenchelConjugate_apply]
      exact fenchelConjugate_ne_bot B (EReal.coe_ne_top (φ 0)) (-p''))).symm

/-- Explicit decomposition of the separable symplectic bipotential for `f(q, p) = φ(q)`:
`b_ω((q', p'), (q'', p'')) = φ(q') + φ^*(-p'') + χ_0(q'')` (`main.tex:566`). -/
theorem separableBipotential_symp_fst
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (φ : Q → ℝ) (q' q'' : Q) (p' p'' : P) :
    separableBipotential (dualitySymplecticForm hB).toBilinForm
        (fun z : Q × P ↦ (φ z.1 : EReal)) (q', p') (q'', p'') =
      (φ q' : EReal) + fenchelConjugate B (fun q : Q ↦ (φ q : EReal)) (-p'') +
        (if q'' = 0 then (0 : EReal) else ⊤) := by
  rw [separableBipotential_def, rightPolar_symp_fst hB φ q'' p'']
  have hne : fenchelConjugate B (fun q : Q ↦ (φ q : EReal)) (-p'') ≠ ⊥ :=
    fenchelConjugate_ne_bot B (EReal.coe_ne_top (φ 0)) (-p'')
  by_cases hq'' : q'' = 0
  · simp [hq'']
  · simp only [hq'', ↓reduceIte]
    rw [EReal.top_add_of_ne_bot hne, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hne⟩)]

/-- Nonnegativity of `b_ω((q', p'), (q'', p'')) = φ(q') + φ^*(-p'') + χ_0(q'')` is equivalent to
`0 ≤ φ(q) + φ^*(p)` for all `q ∈ Q, p ∈ P` (`main.tex:567-568`). -/
theorem separableBipotential_symp_fst_nonneg_iff
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (φ : Q → ℝ) :
    (∀ z' z'' : Q × P,
      0 ≤ separableBipotential (dualitySymplecticForm hB).toBilinForm
        (fun z : Q × P ↦ (φ z.1 : EReal)) z' z'') ↔
      ∀ (q : Q) (p : P),
        (0 : EReal) ≤ (φ q : EReal) + fenchelConjugate B (fun q ↦ (φ q : EReal)) p := by
  simp only [separableBipotential_def]
  constructor
  · intro h q p
    have h0 := h (q, 0) (0, -p); have hp := rightPolar_symp_fst hB φ 0 (-p)
    simp only [↓reduceIte, zero_add, neg_neg] at hp; rwa [hp] at h0
  · intro h ⟨q', p'⟩ ⟨q'', p''⟩
    rw [rightPolar_symp_fst hB φ q'' p'']
    by_cases hq'' : q'' = 0
    · subst hq''; simpa using h q' (-p'')
    · simp only [hq'', reduceIte]
      have hne : fenchelConjugate B (fun q ↦ (φ q : EReal)) (-p'') ≠ ⊥ :=
        fenchelConjugate_ne_bot B (EReal.coe_ne_top (φ 0)) (-p'')
      rw [EReal.top_add_of_ne_bot hne, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- For a position-only convex lsc potential `f(q, p) = φ(q)`, `sepRightLikelihood ω f` is a
tempered likelihood iff `0 ≤ φ(q) + φ^*(p)` for all `q ∈ Q, p ∈ P` (`main.tex:567-568`). -/
theorem isTemperedLikelihood_sepRightLikelihood_fst_iff
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q] [AddCommGroup P] [Module ℝ P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {φ : Q → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ) :
    IsTemperedLikelihood hPair.nondegenerate
        (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm
          (fun z : Q × P ↦ (φ z.1 : EReal))) ↔
      ∀ (q : Q) (p : P),
        (0 : EReal) ≤ (φ q : EReal) + fenchelConjugate B (fun q ↦ (φ q : EReal)) p := by
  have hf_conv : Convex ℝ {p : (Q × P) × ℝ | (φ p.1.1 : EReal) ≤ (p.2 : EReal)} :=
    convex_epigraph_coe_of_convexOn (hφ_conv.comp_linearMap (LinearMap.fst ℝ Q P))
  rw [isTemperedLikelihood_sepRightLikelihood_iff hPair hf_conv
    (lowerSemicontinuous_coe_fst hφ_lsc) (fun _ ↦ EReal.coe_ne_bot _) (z₀ := 0)
    (EReal.coe_ne_top _)]
  exact (forall₂_congr fun z' z'' ↦ by rw [separableBipotential_def]).symm.trans
    (separableBipotential_symp_fst_nonneg_iff hPair.nondegenerate φ)

/-- **General Rayleigh dissipation equations (`main.tex:570-576`)**: on any locally convex dual
pair `(Q, P, B)`, for a Bastiani `C¹` convex potential `φ : Q → ℝ`, `(c, η)` solves the
dissipative system for `f(q, p) = φ(q)` iff `c(0) = z₀`, `η(t) = c'(t) - XH(c(t), t)`,
`q'(t) = ∂H/∂p(c(t), t)`, and `p'(t) = -∂H/∂q(c(t), t) - ∂φ/∂q(q'(t))`. -/
theorem isDissipativeSolution_rayleigh_general_iff
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q] [AddCommGroup P] [Module ℝ P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {φ : Q → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_diff : LocallyConvex.ContDiffBastianiOn 1 φ Set.univ)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H (sepRightLikelihood
        (dualitySymplecticForm hPair.nondegenerate).toBilinForm (fun z : Q × P ↦ (φ z.1 : EReal)))
        z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, (dc t).1 = partialP B H (c t).1 (c t).2 t ∧
          (dc t).2 = -partialQ B H (c t).1 (c t).2 t -
            partialQ B (fun z _ ↦ φ z.1) (dc t).1 (dc t).2 0) := by
  have : T2Space Q := hPair.t2Space_left
  have hf_conv : ConvexOn ℝ Set.univ (fun z : Q × P ↦ φ z.1) :=
    hφ_conv.comp_linearMap (LinearMap.fst ℝ Q P)
  have hf_diff : LocallyConvex.ContDiffBastianiOn 1 (fun z : Q × P ↦ φ z.1) Set.univ :=
    hφ_diff.comp ((ContinuousLinearMap.fst ℝ Q P).contDiffBastianiOn Set.univ)
      isOpen_univ isOpen_univ (fun _ _ ↦ Set.mem_univ _)
  rw [isDissipativeSolution_smooth_iff hPair hf_conv hf_diff hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  change dc t = symplecticGradient B H (c t) t +
      symplecticGradient B (fun z _ ↦ φ z.1) ((dc t).1, (dc t).2) 0 ↔ _
  rw [symplecticGradient_fst_eq hPair.nondegenerate φ (dc t).1 (dc t).2, Prod.ext_iff]
  simp [symplecticGradient_fst, symplecticGradient_snd, sub_eq_add_neg]

end PositionOnlyAndGeneralRayleigh

/-! ### Quadratic Rayleigh dissipation on Hilbert spaces -/

section HilbertRayleigh

/-- Every complete real inner product space `G` gives a topological dual pair `(G, G, innerₗ G)`
via the Riesz representation theorem `InnerProductSpace.toDual ℝ G`. -/
theorem isTopDualPair_innerₗ
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] :
    IsTopDualPair (innerₗ G) where
  continuous_left p := by
    simp only [innerₗ_apply_apply]; exact continuous_id'.inner continuous_const
  continuous_right q := by
    simp only [innerₗ_apply_apply]; exact continuous_const.inner continuous_id'
  existsUnique_right A := by
    refine ⟨(InnerProductSpace.toDual ℝ G).symm A, fun q ↦ ?_, fun p hp ↦ ext_inner_left ℝ fun q ↦
      by have h := hp q; rw [innerₗ_apply_apply] at h; rw [h, real_inner_comm,
        InnerProductSpace.toDual_symm_apply]⟩
    rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  existsUnique_left C := by
    refine ⟨(InnerProductSpace.toDual ℝ G).symm C, fun p ↦ ?_, fun q hq ↦ ext_inner_right ℝ fun p ↦
      by have h := hq p; rw [innerₗ_apply_apply] at h; rw [h, InnerProductSpace.toDual_symm_apply]⟩
    rw [innerₗ_apply_apply, InnerProductSpace.toDual_symm_apply]

/-- Quadratic Rayleigh dissipation potential `φ(q) = (a / 2) ‖q‖²` on a normed space. -/
@[expose] def rayleighPotential {G : Type*} [Norm G] (a : ℝ) (q : G) : ℝ := (a / 2) * ‖q‖ ^ 2

/-- Convexity of the quadratic Rayleigh potential `φ(q) = (a / 2) ‖q‖²` for `0 ≤ a`. -/
theorem convexOn_rayleighPotential {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {a : ℝ} (ha : 0 ≤ a) : ConvexOn ℝ Set.univ (rayleighPotential a : G → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  simp only [rayleighPotential, smul_eq_mul]
  have hnorm : ‖t • x + s • y‖ ≤ t * ‖x‖ + s * ‖y‖ := (norm_add_le _ _).trans
    (by simp [norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs])
  have hsq : ‖t • x + s • y‖ ^ 2 ≤ t * ‖x‖ ^ 2 + s * ‖y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : t * ‖x‖ ^ 2 + s * ‖y‖ ^ 2 - (t * ‖x‖ + s * ‖y‖) ^ 2 = t * s * (‖x‖ - ‖y‖) ^ 2 := by
      calc t * ‖x‖ ^ 2 + s * ‖y‖ ^ 2 - (t * ‖x‖ + s * ‖y‖) ^ 2
          = (t + s) * (t * ‖x‖ ^ 2 + s * ‖y‖ ^ 2) - (t * ‖x‖ + s * ‖y‖) ^ 2 := by rw [hts, one_mul]
        _ = t * s * (‖x‖ - ‖y‖) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ht hs) (sq_nonneg (‖x‖ - ‖y‖))]
  calc (a / 2) * ‖t • x + s • y‖ ^ 2 ≤ (a / 2) * (t * ‖x‖ ^ 2 + s * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by linarith)
    _ = t * ((a / 2) * ‖x‖ ^ 2) + s * ((a / 2) * ‖y‖ ^ 2) := by ring

/-- Fenchel conjugate of `φ(q) = (a / 2) ‖q‖²` (`a > 0`): `φ^*(-p) = (1 / (2a)) ‖p‖²`
(`main.tex:569`). -/
theorem fenchelConjugate_rayleighPotential {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {a : ℝ} (ha : 0 < a) (p : G) :
    fenchelConjugate (innerₗ G) (fun q : G ↦ (rayleighPotential a q : EReal)) (-p) =
      (((1 / (2 * a)) * ‖p‖ ^ 2 : ℝ) : EReal) := by
  rw [fenchelConjugate_apply]; refine le_antisymm (iSup_le fun q ↦ ?_) ?_
  · rw [innerₗ_apply_apply, rayleighPotential, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : @inner ℝ G _ q (-p) ≤ ‖q‖ * ‖p‖ := by
      simpa [norm_neg] using real_inner_le_norm q (-p)
    have hsq : 0 ≤ (a / 2) * (‖q‖ - ‖p‖ / a) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hid : (a / 2) * (‖q‖ - ‖p‖ / a) ^ 2 =
        (a / 2) * ‖q‖ ^ 2 + (1 / (2 * a)) * ‖p‖ ^ 2 - ‖q‖ * ‖p‖ := by field_simp; ring
    linarith
  · set q₀ : G := (-(1 / a)) • p
    rw [show (((1 / (2 * a)) * ‖p‖ ^ 2 : ℝ) : EReal) =
        ((innerₗ G q₀ (-p) : ℝ) : EReal) - (rayleighPotential a q₀ : EReal) by
      rw [innerₗ_apply_apply, rayleighPotential, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      simp only [q₀, inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.2 ha), RCLike.conj_to_real]
      field_simp; ring]
    exact le_iSup (fun q : G ↦ ((innerₗ G q (-p) : ℝ) : EReal) - (rayleighPotential a q : EReal)) q₀

/-- On any real Hilbert space `G` and `a > 0`, `sepRightLikelihood` for `φ(q) = (a / 2) ‖q‖²` is
a tempered likelihood (`main.tex:569`). -/
theorem isTemperedLikelihood_rayleighPotential
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {a : ℝ} (ha : 0 < a) :
    IsTemperedLikelihood (isTopDualPair_innerₗ (G := G)).nondegenerate
      (sepRightLikelihood (dualitySymplecticForm
          (isTopDualPair_innerₗ (G := G)).nondegenerate).toBilinForm
        (fun z : G × G ↦ (rayleighPotential a z.1 : EReal))) := by
  rw [isTemperedLikelihood_sepRightLikelihood_fst_iff isTopDualPair_innerₗ
    (convexOn_rayleighPotential ha.le)
      (continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous]
  intro q p; have hfc := fenchelConjugate_rayleighPotential ha (-p); rw [neg_neg, norm_neg] at hfc
  rw [hfc, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, rayleighPotential]; positivity

/-- Partial derivative `∂φ/∂q(q') = a • q'` for the quadratic Rayleigh potential. -/
theorem partialQ_rayleighPotential {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (a : ℝ) (q' p' : G) :
    partialQ (innerₗ G) (fun z _ ↦ rayleighPotential a z.1) q' p' 0 = a • q' := by
  have hsep : (innerₗ G).SeparatingRight := fun x hx ↦ ext_inner_left ℝ fun v ↦ by
    simpa only [innerₗ_apply_apply, inner_zero_right] using hx v
  refine partialQ_eq_of_hasPartialQ hsep fun w ↦ ?_
  have hd_sq : HasFDerivAt (fun x : G ↦ ‖x‖ ^ 2) (2 • innerSL ℝ q') q' := by
    rw [← fderiv_norm_sq_apply q']
    exact ((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) q').hasFDerivAt
  have hd_ray : HasFDerivAt ((a / 2) • fun x : G ↦ ‖x‖ ^ 2) ((a / 2) • (2 • innerSL ℝ q'))
      (q' + (0 : ℝ) • w) := by simpa only [zero_smul, add_zero] using hd_sq.const_smul (a / 2)
  have hline : HasDerivAt (fun ε : ℝ ↦ q' + ε • w) w 0 := by
    rw [hasDerivAt_iff_hasDirectionalDerivAt_one, LocallyConvex.hasDirectionalDerivAt_def]
    refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ ?_)
    simp [inv_smul_smul₀ hs]
  have hcomp : HasDerivAt (fun ε : ℝ ↦ rayleighPotential a (q' + ε • w))
      (((a / 2) • (2 • innerSL ℝ q')) w) 0 := by
    simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, rayleighPotential] using
      hd_ray.comp_hasDerivAt (0 : ℝ) hline
  convert hcomp using 1
  simp [innerₗ_apply_apply, real_inner_comm q' w]; ring

/-- Symplectic gradient of the quadratic Rayleigh potential: `Xf(q', p') = (0, -(a • q'))`. -/
theorem symplecticGradient_rayleighPotential {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (a : ℝ) (q' p' : G) :
    symplecticGradient (innerₗ G) (fun z _ ↦ rayleighPotential a z.1) (q', p') 0 =
      (0, -(a • q')) := by
  have hsepL : (innerₗ G).SeparatingLeft := fun x hx ↦ ext_inner_right ℝ fun v ↦ by
    simpa only [innerₗ_apply_apply, inner_zero_left] using hx v
  rw [symplecticGradient_def, partialP_fst_eq_zero hsepL, partialQ_rayleighPotential]

/-- **Quadratic Rayleigh dissipation equations (`main.tex:569-576`)**: on any real Hilbert space
`G` and `a > 0`, `(c, η)` solves the dissipative system for `rayleighPotential a` iff
`c(0) = z₀`, `η(t) = c'(t) - XH(c(t), t) = (0, -(a • q'(t)))`, `q'(t) = ∂H/∂p(c(t), t)`, and
`p'(t) = -∂H/∂q(c(t), t) - a q'(t)`. -/
theorem isDissipativeSolution_rayleighPotential_iff
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {H : (G × G) → ℝ → ℝ} {a : ℝ} (ha : 0 < a) {z₀ : G × G} {T : ℝ} {c dc η : ℝ → G × G}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution (innerₗ G) H (sepRightLikelihood
        (dualitySymplecticForm (isTopDualPair_innerₗ (G := G)).nondegenerate).toBilinForm
        (fun z : G × G ↦ (rayleighPotential a z.1 : EReal))) z₀ T c η ↔
      c 0 = z₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient (innerₗ G) H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, η t = (0, -(a • (dc t).1))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, (dc t).1 = partialP (innerₗ G) H (c t).1 (c t).2 t ∧
          (dc t).2 = -partialQ (innerₗ G) H (c t).1 (c t).2 t - a • (dc t).1) := by
  have hsmooth : LocallyConvex.ContDiffBastianiOn 1 (rayleighPotential a : G → ℝ) Set.univ :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn.contDiffBastianiOn isOpen_univ
  rw [isDissipativeSolution_rayleigh_general_iff isTopDualPair_innerₗ
    (convexOn_rayleighPotential ha.le) hsmooth hdc]
  simp_rw [partialQ_rayleighPotential]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hη, hcomp⟩ ↦ ⟨hη, fun t ht ↦ ?_, hcomp⟩,
    fun ⟨hη, _, hcomp⟩ ↦ ⟨hη, hcomp⟩⟩
  rw [hη t ht]; rcases hcomp t ht with ⟨h1, h2⟩
  ext <;> simp [symplecticGradient_fst, symplecticGradient_snd, h1, h2]; abel

end HilbertRayleigh

end Papers.arxiv_2304_14158

end
