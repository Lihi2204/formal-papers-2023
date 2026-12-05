module

public import Papers.arxiv_2308_05615.CommutatorAlgebra

import PaperLib.Analysis.UnboundedOperator.Hille
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Dunford Contour Integration by Parts and Unbounded Hadamard Formula (Lemma 1)

Formalizes Section 3 (`revision.tex:208-364`) of Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`)
under standard Lean axioms: closed-operator commutation (`closed_apply_gammaIntegral`), resolvent
power derivatives and contour IBP (`dunford_resolvent_pow_eq`), finite-order Hadamard expansion
`\eqref{HF-3}`, remainder decay, and the unbounded Hadamard formula `\eqref{HF-2}` (Lemma 1).
-/

public section
noncomputable section
namespace Papers.arxiv_2308_05615
open Filter MeasureTheory Metric Set Topology TauCeti.Semigroups
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### Section 1: Closed-Operator Commutation and Contour Helpers -/
section ContourHelpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Totalized bounded operator `lam ↦ {B, A^m} R_A(lam)` returning `0` off `A.resolventSet`. -/
def nestedCommutatorResolventFn [CompleteSpace X] (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) (m : ℕ) (lam : ℂ) : X →L[ℂ] X := by
  classical exact if h : lam ∈ A.resolventSet then nestedCommutatorResolvent A B hAB m h else 0

@[simp] theorem nestedCommutatorResolventFn_of_mem [CompleteSpace X] (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) (m : ℕ) {lam : ℂ} (hlam : lam ∈ A.resolventSet) :
    nestedCommutatorResolventFn A B hAB m lam = nestedCommutatorResolvent A B hAB m hlam := by
  classical simp [nestedCommutatorResolventFn, hlam]

@[simp] theorem nestedCommutatorResolventFn_of_notMem [CompleteSpace X] (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) (m : ℕ) {lam : ℂ} (hlam : lam ∉ A.resolventSet) :
    nestedCommutatorResolventFn A B hAB m lam = 0 := by
  classical simp [nestedCommutatorResolventFn, hlam]

/-- Continuity of `lam ↦ {B, A^m} R_A(lam)` at every point of `A.resolventSet`. -/
theorem continuousAt_nestedCommutatorResolventFn [CompleteSpace X] (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) (m : ℕ) {lam : ℂ} (hlam : lam ∈ A.resolventSet) :
    ContinuousAt (nestedCommutatorResolventFn A B hAB m) lam := by
  let Q := nestedCommutatorResolvent A B hAB m hlam
  have heq : nestedCommutatorResolventFn A B hAB m =ᶠ[𝓝 lam]
      fun z ↦ Q + (lam - z) • Q.comp (A.resolvent z) := by
    filter_upwards [A.isOpen_resolventSet.mem_nhds hlam] with z hz
    rw [nestedCommutatorResolventFn_of_mem A B hAB m hz]; ext y; simp only [_root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, nestedCommutatorResolvent_apply, Q]
    have hsub := congrArg (nestedCommutator A B m) (Subtype.ext
      ((LinearPMap.resolvent_sub_resolvent_apply hz hlam y).trans (congrArg ((lam - z) • ·)
        (DFunLike.congr_fun (LinearPMap.resolvent_comm hz hlam) y))) :
      (⟨_, hAB.domain_le m (LinearPMap.resolvent_mem_domain hz y)⟩ - ⟨_, hAB.domain_le m
        (LinearPMap.resolvent_mem_domain hlam y)⟩ : (nestedCommutator A B m).domain) =
      (lam - z) • ⟨_, hAB.domain_le m (LinearPMap.resolvent_mem_domain hlam _)⟩)
    rw [(nestedCommutator A B m).map_sub, (nestedCommutator A B m).map_smul] at hsub
    exact (eq_add_of_sub_eq hsub).trans (add_comm _ _)
  have h1 : Tendsto (fun z : ℂ ↦ lam - z) (𝓝 lam) (𝓝 0) := sub_self lam ▸
    (continuousAt_const (x := lam) (y := lam)).tendsto.sub continuousAt_id.tendsto
  have h2 : ContinuousAt (fun z : ℂ ↦ Q.comp (A.resolvent z)) lam :=
    (ContinuousLinearMap.compL ℂ X X X Q).continuous.continuousAt.comp
      (TauCeti.LinearPMap.analyticAt_resolvent hlam).continuousAt
  refine Tendsto.congr' heq.symm ?_; rw [nestedCommutatorResolventFn_of_mem A B hAB m hlam]
  simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (h1.smul h2.tendsto)

/-- Continuity of `lam ↦ {B, A^m} R_A(lam)` on `A.resolventSet`. -/
theorem continuousOn_nestedCommutatorResolventFn [CompleteSpace X] (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) (m : ℕ) :
    ContinuousOn (nestedCommutatorResolventFn A B hAB m) A.resolventSet := fun _ hlam ↦
  (continuousAt_nestedCommutatorResolventFn A B hAB m hlam).continuousWithinAt

private lemma ofReal_smul_eq {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] (r : ℝ) (v : E) : (r : ℂ) • v = r • v :=
  (RCLike.real_smul_eq_coe_smul r v).symm
private lemma sectorRay_mem_pazySector {φ σ s : ℝ} (hσ : |σ| < φ) (hs : 0 < s) :
    Complex.sectorRay σ s ∈ pazySector 0 φ :=
  (pazySector_zero_eq_openSector φ).symm ▸ Complex.sectorRay_mem_openSector hs hσ
private lemma gammaArcPt_mem_pazySector {r ψ φ α : ℝ} (hr : 0 < r) (hψ0 : 0 ≤ ψ)
    (hψφ : ψ < φ) (hα : α ∈ Set.uIcc (-ψ) ψ) : gammaArcPt r α ∈ pazySector 0 φ := by
  rw [Set.uIcc_of_le (by linarith)] at hα; rw [gammaArcPt_def, ← Complex.sectorRay_def]
  exact sectorRay_mem_pazySector ((abs_le.mpr hα).trans_lt hψφ) hr
private lemma sectorRay_re {σ ψ : ℝ} (hσ : |σ| = ψ) (s : ℝ) : (Complex.sectorRay σ s).re =
    s * Real.cos ψ := by rw [Complex.sectorRay_def, Complex.mul_re, Complex.ofReal_re,
  Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs σ, hσ]
private lemma cos_neg_of_pi_div_two_lt_of_lt_pi {ψ : ℝ} (h1 : Real.pi / 2 < ψ)
    (h2 : ψ < Real.pi) : Real.cos ψ < 0 := Real.cos_pi_div_two ▸ Real.strictAntiOn_cos
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], h2.le⟩ h1
private lemma continuous_sectorRay (σ : ℝ) : Continuous (Complex.sectorRay σ) := by
  rw [funext (Complex.sectorRay_def σ)]; fun_prop
private lemma norm_clm_pow_le (T : X →L[ℂ] X) : ∀ k : ℕ, ‖T ^ k‖ ≤ ‖T‖ ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | k + 1 => by
    rw [pow_succ, pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_clm_pow_le T k) (norm_nonneg _))
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
private abbrev gammaRayInt (F : ℂ → E) (ψ s : ℝ) : E :=
  Complex.exp ((ψ : ℂ) * Complex.I) • F (Complex.sectorRay ψ s) -
    Complex.exp (-(ψ : ℂ) * Complex.I) • F (Complex.sectorRay (-ψ) s)
private abbrev gammaArcInt (F : ℂ → E) (r α : ℝ) : E :=
  (Complex.I * gammaArcPt r α) • F (gammaArcPt r α)
private lemma hasDerivAt_real_of_complex {f : ℂ → E} {f' : E} {g : ℝ → ℂ} {g' : ℂ} {r : ℝ}
    (hf : HasDerivAt f f' (g r)) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun t : ℝ ↦ f (g t)) (g' • f') r := by
  simpa [Function.comp_def] using (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hg
private lemma integrableOn_gammaRay_of_bound {F : ℂ → E} {φ r ψ t M : ℝ} (hr : 0 < r)
    (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (hφ : φ < Real.pi) (ht : 0 < t)
    (hcont : ContinuousOn F (pazySector 0 φ))
    (hle : ∀ {lam : ℂ}, lam ∈ pazySector 0 φ → r < ‖lam‖ → ‖F lam‖ ≤ M * Real.exp (t * lam.re)) :
    IntegrableOn (gammaRayInt F ψ) (Set.Ioi r) := by
  have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
  have hray (σ : ℝ) (hσ : |σ| = ψ) : ContinuousOn (fun s ↦ Complex.exp ((σ : ℂ) * Complex.I) •
      F (Complex.sectorRay σ s)) (Set.Ioi r) := continuousOn_const.smul (hcont.comp
    (continuous_sectorRay σ).continuousOn fun _ hs ↦ sectorRay_mem_pazySector (hσ ▸ hψ2)
      (hr.trans hs))
  have hcont_ray : ContinuousOn (gammaRayInt F ψ) (Set.Ioi r) := (hray ψ (abs_of_nonneg
    hψ0)).sub (by simpa using hray (-ψ) (by rw [abs_neg, abs_of_nonneg hψ0]))
  refine ((integrableOn_exp_mul_Ioi (a := t * Real.cos ψ) (mul_neg_of_pos_of_neg ht
      (cos_neg_of_pi_div_two_lt_of_lt_pi hψ1 (hψ2.trans hφ))) r).const_mul (2 * M)).mono'
    (hcont_ray.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : r < s)
  have hterm (σ : ℝ) (hσ : |σ| = ψ) : ‖Complex.exp ((σ : ℂ) * Complex.I) •
      F (Complex.sectorRay σ s)‖ ≤ M * Real.exp (t * Real.cos ψ * s) := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact (hle (sectorRay_mem_pazySector
      (hσ ▸ hψ2) (hr.trans hs)) (by rwa [Complex.norm_sectorRay σ (hr.trans hs).le])).trans_eq
      (by rw [sectorRay_re hσ s]; ring_nf)
  have h1 := hterm (-ψ) (by rw [abs_neg, abs_of_nonneg hψ0]); simp only [Complex.ofReal_neg] at h1
  exact (norm_sub_le _ _).trans (by nlinarith [hterm ψ (abs_of_nonneg hψ0)])
private lemma intervalIntegrable_gammaArc_of_continuousOn {F : ℂ → E} {φ r ψ : ℝ} (hr : 0 < r)
    (hψ0 : 0 ≤ ψ) (hψ2 : ψ < φ) (hcont : ContinuousOn F (pazySector 0 φ)) :
    IntervalIntegrable (gammaArcInt F r) volume (-ψ) ψ := by
  have hc : Continuous (gammaArcPt r) := by rw [funext (gammaArcPt_def r)]; fun_prop
  exact ((continuous_const.mul hc).continuousOn.smul (hcont.comp hc.continuousOn fun _ hα ↦
    gammaArcPt_mem_pazySector hr hψ0 hψ2 hα)).intervalIntegrable
private lemma gammaRayInt_smul_sub_smul (c₁ c₂ : ℂ) (F₁ F₂ : ℂ → E) (ψ : ℝ) :
    gammaRayInt (fun lam ↦ c₁ • F₁ lam - c₂ • F₂ lam) ψ =
      c₁ • gammaRayInt F₁ ψ - c₂ • gammaRayInt F₂ ψ := by
  funext s; simp only [gammaRayInt, Pi.sub_apply, Pi.smul_apply, smul_sub]; rw [smul_comm c₁,
    smul_comm c₁, smul_comm c₂, smul_comm c₂]; abel
private lemma gammaArcInt_smul_sub_smul (c₁ c₂ : ℂ) (F₁ F₂ : ℂ → E) (r : ℝ) :
    gammaArcInt (fun lam ↦ c₁ • F₁ lam - c₂ • F₂ lam) r =
      c₁ • gammaArcInt F₁ r - c₂ • gammaArcInt F₂ r := by
  funext α; simp only [gammaArcInt, Pi.sub_apply, Pi.smul_apply, smul_sub]
  rw [smul_comm c₁, smul_comm c₂]
private lemma gammaIntegral_smul_sub_smul (c₁ c₂ : ℂ) (F₁ F₂ : ℂ → E) {r ψ : ℝ}
    (hr₁ : IntegrableOn (gammaRayInt F₁ ψ) (Set.Ioi r))
    (hr₂ : IntegrableOn (gammaRayInt F₂ ψ) (Set.Ioi r))
    (ha₁ : IntervalIntegrable (gammaArcInt F₁ r) volume (-ψ) ψ)
    (ha₂ : IntervalIntegrable (gammaArcInt F₂ r) volume (-ψ) ψ) :
    gammaIntegral (fun lam ↦ c₁ • F₁ lam - c₂ • F₂ lam) r ψ =
      c₁ • gammaIntegral F₁ r ψ - c₂ • gammaIntegral F₂ r ψ := by
  have h1 : (∫ s in Set.Ioi r, gammaRayInt (fun lam ↦ c₁ • F₁ lam - c₂ • F₂ lam) ψ s) =
      c₁ • (∫ s in Set.Ioi r, gammaRayInt F₁ ψ s) -
        c₂ • ∫ s in Set.Ioi r, gammaRayInt F₂ ψ s := by
    rw [gammaRayInt_smul_sub_smul]; dsimp only [Pi.sub_apply]
    rw [integral_sub (hr₁.smul c₁) (hr₂.smul c₂)]; simp only [Pi.smul_apply, integral_smul]
  have h2 : (∫ α in (-ψ)..ψ, gammaArcInt (fun lam ↦ c₁ • F₁ lam - c₂ • F₂ lam) r α) =
      c₁ • (∫ α in (-ψ)..ψ, gammaArcInt F₁ r α) -
        c₂ • ∫ α in (-ψ)..ψ, gammaArcInt F₂ r α := by
    rw [gammaArcInt_smul_sub_smul]; dsimp only [Pi.sub_apply]; rw [intervalIntegral.integral_sub
      (ha₁.smul c₁) (ha₂.smul c₂)]; simp only [Pi.smul_apply, intervalIntegral.integral_smul]
  rw [gammaIntegral_def, gammaIntegral_def, gammaIntegral_def, smul_add, smul_add, h1, h2]; abel

/-- **Hille commutation for `gammaIntegral`**: if `B` is closed and `B (F lam) = G lam` along all
three contour pieces with integrable contour integrands, then `B (gammaIntegral F r ψ) =
gammaIntegral G r ψ`. -/
theorem closed_apply_gammaIntegral [CompleteSpace X] {B : X →ₗ.[ℂ] X} (hB : B.IsClosed)
    (F G : ℂ → X) (r ψ : ℝ)
    (hray_pos : ∀ s ∈ Set.Ioi r, ∃ h : F (Complex.sectorRay ψ s) ∈ B.domain,
      B ⟨F (Complex.sectorRay ψ s), h⟩ = G (Complex.sectorRay ψ s))
    (hray_neg : ∀ s ∈ Set.Ioi r, ∃ h : F (Complex.sectorRay (-ψ) s) ∈ B.domain,
      B ⟨F (Complex.sectorRay (-ψ) s), h⟩ = G (Complex.sectorRay (-ψ) s))
    (harc : ∀ α ∈ Set.uIcc (-ψ) ψ, ∃ h : F (gammaArcPt r α) ∈ B.domain,
      B ⟨F (gammaArcPt r α), h⟩ = G (gammaArcPt r α))
    (hF_ray : IntegrableOn (fun s : ℝ ↦ Complex.exp ((ψ : ℂ) * Complex.I) •
      F (Complex.sectorRay ψ s) - Complex.exp (-(ψ : ℂ) * Complex.I) •
        F (Complex.sectorRay (-ψ) s)) (Set.Ioi r))
    (hG_ray : IntegrableOn (fun s : ℝ ↦ Complex.exp ((ψ : ℂ) * Complex.I) •
      G (Complex.sectorRay ψ s) - Complex.exp (-(ψ : ℂ) * Complex.I) •
        G (Complex.sectorRay (-ψ) s)) (Set.Ioi r))
    (hF_arc : IntervalIntegrable (fun α : ℝ ↦
      (Complex.I * gammaArcPt r α) • F (gammaArcPt r α)) volume (-ψ) ψ)
    (hG_arc : IntervalIntegrable (fun α : ℝ ↦
      (Complex.I * gammaArcPt r α) • G (gammaArcPt r α)) volume (-ψ) ψ) :
    ∃ hmem : gammaIntegral F r ψ ∈ B.domain,
      B ⟨gammaIntegral F r ψ, hmem⟩ = gammaIntegral G r ψ := by
  have hmg {u v : X} : (∃ h : u ∈ B.domain, B ⟨u, h⟩ = v) → (u, v) ∈ B.graph :=
    fun ⟨h, e⟩ ↦ (B.image_iff h).mp e.symm
  have htot : (gammaIntegral F r ψ, gammaIntegral G r ψ) ∈ B.graph := by
    rw [gammaIntegral_def, gammaIntegral_def, ← Prod.mk_add_mk]
    refine B.graph.add_mem
      (PaperLib.LinearPMap.IsClosed.setIntegral_mem_graph_ae hB hF_ray hG_ray ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact B.graph.sub_mem
        (B.graph.smul_mem _ (hmg (hray_pos s hs))) (B.graph.smul_mem _ (hmg (hray_neg s hs)))
    · rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
        intervalIntegral.intervalIntegral_eq_integral_uIoc]
      refine (B.graph.restrictScalars ℝ).smul_mem _
        (PaperLib.LinearPMap.IsClosed.setIntegral_mem_graph_ae hB
          (intervalIntegrable_iff.mp hF_arc) (intervalIntegrable_iff.mp hG_arc) ?_)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with α hα; exact B.graph.smul_mem _
        (hmg (harc α (Set.uIoc_subset_uIcc hα)))
  exact ⟨LinearPMap.mem_domain_of_mem_graph htot, ((B.image_iff _).mpr htot).symm⟩

/-- Pointwise evaluation commutes with `gammaIntegral` for operator-valued integrands. -/
theorem gammaIntegral_clm_apply [CompleteSpace X] (F : ℂ → (X →L[ℂ] X)) (r ψ : ℝ) (x : X)
    (hray : IntegrableOn (fun s : ℝ ↦ Complex.exp ((ψ : ℂ) * Complex.I) •
      F (Complex.sectorRay ψ s) - Complex.exp (-(ψ : ℂ) * Complex.I) •
        F (Complex.sectorRay (-ψ) s)) (Set.Ioi r))
    (harc : IntervalIntegrable (fun α : ℝ ↦
      (Complex.I * gammaArcPt r α) • F (gammaArcPt r α)) volume (-ψ) ψ) :
    (gammaIntegral F r ψ) x = gammaIntegral (fun lam ↦ F lam x) r ψ := by
  let ev : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X x
  change ev (gammaIntegral F r ψ) = _; rw [gammaIntegral_def, gammaIntegral_def, ev.map_add,
    ← ev.integral_comp_comm hray, ← ev.intervalIntegral_comp_comm harc]; rfl
end ContourHelpers

/-! ### Section 2: Resolvent Power Derivatives & Contour Integration by Parts -/
section ContourIBP
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- First complex derivative of the resolvent: `d/dλ R_A(λ) = -R_A(λ)^2`. -/
theorem hasDerivAt_resolvent (A : X →ₗ.[ℂ] X) {lam : ℂ} (hlam : lam ∈ A.resolventSet) :
    HasDerivAt A.resolvent (-(A.resolvent lam ^ 2)) lam := by
  rw [hasDerivAt_iff_tendsto_slope]; have hslope : slope A.resolvent lam =ᶠ[𝓝[≠] lam]
      fun z ↦ -(A.resolvent z * A.resolvent lam) := by
    filter_upwards [nhdsWithin_le_nhds (A.isOpen_resolventSet.mem_nhds hlam), self_mem_nhdsWithin]
      with z hz hne; rw [slope_def_module, LinearPMap.resolvent_sub_resolvent hz hlam, show
        lam - z = -(z - lam) by ring, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀
        (sub_ne_zero.mpr hne), one_smul, ContinuousLinearMap.mul_def]
  have hcont : ContinuousAt (fun z ↦ -(A.resolvent z * A.resolvent lam)) lam :=
    ((TauCeti.LinearPMap.analyticAt_resolvent hlam).continuousAt.mul continuousAt_const).neg
  exact ((sq (A.resolvent lam)).symm ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    hslope.symm

/-- Higher complex derivative of resolvent powers: `d/dλ (R_A(λ)^(n+1)) = -(n+1) R_A(λ)^(n+2)`. -/
theorem hasDerivAt_resolvent_pow (A : X →ₗ.[ℂ] X) (n : ℕ) {lam : ℂ} (hlam : lam ∈ A.resolventSet) :
    HasDerivAt (fun z ↦ A.resolvent z ^ (n + 1))
      (-(((n + 1 : ℕ) : ℂ) • A.resolvent lam ^ (n + 2))) lam := by
  induction n with
  | zero => simpa only [zero_add, pow_one, Nat.cast_one, one_smul] using hasDerivAt_resolvent A hlam
  | succ n ih =>
    refine ((ih.mul (hasDerivAt_resolvent A hlam)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (pow_succ (A.resolvent z) (n + 1)).symm)).congr_deriv ?_
    rw [neg_mul, mul_neg, smul_mul_assoc, ← pow_succ (A.resolvent lam) (n + 2), ← pow_add,
      Nat.add_assoc]; push_cast; simp only [add_smul, one_smul]; abel
private lemma continuousOn_exp_resolvent_pow (A : X →ₗ.[ℂ] X) {φ K : ℝ}
    (hA : IsPazySectorial A 0 φ K) (t : ℝ) (k : ℕ) : ContinuousOn
      (fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ k) (pazySector 0 φ) :=
  (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.smul
    ((A.analyticOnNhd_resolvent.continuousOn.mono hA.pazySector_subset).pow k)
omit [CompleteSpace X] in
private lemma norm_exp_resolvent_pow_le (A : X →ₗ.[ℂ] X) {φ K r t : ℝ}
    (hA : IsPazySectorial A 0 φ K) (hr : 0 < r) (k : ℕ) {lam : ℂ} (hlam : lam ∈ pazySector 0 φ)
    (hnorm : r ≤ ‖lam‖) :
    ‖Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ k‖ ≤ (K / r) ^ k * Real.exp (t * lam.re) := by
  have h1 := hA.norm_resolvent_le hlam; rw [Complex.ofReal_zero, sub_zero] at h1; rw [norm_smul,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_comm lam.re, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right ((norm_clm_pow_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _)
    (h1.trans (div_le_div_of_nonneg_left hA.k_pos.le hr hnorm)) k)) (Real.exp_nonneg _)

/-- Integrability along the infinite rays `Set.Ioi r` of `e^{λ t} R_A(λ)^{n+1}`. -/
theorem integrableOn_exp_resolvent_pow (A : X →ₗ.[ℂ] X) {φ K : ℝ}
    (hA : IsPazySectorial A 0 φ K) {r ψ t : ℝ} (hr : 0 < r) (hψ1 : Real.pi / 2 < ψ)
    (hψ2 : ψ < φ) (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦
      Complex.exp ((ψ : ℂ) * Complex.I) • (Complex.exp (Complex.sectorRay ψ s * (t : ℂ)) •
          A.resolvent (Complex.sectorRay ψ s) ^ (n + 1)) -
        Complex.exp (-(ψ : ℂ) * Complex.I) • (Complex.exp (Complex.sectorRay (-ψ) s * (t : ℂ)) •
          A.resolvent (Complex.sectorRay (-ψ) s) ^ (n + 1))) (Set.Ioi r) :=
  integrableOn_gammaRay_of_bound (F := fun lam ↦ Complex.exp (lam * (t : ℂ)) •
      A.resolvent lam ^ (n + 1)) hr hψ1 hψ2 hA.lt_pi ht (continuousOn_exp_resolvent_pow A hA t
    (n + 1)) fun {_} hlam hnorm ↦ norm_exp_resolvent_pow_le A hA hr (n + 1) hlam hnorm.le
private lemma intervalIntegrable_exp_resolvent_pow (A : X →ₗ.[ℂ] X) {φ K : ℝ}
    (hA : IsPazySectorial A 0 φ K) {r ψ : ℝ} (hr : 0 < r) (hψ0 : 0 ≤ ψ) (hψ2 : ψ < φ)
    (t : ℝ) (k : ℕ) : IntervalIntegrable (gammaArcInt (fun lam ↦
      Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ k) r) volume (-ψ) ψ :=
  intervalIntegrable_gammaArc_of_continuousOn hr hψ0 hψ2 (continuousOn_exp_resolvent_pow A hA t k)
private lemma gammaIntegral_smul_sub_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {c₁ c₂ : ℂ} {F₀ F₁ : ℂ → E} {φ r ψ t M : ℝ}
    (hr : 0 < r) (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (hφ : φ < Real.pi) (ht : 0 < t)
    (hderiv : ∀ lam ∈ pazySector 0 φ, HasDerivAt F₀ (c₁ • F₀ lam - c₂ • F₁ lam) lam)
    (hcont₀ : ContinuousOn F₀ (pazySector 0 φ)) (hcont₁ : ContinuousOn F₁ (pazySector 0 φ))
    (hr₀ : IntegrableOn (gammaRayInt F₀ ψ) (Set.Ioi r))
    (hr₁ : IntegrableOn (gammaRayInt F₁ ψ) (Set.Ioi r))
    (ha₀ : IntervalIntegrable (gammaArcInt F₀ r) volume (-ψ) ψ)
    (ha₁ : IntervalIntegrable (gammaArcInt F₁ r) volume (-ψ) ψ)
    (hbd : ∀ {lam : ℂ}, lam ∈ pazySector 0 φ → r ≤ ‖lam‖ → ‖F₀ lam‖ ≤ M * Real.exp (t * lam.re)) :
    c₁ • gammaIntegral F₀ r ψ - c₂ • gammaIntegral F₁ r ψ = 0 := by
  let F' : ℂ → E := fun lam ↦ c₁ • F₀ lam - c₂ • F₁ lam
  have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
  have hray : IntegrableOn (gammaRayInt F' ψ) (Set.Ioi r) :=
    (gammaRayInt_smul_sub_smul c₁ c₂ F₀ F₁ ψ).symm ▸ (hr₀.smul c₁).sub (hr₁.smul c₂)
  have harc : IntervalIntegrable (gammaArcInt F' r) volume (-ψ) ψ :=
    (gammaArcInt_smul_sub_smul c₁ c₂ F₀ F₁ r).symm ▸ (ha₀.smul c₁).sub (ha₁.smul c₂)
  have hpiece (σ R : ℝ) (hR : r ≤ R) (hσ : |σ| = ψ) : IntervalIntegrable (fun s : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) • F' (Complex.sectorRay σ s)) volume r R :=
    (continuousOn_const.smul ((((continuousOn_const (c := c₁)).smul hcont₀).sub
      ((continuousOn_const (c := c₂)).smul hcont₁)).comp (continuous_sectorRay σ).continuousOn
        fun _ hu ↦ sectorRay_mem_pazySector (hσ ▸ hψ2) (lt_of_lt_of_le hr
          (Set.uIcc_of_le hR ▸ hu).1))).intervalIntegrable
  have htrunc (R : ℝ) (hR : r ≤ R) : gammaTruncIntegral F' r ψ R =
      F₀ (Complex.sectorRay ψ R) - F₀ (Complex.sectorRay (-ψ) R) := by
    have hray_s (σ : ℝ) (hσ : |σ| = ψ) : (∫ s in r..R, Complex.exp ((σ : ℂ) * Complex.I) •
        F' (Complex.sectorRay σ s)) = F₀ (Complex.sectorRay σ R) - F₀ (Complex.sectorRay σ r) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hasDerivAt_real_of_complex
        (hderiv _ (sectorRay_mem_pazySector (hσ ▸ hψ2) (lt_of_lt_of_le hr
          (Set.uIcc_of_le hR ▸ hs).1))) (((hasDerivAt_id s).ofReal_comp.mul_const
          _).congr_of_eventuallyEq (Eventually.of_forall (Complex.sectorRay_def σ)) |>.congr_deriv
          (by simp))) (hpiece σ R hR hσ)
    have hneg := hray_s (-ψ) (by rw [abs_neg, abs_of_nonneg hψ0])
    have hp_neg := hpiece (-ψ) R hR (by rw [abs_neg, abs_of_nonneg hψ0])
    simp only [Complex.ofReal_neg] at hneg hp_neg
    have hd_arc (α : ℝ) : HasDerivAt (gammaArcPt r) (Complex.I * gammaArcPt r α) α :=
      (((hasDerivAt_id α).ofReal_comp.mul_const Complex.I).cexp.const_mul
        (r : ℂ)).congr_of_eventuallyEq (Eventually.of_forall (gammaArcPt_def r)) |>.congr_deriv
        (by simp only [id_eq, Complex.ofReal_one, one_mul, gammaArcPt_def]; ring)
    rw [gammaTruncIntegral_def, intervalIntegral.integral_sub (hpiece ψ R hR
        (abs_of_nonneg hψ0)) hp_neg, hray_s ψ (abs_of_nonneg hψ0), hneg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α hα ↦ hasDerivAt_real_of_complex
        (hderiv _ (gammaArcPt_mem_pazySector hr hψ0 hψ2 hα)) (hd_arc α)) harc]
    simp only [gammaArcPt_def, Complex.sectorRay_def]; abel
  have hzero : Tendsto (gammaTruncIntegral F' r ψ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero' (g := fun R : ℝ ↦
        2 * M * Real.exp (t * Real.cos ψ * R)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg ht
          (cos_neg_of_pi_div_two_lt_of_lt_pi hψ1 (hψ2.trans hφ))))).const_mul (2 * M))
    filter_upwards [eventually_ge_atTop r] with R hR
    have hterm (σ : ℝ) (hσ : |σ| = ψ) : ‖F₀ (Complex.sectorRay σ R)‖ ≤ M * Real.exp (t *
        Real.cos ψ * R) := (hbd (sectorRay_mem_pazySector (hσ ▸ hψ2) (lt_of_lt_of_le hr hR))
      (by rwa [Complex.norm_sectorRay σ (lt_of_lt_of_le hr hR).le])).trans_eq (by
        rw [sectorRay_re hσ R]; ring_nf)
    rw [htrunc R hR]; exact (norm_sub_le _ _).trans (by
      nlinarith [hterm ψ (abs_of_nonneg hψ0), hterm (-ψ) (by rw [abs_neg, abs_of_nonneg hψ0])])
  have h0 := tendsto_nhds_unique (tendsto_gammaTruncIntegral_atTop hray) hzero
  rwa [gammaIntegral_smul_sub_smul c₁ c₂ F₀ F₁ hr₀ hr₁ ha₀ ha₁] at h0
private lemma gammaIntegral_exp_resolvent_pow_succ (A : X →ₗ.[ℂ] X) {φ K : ℝ}
    (hA : IsPazySectorial A 0 φ K) {r ψ t : ℝ} (hr : 0 < r) (hψ1 : Real.pi / 2 < ψ)
    (hψ2 : ψ < φ) (ht : 0 < t) (n : ℕ) :
    gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ (n + 2)) r ψ =
      ((t / ((n + 1 : ℕ) : ℝ)) : ℂ) •
        gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ (n + 1)) r ψ := by
  have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
  have hderiv : ∀ lam ∈ pazySector 0 φ, HasDerivAt (fun z ↦ Complex.exp (z * (t : ℂ)) •
      A.resolvent z ^ (n + 1)) ((t : ℂ) • (Complex.exp (lam * (t : ℂ)) •
        A.resolvent lam ^ (n + 1)) - ((n + 1 : ℕ) : ℂ) •
          (Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ (n + 2))) lam := fun lam hsec ↦
    ((((hasDerivAt_id lam).mul_const (t : ℂ)).cexp).smul (hasDerivAt_resolvent_pow A n
      (hA.pazySector_subset hsec))).congr_deriv (by simp only [id_eq, one_mul, mul_smul, smul_neg,
        smul_comm (Complex.exp (lam * (t : ℂ))), add_comm, ← sub_eq_add_neg])
  have heq := (sub_eq_zero.mp (gammaIntegral_smul_sub_smul_eq_zero hr hψ1 hψ2 hA.lt_pi ht hderiv
    (continuousOn_exp_resolvent_pow A hA t (n + 1)) (continuousOn_exp_resolvent_pow A hA t (n + 2))
    (integrableOn_exp_resolvent_pow A hA hr hψ1 hψ2 ht n)
    (integrableOn_exp_resolvent_pow A hA hr hψ1 hψ2 ht (n + 1))
    (intervalIntegrable_exp_resolvent_pow A hA hr hψ0 hψ2 t (n + 1))
    (intervalIntegrable_exp_resolvent_pow A hA hr hψ0 hψ2 t (n + 2))
    (fun {_} hsec hnorm ↦ norm_exp_resolvent_pow_le A hA hr (n + 1) hsec hnorm))).symm
  rw [← one_smul ℂ (gammaIntegral _ r ψ), ← inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
    (Nat.succ_ne_zero n)), ← smul_smul, heq, smul_smul]; congr 1; push_cast; ring

/-- Contour integration by parts (`revision.tex:300-315`):
`(2πi)⁻¹ ∫_Γ e^{λ t} R_A(λ)^{p+2} dλ = (t^{p+1} / (p+1)!) T_t`. -/
theorem dunford_resolvent_pow_eq (A : X →ₗ.[ℂ] X) {φ K : ℝ} (hA : IsPazySectorial A 0 φ K)
    {r ψ t : ℝ} (hr : 0 < r) (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (ht : 0 < t) (p : ℕ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ (p + 2)) r ψ =
      ((t ^ (p + 1) / ((p + 1).factorial : ℝ)) : ℂ) • dunfordTaylorOp A r ψ t := by
  induction p with
  | zero =>
    rw [gammaIntegral_exp_resolvent_pow_succ A hA hr hψ1 hψ2 ht 0, smul_comm]
    simp only [zero_add, pow_one, Nat.cast_one, Nat.factorial_one, dunfordTaylorOp_def]
  | succ p ih =>
    rw [show p + 1 + 2 = p + 2 + 1 by omega, gammaIntegral_exp_resolvent_pow_succ A hA hr hψ1 hψ2
      ht (p + 1), smul_comm, ih, smul_smul]; congr 1; rw [show p + 1 + 1 = p + 2 by omega,
        Nat.factorial_succ (p + 1)]; push_cast; field_simp; ring
end ContourIBP

/-! ### Section 3: Finite Hadamard Expansion `\eqref{HF-3}` and Remainder Decay -/
section FiniteExpansion
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma continuousOn_exp_resolvent_pow_nestedCommutator (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) {φ K : ℝ} (hA : IsPazySectorial A 0 φ K) (t : ℝ)
    (j m : ℕ) (y : X) : ContinuousOn (fun lam ↦ Complex.exp (lam * (t : ℂ)) •
      (A.resolvent lam ^ j) (nestedCommutatorResolventFn A B hAB m lam y)) (pazySector 0 φ) :=
  (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.smul
    (((A.analyticOnNhd_resolvent.continuousOn.mono hA.pazySector_subset).pow j).clm_apply
      ((ContinuousLinearMap.apply ℂ X y).continuous.comp_continuousOn
        ((continuousOn_nestedCommutatorResolventFn A B hAB m).mono hA.pazySector_subset)))
private lemma norm_exp_resolvent_pow_nestedCommutator_le (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) {φ K K₁ η : ℝ} (hA : IsPazySectorial A 0 φ K)
    (hB : HasNestedCommutatorBound A B hAB 0 φ K₁ η) (t : ℝ) (j m : ℕ) (y : X) {lam : ℂ}
    (hsec : lam ∈ pazySector 0 φ) : ‖Complex.exp (lam * (t : ℂ)) • (A.resolvent lam ^ j)
      (nestedCommutatorResolventFn A B hAB m lam y)‖ ≤
      (K₁ * K ^ j * η ^ m * ‖y‖) * Real.exp (t * lam.re) / ‖lam‖ ^ (j + 1) := by
  have hK := hA.k_pos; have hK₁ := hB.k1_pos; have hη := hB.eta_pos
  have hlam := hA.pazySector_subset hsec
  have hQ : ‖nestedCommutatorResolventFn A B hAB m lam y‖ ≤ (K₁ * η ^ m / ‖lam‖) * ‖y‖ := by
    rw [nestedCommutatorResolventFn_of_mem A B hAB m hlam]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa using hB.norm_le m hsec hlam) (norm_nonneg y))
  rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, mul_comm lam.re]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    ((norm_clm_pow_le _ j).trans (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using hA.norm_resolvent_le hsec) j)) hQ (norm_nonneg _) (by positivity)))
    (Real.exp_nonneg _)).trans_eq (by rw [div_pow, pow_succ]; ring)
private lemma integrableOn_exp_resolvent_pow_nestedCommutator (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) {φ K K₁ η : ℝ} (hA : IsPazySectorial A 0 φ K)
    (hB : HasNestedCommutatorBound A B hAB 0 φ K₁ η) {r ψ t : ℝ} (hr : 0 < r)
    (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (ht : 0 < t) (j m : ℕ) (y : X) :
    IntegrableOn (gammaRayInt (fun lam ↦ Complex.exp (lam * (t : ℂ)) •
      (A.resolvent lam ^ j) (nestedCommutatorResolventFn A B hAB m lam y)) ψ) (Set.Ioi r) := by
  have hK := hA.k_pos; have hK₁ := hB.k1_pos; have hη := hB.eta_pos
  exact integrableOn_gammaRay_of_bound hr hψ1 hψ2 hA.lt_pi ht (M := (K₁ * K ^ j * η ^ m *
      ‖y‖) / r ^ (j + 1)) (continuousOn_exp_resolvent_pow_nestedCommutator A B hAB hA t j m y)
    fun {_} hsec _ ↦ (norm_exp_resolvent_pow_nestedCommutator_le A B hAB hA hB t j m y
      hsec).trans (by rw [div_mul_eq_mul_div]; gcongr)
private lemma integrableOn_exp_resolvent_pow_apply (A : X →ₗ.[ℂ] X) {φ K : ℝ}
    (hA : IsPazySectorial A 0 φ K) {r ψ t : ℝ} (hr : 0 < r) (hψ1 : Real.pi / 2 < ψ)
    (hψ2 : ψ < φ) (ht : 0 < t) (k : ℕ) (v : X) : IntegrableOn (gammaRayInt (fun lam ↦
      Complex.exp (lam * (t : ℂ)) • (A.resolvent lam ^ (k + 1)) v) ψ) (Set.Ioi r) :=
  IntegrableOn.congr_fun ((ContinuousLinearMap.apply ℂ X v).integrable_comp
    (integrableOn_exp_resolvent_pow A hA hr hψ1 hψ2 ht k)) (fun _ _ ↦ rfl) measurableSet_Ioi
private lemma intervalIntegrable_exp_resolvent_pow_apply (A : X →ₗ.[ℂ] X) {φ K : ℝ}
    (hA : IsPazySectorial A 0 φ K) {r ψ : ℝ} (hr : 0 < r) (hψ0 : 0 ≤ ψ) (hψ2 : ψ < φ)
    (t : ℝ) (k : ℕ) (v : X) : IntervalIntegrable (gammaArcInt (fun lam ↦
      Complex.exp (lam * (t : ℂ)) • (A.resolvent lam ^ (k + 1)) v) r) volume (-ψ) ψ :=
  intervalIntegrable_iff.mpr <| IntegrableOn.congr_fun ((ContinuousLinearMap.apply ℂ X v
    ).integrable_comp (intervalIntegrable_iff.mp (intervalIntegrable_exp_resolvent_pow A hA hr
      hψ0 hψ2 t (k + 1)))) (fun _ _ ↦ rfl) measurableSet_uIoc
private lemma gammaIntegral_exp_resolvent_pow_nestedCommutator_split (A B : X →ₗ.[ℂ] X)
    (hAB : HasNestedCommutators A B) {φ K K₁ η : ℝ} (hA : IsPazySectorial A 0 φ K)
    (hB : HasNestedCommutatorBound A B hAB 0 φ K₁ η) {r ψ t : ℝ} (hr : 0 < r)
    (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (ht : 0 < t) (m : ℕ) (x : A.domain) :
    gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) •
        (A.resolvent lam ^ m) (nestedCommutatorResolventFn A B hAB m lam (x : X))) r ψ =
      gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) •
        (A.resolvent lam ^ (m + 1)) (nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩)) r ψ +
      gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) • (A.resolvent lam ^ (m + 1))
        (nestedCommutatorResolventFn A B hAB (m + 1) lam (x : X))) r ψ := by
  have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
  let G₁ : ℂ → X := fun lam ↦ Complex.exp (lam * (t : ℂ)) •
    (A.resolvent lam ^ (m + 1)) (nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩)
  let G₂ : ℂ → X := fun lam ↦ Complex.exp (lam * (t : ℂ)) •
    (A.resolvent lam ^ (m + 1)) (nestedCommutatorResolventFn A B hAB (m + 1) lam (x : X))
  have hsplit {lam : ℂ} (hsec : lam ∈ pazySector 0 φ) : Complex.exp (lam * (t : ℂ)) •
      (A.resolvent lam ^ m) (nestedCommutatorResolventFn A B hAB m lam (x : X)) =
      G₁ lam + G₂ lam := by
    have hlam := hA.pazySector_subset hsec; dsimp only [G₁, G₂]
    rw [nestedCommutatorResolventFn_of_mem A B hAB m hlam,
      nestedCommutatorResolventFn_of_mem A B hAB (m + 1) hlam, ← smul_add]
    refine congrArg _ (by rw [eq_add_of_sub_eq (nestedCommutatorResolvent_sub_apply A B hAB m hlam
      x.2), ContinuousLinearMap.map_add, add_comm]; simp only [pow_succ,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply])
  trans gammaIntegral (fun lam ↦ G₁ lam + G₂ lam) r ψ
  · rw [gammaIntegral_def, gammaIntegral_def]; congr 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun _ hs ↦ by
        rw [hsplit (sectorRay_mem_pazySector (by rwa [abs_of_nonneg hψ0]) (hr.trans hs)), hsplit
          (sectorRay_mem_pazySector (by rwa [abs_neg, abs_of_nonneg hψ0]) (hr.trans hs))]
    · exact intervalIntegral.integral_congr fun _ hα ↦ by
        rw [hsplit (gammaArcPt_mem_pazySector hr hψ0 hψ2 hα)]
  · simpa only [one_smul, neg_smul, sub_neg_eq_add] using gammaIntegral_smul_sub_smul 1 (-1) G₁ G₂
      (integrableOn_exp_resolvent_pow_apply A hA hr hψ1 hψ2 ht m _)
      (integrableOn_exp_resolvent_pow_nestedCommutator A B hAB hA hB hr hψ1 hψ2 ht (m + 1) _ _)
      (intervalIntegrable_exp_resolvent_pow_apply A hA hr hψ0 hψ2 t m _)
      (intervalIntegrable_gammaArc_of_continuousOn hr hψ0 hψ2
        (continuousOn_exp_resolvent_pow_nestedCommutator A B hAB hA t (m + 1) (m + 1) (x : X)))

/-- Finite-order unbounded Hadamard expansion `\eqref{HF-3}` (`revision.tex:228-232`). -/
theorem hadamard_finite_expansion_zero (A B : X →ₗ.[ℂ] X) {φ K K₁ η : ℝ}
    (hA : IsPazySectorial A 0 φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB 0 φ K₁ η) {r ψ t : ℝ} (hr : 0 < r)
    (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (ht : 0 < t) (x : A.domain) (N : ℕ) :
    B ⟨(semigroupOfPazy A hA).realOperator t (x : X), nestedCommutator_zero A B ▸
        hAB.domain_le 0 (semigroupOfPazy_apply_mem_domain A hA ht (x : X))⟩ =
      (semigroupOfPazy A hA).realOperator t (∑ m ∈ Finset.range (N + 1),
        (t ^ m / (m.factorial : ℝ)) • nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩) +
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) •
        (A.resolvent lam ^ (N + 1)) (nestedCommutatorResolventFn A B hAB (N + 1) lam (x : X)))
        r ψ := by
  have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
  have hdunford_op (v : X) : dunfordTaylorOp A r ψ t v =
      (semigroupOfPazy A hA).realOperator t v := by
    rw [dunfordTaylorOp_eq_semigroupOfPazy A hA hr hψ1 hψ2 ht,
      StronglyContinuousSemigroup.complexLinearOperator_apply,
      ← StronglyContinuousSemigroup.realOperator_def]
  have hdunford (v : X) : (2 * Real.pi * Complex.I : ℂ)⁻¹ • gammaIntegral (fun lam ↦
      Complex.exp (lam * (t : ℂ)) • A.resolvent lam v) r ψ =
      (semigroupOfPazy A hA).realOperator t v := by
    rw [← hdunford_op v, dunfordTaylorOp_def, _root_.smul_apply, gammaIntegral_clm_apply _ r ψ
      v (by simpa [zero_add, pow_one] using integrableOn_exp_resolvent_pow A hA hr hψ1 hψ2 ht 0)
      (by simpa [pow_one] using intervalIntegrable_exp_resolvent_pow A hA hr hψ0 hψ2 t 1)]
    simp only [_root_.smul_apply]
  induction N with
  | zero =>
    let F₀ : ℂ → X := fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam (x : X)
    let G₀ : ℂ → X := fun lam ↦
      Complex.exp (lam * (t : ℂ)) • nestedCommutatorResolventFn A B hAB 0 lam (x : X)
    have hpt : ∀ lam ∈ pazySector 0 φ, ∃ h : F₀ lam ∈ B.domain, B ⟨F₀ lam, h⟩ = G₀ lam := by
      intro lam hsec; have hlam := hA.pazySector_subset hsec
      have hm0 : A.resolvent lam (x : X) ∈ B.domain := nestedCommutator_zero A B ▸
        hAB.domain_le 0 (LinearPMap.resolvent_mem_domain hlam (x : X))
      refine ⟨B.domain.smul_mem _ hm0, ?_⟩
      rw [show (⟨F₀ lam, B.domain.smul_mem _ hm0⟩ : B.domain) = Complex.exp (lam * (t : ℂ)) •
          ⟨A.resolvent lam (x : X), hm0⟩ from Subtype.ext rfl, B.map_smul]; dsimp only [G₀]
      rw [nestedCommutatorResolventFn_of_mem A B hAB 0 hlam, nestedCommutatorResolvent_apply]
      exact congrArg (Complex.exp (lam * (t : ℂ)) • ·) ((LinearPMap.dExt_iff.mp
        (nestedCommutator_zero A B)).2 (x := ⟨_, _⟩) (y := ⟨_, hm0⟩) rfl).symm
    have hFr : IntegrableOn (gammaRayInt F₀ ψ) (Set.Ioi r) := by
      simpa [F₀] using integrableOn_exp_resolvent_pow_apply A hA hr hψ1 hψ2 ht 0 x
    have hGr : IntegrableOn (gammaRayInt G₀ ψ) (Set.Ioi r) := by
      simpa only [G₀, pow_zero, _root_.one_apply_eq_self] using
        integrableOn_exp_resolvent_pow_nestedCommutator A B hAB hA hB hr hψ1 hψ2 ht 0 0 (x : X)
    have hFa : IntervalIntegrable (gammaArcInt F₀ r) volume (-ψ) ψ := by
      simpa [F₀] using intervalIntegrable_exp_resolvent_pow_apply A hA hr hψ0 hψ2 t 0 x
    have hGa : IntervalIntegrable (gammaArcInt G₀ r) volume (-ψ) ψ := by
      simpa only [G₀, pow_zero, _root_.one_apply_eq_self] using
        intervalIntegrable_gammaArc_of_continuousOn hr hψ0 hψ2
          (continuousOn_exp_resolvent_pow_nestedCommutator A B hAB hA t 0 0 (x : X))
    obtain ⟨hmem_int, hB_int⟩ := closed_apply_gammaIntegral ((hasNestedCommutators_iff
      A B).mp hAB).1 F₀ G₀ r ψ (fun _ hs ↦ hpt _ (sectorRay_mem_pazySector (by rwa
      [abs_of_nonneg hψ0]) (hr.trans hs))) (fun _ hs ↦ hpt _ (sectorRay_mem_pazySector
      (by rwa [abs_neg, abs_of_nonneg hψ0]) (hr.trans hs))) (fun _ hα ↦ hpt _
      (gammaArcPt_mem_pazySector hr hψ0 hψ2 hα)) hFr hGr hFa hGa
    have hsp := gammaIntegral_exp_resolvent_pow_nestedCommutator_split A B hAB hA hB hr hψ1
      hψ2 ht 0 x; simp only [pow_zero, _root_.one_apply_eq_self, zero_add, pow_one] at hsp
    dsimp only [G₀] at hB_int; rw [show (⟨(semigroupOfPazy A hA).realOperator t (x : X),
      nestedCommutator_zero A B ▸ hAB.domain_le 0 (semigroupOfPazy_apply_mem_domain A hA ht
        (x : X))⟩ : B.domain) = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ⟨gammaIntegral F₀ r ψ,
      hmem_int⟩ from Subtype.ext (hdunford (x : X)).symm, B.map_smul, hB_int, hsp, smul_add,
      hdunford _]; simp only [Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add, pow_one]
  | succ p ih =>
    let Qp1 : X := nestedCommutator A B (p + 1) ⟨x, hAB.domain_le (p + 1) x.2⟩
    have hclm := gammaIntegral_clm_apply
      (fun lam ↦ Complex.exp (lam * (t : ℂ)) • A.resolvent lam ^ (p + 2)) r ψ Qp1 (by
        simpa only [Nat.add_assoc] using integrableOn_exp_resolvent_pow A hA hr hψ1 hψ2 ht
          (p + 1)) (intervalIntegrable_exp_resolvent_pow A hA hr hψ0 hψ2 t (p + 2))
    simp only [_root_.smul_apply] at hclm
    have hibp := congrArg (· Qp1) (dunford_resolvent_pow_eq A hA hr hψ1 hψ2 ht p)
    rw [_root_.smul_apply, hclm, _root_.smul_apply, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ofReal_smul_eq, hdunford_op, ← ContinuousLinearMap.map_smul] at hibp
    rw [ih, gammaIntegral_exp_resolvent_pow_nestedCommutator_split A B hAB hA hB hr hψ1 hψ2 ht
        (p + 1) x, smul_add, show (2 * Real.pi * Complex.I : ℂ)⁻¹ • gammaIntegral (fun lam ↦
        Complex.exp (lam * (t : ℂ)) • (A.resolvent lam ^ (p + 1 + 1)) Qp1) r ψ =
      (semigroupOfPazy A hA).realOperator t ((t ^ (p + 1) / ((p + 1).factorial : ℝ)) • Qp1)
        from hibp, ← add_assoc, ← ContinuousLinearMap.map_add, Finset.sum_range_succ _ (p + 1)]

/-- Explicit norm bound on the Hadamard remainder integral (`revision.tex:318-355`). -/
theorem hadamard_remainder_norm_le (A B : X →ₗ.[ℂ] X) {φ K K₁ η : ℝ}
    (hA : IsPazySectorial A 0 φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB 0 φ K₁ η) {r ψ t : ℝ} (hr : 0 < r)
    (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (ht : 0 < t) (x : A.domain) (N : ℕ) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • gammaIntegral (fun lam ↦ Complex.exp (lam * (t : ℂ)) •
        (A.resolvent lam ^ (N + 1))
          (nestedCommutatorResolventFn A B hAB (N + 1) lam (x : X))) r ψ‖ ≤
      (2 * Real.pi)⁻¹ * (K₁ * K * η * (K * η / r) ^ N * (2 * Real.exp (-r * t * |Real.cos ψ|) /
        (((N + 1 : ℕ) : ℝ) * r) + 2 * ψ * Real.exp (r * t) / r) * ‖(x : X)‖) := by
  have hK := hA.k_pos; have hK₁ := hB.k1_pos; have hη := hB.eta_pos
  have hψ0 : 0 ≤ ψ := by linarith [Real.pi_pos]
  have hcos : Real.cos ψ < 0 := cos_neg_of_pi_div_two_lt_of_lt_pi hψ1 (hψ2.trans hA.lt_pi)
  let F : ℂ → X := fun lam ↦ Complex.exp (lam * (t : ℂ)) •
    (A.resolvent lam ^ (N + 1)) (nestedCommutatorResolventFn A B hAB (N + 1) lam (x : X))
  let C : ℝ := K₁ * K ^ (N + 1) * η ^ (N + 1) * ‖(x : X)‖
  have htrunc_le (R : ℝ) (hR : r ≤ R) : ‖gammaTruncIntegral F r ψ R‖ ≤ C / r ^ (N + 1) *
      (2 * Real.exp (-r * t * |Real.cos ψ|) / ((N + 1 : ℕ) : ℝ) + 2 * ψ * Real.exp (r * t)) := by
    have hR0 : 0 < R := lt_of_lt_of_le hr hR
    let g : ℝ → ℝ := fun s ↦ 2 * C * Real.exp (-r * t * |Real.cos ψ|) * s ^ (-((N + 2 : ℕ) : ℤ))
    have hray_bound : ∀ s ∈ Set.Ioc r R, ‖gammaRayInt F ψ s‖ ≤ g s := fun s hs ↦ by
      have hterm (σ : ℝ) (hσ : |σ| = ψ) : ‖Complex.exp ((σ : ℂ) * Complex.I) •
          F (Complex.sectorRay σ s)‖ ≤
          C * Real.exp (-r * t * |Real.cos ψ|) * s ^ (-((N + 2 : ℕ) : ℤ)) := by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (norm_exp_resolvent_pow_nestedCommutator_le A B hAB hA hB t (N + 1) (N + 1) (x : X)
          (sectorRay_mem_pazySector (hσ ▸ hψ2) (hr.trans hs.1))).trans ?_
        rw [sectorRay_re hσ s, Complex.norm_sectorRay σ (hr.trans hs.1).le, div_eq_mul_inv,
          zpow_neg, zpow_natCast]
        have hexp : Real.exp (t * (s * Real.cos ψ)) ≤ Real.exp (-r * t * |Real.cos ψ|) := by
          rw [Real.exp_le_exp, abs_of_neg hcos]; nlinarith [mul_le_mul_of_nonpos_right
            (mul_le_mul_of_nonneg_left hs.1.le ht.le) hcos.le]
        have hs0 : 0 < s := hr.trans hs.1; dsimp only [C]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
      have h1 := hterm (-ψ) (by rw [abs_neg, abs_of_nonneg hψ0])
      simp only [Complex.ofReal_neg] at h1
      exact (norm_sub_le _ _).trans (by dsimp only [g]; linarith [hterm ψ (abs_of_nonneg hψ0)])
    have hray_int_bound : ‖∫ s in r..R, gammaRayInt F ψ s‖ ≤
        2 * C * Real.exp (-r * t * |Real.cos ψ|) / (((N + 1 : ℕ) : ℝ) * r ^ (N + 1)) := by
      have hle_zpow : ∫ s in r..R, s ^ (-((N + 2 : ℕ) : ℤ)) ≤
          1 / (((N + 1 : ℕ) : ℝ) * r ^ (N + 1)) := by
        rw [integral_zpow (Or.inr ⟨by omega, fun h ↦ by rw [Set.uIcc_of_le hR] at h; linarith
          [h.1]⟩), show (-((N + 2 : ℕ) : ℤ)) + 1 = -((N + 1 : ℕ) : ℤ) by omega]
        simp only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast]; rw [show
          (-((N + 2 : ℕ) : ℝ) + 1) = -((N + 1 : ℕ) : ℝ) by push_cast; ring, div_neg, ← neg_div,
          neg_sub]; exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity))
          (by positivity)).trans_eq (by rw [← one_div, div_div, mul_comm])
      have hg_int : IntervalIntegrable g volume r R := (continuousOn_const.mul
        (continuousOn_id.zpow₀ _ fun _ hu ↦ Or.inl (lt_of_lt_of_le hr
          (Set.uIcc_of_le hR ▸ hu).1).ne')).intervalIntegrable
      exact ((intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ hray_bound)
        hg_int).trans_eq (intervalIntegral.integral_const_mul _ _)).trans
        ((mul_le_mul_of_nonneg_left hle_zpow (by positivity)).trans_eq (by ring))
    have harc_int_bound : ‖∫ α in (-ψ)..ψ, gammaArcInt F r α‖ ≤
        (C * Real.exp (r * t)) / r ^ (N + 1) * (2 * ψ) := by
      have harc_le (α : ℝ) (hα : α ∈ Set.uIoc (-ψ) ψ) :
          ‖gammaArcInt F r α‖ ≤ C * Real.exp (r * t) / r ^ (N + 1) := by
        have hre : t * (gammaArcPt r α).re ≤ r * t := by
          rw [gammaArcPt_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero, Complex.exp_ofReal_mul_I_re, mul_comm r t]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le (Real.cos_le_one _)) ht.le
        have h1 := norm_exp_resolvent_pow_nestedCommutator_le A B hAB hA hB t (N + 1) (N + 1)
          (x : X) (gammaArcPt_mem_pazySector hr hψ0 hψ2 (Set.uIoc_subset_uIcc hα))
        rw [norm_gammaArcPt hr] at h1; rw [norm_smul, norm_mul, Complex.norm_I, one_mul,
          norm_gammaArcPt hr]
        exact (mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)) (by positivity)))
          hr.le).trans_eq (by dsimp only [C]; rw [pow_succ (r : ℝ) (N + 1)]; field_simp)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const harc_le).trans_eq
        (by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)])
    rw [gammaTruncIntegral_def]
    exact (norm_add_le _ _).trans ((add_le_add hray_int_bound harc_int_bound).trans_eq (by ring))
  have hlim_le := le_of_tendsto (tendsto_gammaTruncIntegral_atTop
    (integrableOn_exp_resolvent_pow_nestedCommutator A B hAB hA hB hr hψ1 hψ2 ht (N + 1) (N + 1)
      (x : X))).norm ((eventually_ge_atTop r).mono htrunc_le)
  rw [norm_smul, show ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by rw [norm_inv,
    norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  refine mul_le_mul_of_nonneg_left (hlim_le.trans_eq (by
    dsimp only [C]; rw [pow_succ, pow_succ, div_pow, mul_pow]; field_simp; ring)) (by positivity)

/-- Convergence to `0` of the Hadamard remainder integral (`revision.tex:356-364`) for `r > K η`. -/
theorem hadamard_remainder_tendsto_zero (A B : X →ₗ.[ℂ] X) {φ K K₁ η : ℝ}
    (hA : IsPazySectorial A 0 φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB 0 φ K₁ η) {r ψ t : ℝ} (hr : K * η < r)
    (hψ1 : Real.pi / 2 < ψ) (hψ2 : ψ < φ) (ht : 0 < t) (x : A.domain) :
    Tendsto (fun N : ℕ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ • gammaIntegral (fun lam ↦
        Complex.exp (lam * (t : ℂ)) • (A.resolvent lam ^ (N + 1))
          (nestedCommutatorResolventFn A B hAB (N + 1) lam (x : X))) r ψ) atTop (𝓝 0) := by
  have hr_pos : 0 < r := (mul_pos hA.k_pos hB.eta_pos).trans hr; have hK₁ := hB.k1_pos
  have hK := hA.k_pos; have hη := hB.eta_pos; let C₀ : ℝ := (2 * Real.pi)⁻¹ * (K₁ * K * η *
    (2 * Real.exp (-r * t * |Real.cos ψ|) / r + 2 * ψ * Real.exp (r * t) / r) * ‖(x : X)‖)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hr_pos).mpr hr)).const_mul C₀)
  refine (hadamard_remainder_norm_le A B hA hAB hB hr_pos hψ1 hψ2 ht x N).trans ?_
  have hle_N : 2 * Real.exp (-r * t * |Real.cos ψ|) / (((N + 1 : ℕ) : ℝ) * r) +
      2 * ψ * Real.exp (r * t) / r ≤
      2 * Real.exp (-r * t * |Real.cos ψ|) / r + 2 * ψ * Real.exp (r * t) / r := by
    gcongr; exact le_mul_of_one_le_left hr_pos.le (by exact_mod_cast Nat.succ_pos N)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_N
    (by positivity)) (norm_nonneg _)) (by positivity)).trans_eq (by dsimp only [C₀]; ring)
end FiniteExpansion

/-! ### Section 4: Main Result of Section 3 — Lemma 1 -/
section HadamardFormula
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Domain invariance for `x ∈ D(A)` under `(semigroupOfPazy A hA).realOperator t` for `t ≥ 0`. -/
theorem semigroupOfPazy_mem_domain_of_nonneg (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) {t : ℝ} (ht : 0 ≤ t) (x : A.domain) :
    (semigroupOfPazy A hA).realOperator t (x : X) ∈ A.domain := ht.eq_or_lt.elim
  (fun h ↦ by subst h; rw [StronglyContinuousSemigroup.realOperator_zero]; exact x.2)
  (fun ht_pos ↦ semigroupOfPazy_apply_mem_domain A hA ht_pos (x : X))

/-- Exponential shift scaling between `semigroupOfPazy A` and `semigroupOfPazy (A - a I)`
(`WLOG a = 0`, `revision.tex:226`). -/
theorem semigroupOfPazy_subScalar_realOperator (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) {t : ℝ} (ht : 0 ≤ t) :
    (semigroupOfPazy A hA).realOperator t = Real.exp (a * t) •
      (semigroupOfPazy (LinearPMap.subScalar A (a : ℂ))
        (isPazySectorial_subScalar hA)).realOperator t := by
  have hS := isComplexLinear_semigroupOfPazy A hA
  rw [← semigroupOfPazy_eq_of_complexGenerator (hS.expShift a) (isPazySectorial_subScalar hA) (by
      rw [StronglyContinuousSemigroup.complexGenerator_expShift _ hS a,
        complexGenerator_semigroupOfPazy]),
    StronglyContinuousSemigroup.expShift_realOperator_of_nonneg _ a t ht, smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul]

/-- **Unbounded Hadamard commutator formula** (Lemma 1, `\eqref{HF-2}`, `revision.tex:208-222`):
under `IsPazySectorial A a φ K`, `HasNestedCommutators A B`, and `\eqref{ComIneq}`
(`HasNestedCommutatorBound A B hAB a φ K₁ η`), for all `t ≥ 0` and `x ∈ D(A)`,
`B (T_t x) = T_t (∑' m, (t^m / m!) • {B, A^m} x)`. -/
theorem hadamard_sectorial_formula (A B : X →ₗ.[ℂ] X) {a φ K K₁ η : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) {t : ℝ} (ht : 0 ≤ t) (x : A.domain) :
    B ⟨(semigroupOfPazy A hA).realOperator t (x : X), nestedCommutator_zero A B ▸
        hAB.domain_le 0 (semigroupOfPazy_mem_domain_of_nonneg A hA ht x)⟩ =
      (semigroupOfPazy A hA).realOperator t (∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) •
        nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have htsum : (∑' m : ℕ, ((0 : ℝ) ^ m / (m.factorial : ℝ)) • nestedCommutator A B m
        ⟨x, hAB.domain_le m x.2⟩) = B ⟨(x : X), nestedCommutator_zero A B ▸ hAB.domain_le 0 x.2⟩ :=
      (tsum_eq_single 0 fun m hm ↦ by simp [hm]).trans (by
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
        exact (LinearPMap.dExt_iff.mp (nestedCommutator_zero A B)).2 (x := ⟨_, _⟩)
          (y := ⟨_, _⟩) rfl)
    rw [show (⟨(semigroupOfPazy A hA).realOperator 0 (x : X), nestedCommutator_zero A B ▸
          hAB.domain_le 0 (semigroupOfPazy_mem_domain_of_nonneg A hA ht x)⟩ : B.domain) =
        ⟨(x : X), nestedCommutator_zero A B ▸ hAB.domain_le 0 x.2⟩ from Subtype.ext (by
          dsimp only; rw [StronglyContinuousSemigroup.realOperator_zero]; rfl), htsum,
      StronglyContinuousSemigroup.realOperator_zero, ContinuousLinearMap.id_apply]
  · let A₀ := LinearPMap.subScalar A (a : ℂ); let hA₀ := isPazySectorial_subScalar hA
    let hAB₀ := hasNestedCommutators_subScalar hAB (a : ℂ)
    let x₀ : A₀.domain := ⟨(x : X), (LinearPMap.subScalar_domain A (a : ℂ)).symm ▸ x.2⟩
    have hshift := semigroupOfPazy_subScalar_realOperator A hA ht
    have hB₀ := hasNestedCommutatorBound_subScalar hB
    have hlim := (((semigroupOfPazy A₀ hA₀).realOperator t).continuous.continuousAt.tendsto.comp
      ((summable_nestedCommutator_series hA₀ hB₀ t x₀).hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1))).add (hadamard_remainder_tendsto_zero A₀ B hA₀ hAB₀ hB₀
          (r := K * η + 1) (ψ := (Real.pi / 2 + φ) / 2) (by linarith)
          (by linarith [hA₀.pi_div_two_lt]) (by linarith [hA₀.pi_div_two_lt]) ht_pos x₀)
    rw [add_zero] at hlim
    have hzero : B ⟨(semigroupOfPazy A₀ hA₀).realOperator t (x₀ : X),
        nestedCommutator_zero A₀ B ▸ hAB₀.domain_le 0
          (semigroupOfPazy_apply_mem_domain A₀ hA₀ ht_pos (x₀ : X))⟩ =
        (semigroupOfPazy A₀ hA₀).realOperator t (∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) •
          nestedCommutator A₀ B m ⟨(x₀ : X), hAB₀.domain_le m x₀.2⟩) :=
      tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun N ↦
        (hadamard_finite_expansion_zero A₀ B hA₀ hAB₀ hB₀ ((mul_pos hA₀.k_pos hB₀.eta_pos).trans
          (by linarith : K * η < K * η + 1)) (by linarith [hA₀.pi_div_two_lt])
          (by linarith [hA₀.pi_div_two_lt]) ht_pos x₀ N).symm)
    have htsum_eq : (∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) • nestedCommutator A₀ B m
        ⟨(x₀ : X), hAB₀.domain_le m x₀.2⟩) = ∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) •
        nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩ := tsum_congr fun m ↦
      congrArg ((t ^ m / (m.factorial : ℝ)) • ·) ((LinearPMap.dExt_iff.mp
        (nestedCommutator_subScalar A B (a : ℂ) m)).2 (x := ⟨_, hAB₀.domain_le m x₀.2⟩)
        (y := ⟨_, hAB.domain_le m x.2⟩) rfl)
    rw [show (⟨(semigroupOfPazy A hA).realOperator t (x : X), nestedCommutator_zero A B ▸
          hAB.domain_le 0 (semigroupOfPazy_mem_domain_of_nonneg A hA ht x)⟩ : B.domain) =
        ((Real.exp (a * t) : ℝ) : ℂ) • ⟨(semigroupOfPazy A₀ hA₀).realOperator t (x₀ : X),
          nestedCommutator_zero A₀ B ▸ hAB₀.domain_le 0 (semigroupOfPazy_apply_mem_domain A₀ hA₀
            ht_pos (x₀ : X))⟩ from Subtype.ext (by dsimp only; rw [ofReal_smul_eq, hshift]; rfl),
      B.map_smul, ofReal_smul_eq, hzero, htsum_eq, hshift, _root_.smul_apply]
end HadamardFormula
end Papers.arxiv_2308_05615
end
