module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.CartwrightMcMullen
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Riemann–Liouville and Causal Convolution Operators on $C([a, b])$

Develops the $C([a, b])$ operator infrastructure supporting the Section 1 remark of Daniel Cao
Labora, *"An extension of the Cartwright-McMullen theorem in fractional calculus for the smooth
Stieltjes case"*, `arXiv:2309.07148v1` (l. 90):

1. **Clamping, $L^1[a, b]$ embedding, and Weierstrass density**: `contClamp`, `contToL1` (injective
   for $a < b$), `polyToCont`, and sup-norm density of polynomials in $C([a, b])$.
2. **Continuous Riemann–Liouville operator**: `riemannLiouvilleContCLM a b α` in
   $\mathcal{B}(C([a, b]))$ with Proposition 1.2 properties (norm bound
   $(b - a)^\alpha / \Gamma(\alpha + 1)$, Index Law, operator-norm continuity on $(0, \infty)$, and
   injectivity for $a < b$).
3. **Continuous causal convolution operator**: `convContCLM a b` in
   $\mathcal{B}(C([a, b]), \mathcal{B}(C([a, b])))$ with operator-norm bound, commutativity,
   action on $1$, and polynomial-kernel identity $C_a((t - a)^k) = k! \, (I_{a^+}^1)^{k+1}$.

## Main declarations

* `Papers.«arxiv-2309.07148».contClamp`,
  `Papers.«arxiv-2309.07148».contToL1`,
  `Papers.«arxiv-2309.07148».contToL1_injective`,
  `Papers.«arxiv-2309.07148».polyToCont`,
  `Papers.«arxiv-2309.07148».exists_polyToCont_norm_sub_lt`
* `Papers.«arxiv-2309.07148».riemannLiouvilleContCLM`,
  `Papers.«arxiv-2309.07148».norm_riemannLiouvilleContCLM_le`,
  `Papers.«arxiv-2309.07148».riemannLiouvilleContCLM_add`,
  `Papers.«arxiv-2309.07148».continuous_riemannLiouvilleContCLM`,
  `Papers.«arxiv-2309.07148».continuousOn_riemannLiouvilleContCLM`,
  `Papers.«arxiv-2309.07148».injective_riemannLiouvilleContCLM`
* `Papers.«arxiv-2309.07148».convContCLM`,
  `Papers.«arxiv-2309.07148».norm_convContCLM_apply_le`,
  `Papers.«arxiv-2309.07148».convContCLM_comm`,
  `Papers.«arxiv-2309.07148».convContCLM_const_one`,
  `Papers.«arxiv-2309.07148».convContCLM_polyToCont_X_sub_pow`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 1):
  $\mathcal{C}([a, b])$ analogue (l. 90) of Proposition 1.2 (`\label{Prop}`), Eq. (1.1)
  (`\label{Eq}`), and causal convolution $C_a$.
-/

public section

namespace Papers.arxiv_2309_07148

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

/-! ### Clamped Extensions and $L^1[a, b]$ Embedding of $C([a, b])$ -/

section ClampingAndL1

/-- Canonical clamped extension of $f \in C([a, b])$ ($a \le b$) to $\mathbb{R}$. -/
noncomputable def contClamp {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) (t : ℝ) : ℝ :=
  f ⟨max a (min b t), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩

/-- Continuity of `contClamp hab f` on $\mathbb{R}$. -/
theorem continuous_contClamp {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    Continuous (contClamp hab f) :=
  f.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)

/-- Agreement of `contClamp hab f` with `f` on $[a, b]$. -/
theorem contClamp_apply {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) {t : ℝ}
    (ht : t ∈ Icc a b) : contClamp hab f t = f ⟨t, ht⟩ :=
  congrArg f (Subtype.ext (by simp [min_eq_right ht.2, max_eq_right ht.1]))

private lemma norm_contClamp_le {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) (t : ℝ) :
    ‖contClamp hab f t‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

private lemma contClamp_add {a b : ℝ} (hab : a ≤ b) (f g : C(Icc a b, ℝ)) (t : ℝ) :
    contClamp hab (f + g) t = contClamp hab f t + contClamp hab g t := rfl

private lemma contClamp_smul {a b : ℝ} (hab : a ≤ b) (c : ℝ) (f : C(Icc a b, ℝ)) (t : ℝ) :
    contClamp hab (c • f) t = c * contClamp hab f t := rfl

private lemma memLp_contClamp {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    MemLp (contClamp hab f) 1 (volume.restrict (Icc a b)) :=
  memLp_one_iff_integrable.mpr (continuous_contClamp hab f).continuousOn.integrableOn_Icc

/-- Canonical embedding of $C([a, b])$ ($a \le b$) into $L^1[a, b]$. -/
noncomputable def contToL1 {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    Lp ℝ 1 (volume.restrict (Icc a b)) :=
  (memLp_contClamp hab f).toLp (contClamp hab f)

/-- Almost-everywhere evaluation formula for `contToL1`. -/
theorem coeFn_contToL1 {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    (contToL1 hab f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] contClamp hab f :=
  (memLp_contClamp hab f).coeFn_toLp

/-- Injectivity of `contToL1` on $[a, b]$ whenever $a < b$. -/
theorem contToL1_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (contToL1 hab.le) := by
  intro f g hfg
  have hae : contClamp hab.le f =ᵐ[volume.restrict (Icc a b)] contClamp hab.le g :=
    (coeFn_contToL1 hab.le f).symm.trans (hfg ▸ coeFn_contToL1 hab.le g)
  ext ⟨t, ht⟩
  by_contra hne
  have hdiff_cont : Continuous (fun s ↦ contClamp hab.le f s - contClamp hab.le g s) :=
    (continuous_contClamp hab.le f).sub (continuous_contClamp hab.le g)
  have hpos_val : 0 < |contClamp hab.le f t - contClamp hab.le g t| :=
    abs_pos.mpr (sub_ne_zero.mpr <| by simpa [contClamp_apply hab.le _ ht] using hne)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hdiff_cont.continuousAt
    |contClamp hab.le f t - contClamp hab.le g t| hpos_val
  have hne_ne : (Metric.ball t ε ∩ Ioo a b).Nonempty := by
    have ht_cl : t ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
    obtain ⟨s, hs_ioo, hs_dist⟩ := Metric.mem_closure_iff.mp ht_cl ε hε
    exact ⟨s, Metric.mem_ball'.mpr hs_dist, hs_ioo⟩
  have hpos_meas : 0 < (volume.restrict (Icc a b)) (Metric.ball t ε ∩ Ioo a b) := by
    rw [Measure.restrict_apply (Metric.isOpen_ball.inter isOpen_Ioo).measurableSet,
      inter_eq_left.mpr (inter_subset_right.trans Ioo_subset_Icc_self)]
    exact (Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume hne_ne
  have hfalse : ∀ᵐ s ∂(volume.restrict (Icc a b)).restrict (Metric.ball t ε ∩ Ioo a b), False := by
    filter_upwards [ae_restrict_of_ae hae,
      ae_restrict_mem (Metric.isOpen_ball.inter isOpen_Ioo).measurableSet] with s hs1 hs2
    have hdist := hball hs2.1
    rw [Real.dist_eq, hs1, sub_self, zero_sub, abs_neg] at hdist
    exact lt_irrefl _ hdist
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at hfalse
  exact hpos_meas.ne' hfalse

/-- Canonical restriction of a real polynomial $P \in \mathbb{R}[X]$ to $C([a, b])$. -/
noncomputable def polyToCont (a b : ℝ) (P : ℝ[X]) : C(Icc a b, ℝ) :=
  ⟨fun t ↦ P.eval t.1, P.continuous.comp continuous_subtype_val⟩

/-- Evaluation of `polyToCont` on $[a, b]$. -/
@[simp] theorem polyToCont_apply (a b : ℝ) (P : ℝ[X]) (t : Icc a b) :
    polyToCont a b P t = P.eval t.1 := by rw [polyToCont]; rfl

/-- Compatibility between `polyToCont` and `polyToLp`. -/
theorem contToL1_polyToCont {a b : ℝ} (hab : a ≤ b) (P : ℝ[X]) :
    contToL1 hab (polyToCont a b P) = polyToLp 1 a b P := by
  refine Lp.ext ?_
  filter_upwards [coeFn_contToL1 hab (polyToCont a b P), coeFn_polyToLp 1 a b P,
    ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht
  rw [ht1, contClamp_apply hab _ ht, ht2]; rfl

/-- Uniform density of polynomials in $C([a, b])$ via Weierstrass' approximation theorem. -/
theorem exists_polyToCont_norm_sub_lt {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, ℝ))
    {ε : ℝ} (hε : 0 < ε) : ∃ P : ℝ[X], ‖g - polyToCont a b P‖ < ε := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b (contClamp hab g)
    (continuous_contClamp hab g).continuousOn ε hε
  refine ⟨P, (ContinuousMap.norm_lt_iff _ hε).mpr fun ⟨t, ht⟩ ↦ ?_⟩
  simpa [polyToCont, Real.norm_eq_abs, contClamp_apply hab g ht, abs_sub_comm] using hP t ht

end ClampingAndL1

/-! ### Continuous Riemann–Liouville Operator on $C([a, b])$ -/

section ContinuousRiemannLiouville

private noncomputable def riemannLiouvilleContCLMPos {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) :
    C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun f :=
        ⟨fun t ↦ riemannLiouvilleIntegral α a (contClamp hab f) t.1,
          (continuousOn_riemannLiouvilleIntegral hα hab
            (continuous_contClamp hab f).continuousOn).domRestrict⟩
      map_add' f₁ f₂ := by
        ext ⟨t, ht⟩
        change riemannLiouvilleIntegral α a (contClamp hab (f₁ + f₂)) t =
          riemannLiouvilleIntegral α a (contClamp hab f₁) t +
          riemannLiouvilleIntegral α a (contClamp hab f₂) t
        have heq : contClamp hab (f₁ + f₂) = contClamp hab f₁ + contClamp hab f₂ := rfl
        rw [heq]
        exact riemannLiouvilleIntegral_add
          ((continuous_contClamp hab f₁).continuousOn.riemannLiouvilleIntegrable hα)
          ((continuous_contClamp hab f₂).continuousOn.riemannLiouvilleIntegrable hα)
      map_smul' c f := by
        ext ⟨t, ht⟩
        change riemannLiouvilleIntegral α a (contClamp hab (c • f)) t =
          c * riemannLiouvilleIntegral α a (contClamp hab f) t
        have heq : contClamp hab (c • f) = c • contClamp hab f := rfl
        rw [heq, riemannLiouvilleIntegral_const_smul, smul_eq_mul] }
    ((b - a) ^ α / Real.Gamma (α + 1)) fun f ↦ by
      have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hC_nn : 0 ≤ (b - a) ^ α / Real.Gamma (α + 1) :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hG.le
      refine (ContinuousMap.norm_le _ (mul_nonneg hC_nn (norm_nonneg f))).mpr fun ⟨t, ht⟩ ↦ ?_
      have hbound := norm_riemannLiouvilleIntegral_le (f := contClamp hab f) hα ht.1
        fun s _ ↦ norm_contClamp_le hab f s
      have hrpow := Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a) hα.le
      calc ‖riemannLiouvilleIntegral α a (contClamp hab f) t‖
          ≤ ‖f‖ * (t - a) ^ α / Real.Gamma (α + 1) := hbound
        _ ≤ ‖f‖ * (b - a) ^ α / Real.Gamma (α + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (norm_nonneg f)) hG.le
        _ = (b - a) ^ α / Real.Gamma (α + 1) * ‖f‖ := by ring

/-- Bundled Riemann–Liouville fractional integral operator $I_{a^+}^\alpha \in
\mathcal{B}(C([a, b]))$ for all $a, b \in \mathbb{R}$ and $\alpha > 0$
(and `0` for $\alpha \le 0$). -/
noncomputable def riemannLiouvilleContCLM (a b α : ℝ) : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) := by
  classical exact if hα : 0 < α then (if hab : a ≤ b then riemannLiouvilleContCLMPos hab hα else 0)
    else 0

/-- Evaluation of `riemannLiouvilleContCLM` when $a \le b$ and $\alpha > 0$. -/
theorem riemannLiouvilleContCLM_apply {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) (f : C(Icc a b, ℝ))
    (t : Icc a b) :
    riemannLiouvilleContCLM a b α f t = riemannLiouvilleIntegral α a (contClamp hab f) t.1 := by
  classical simp only [riemannLiouvilleContCLM, hα, hab, ↓reduceDIte]; rfl

/-- At order $\alpha = 1$, `riemannLiouvilleContCLM a b 1` evaluates to the classical integral
operator $t \mapsto \int_a^t f(s)\,\mathrm{d}s$ on $[a, b]$. -/
theorem riemannLiouvilleContCLM_one_apply {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ))
    (t : Icc a b) :
    riemannLiouvilleContCLM a b 1 f t = ∫ s in a..t.1, contClamp hab f s := by
  rw [riemannLiouvilleContCLM_apply hab zero_lt_one, riemannLiouvilleIntegral_one,
    intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]

/-- For $\alpha \le 0$, `riemannLiouvilleContCLM a b α = 0`. -/
theorem riemannLiouvilleContCLM_of_nonpos (a b : ℝ) {α : ℝ} (hα : α ≤ 0) :
    riemannLiouvilleContCLM a b α = 0 := by
  classical simp only [riemannLiouvilleContCLM, hα.not_gt, ↓reduceDIte]

/-- Compatibility between `riemannLiouvilleContCLM` and `riemannLiouvilleLpCLM 1` under
`contToL1`. -/
theorem contToL1_riemannLiouvilleContCLM {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α)
    (f : C(Icc a b, ℝ)) :
    contToL1 hab (riemannLiouvilleContCLM a b α f) =
      riemannLiouvilleLpCLM 1 a b α (contToL1 hab f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_contToL1 hab (riemannLiouvilleContCLM a b α f),
    coeFn_riemannLiouvilleLpCLM hα (contToL1 hab f),
    ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht
  rw [ht1, contClamp_apply hab _ ht, riemannLiouvilleContCLM_apply hab hα, ht2]
  have hsub : Ioo a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (coeFn_contToL1 hab f)]
    with s hs hmem
  rw [hs (hsub hmem)]

/-- Operator-norm bound $\|I_{a^+}^\alpha\|_{\mathcal{B}(C[a, b])} \le
\frac{(b - a)^\alpha}{\Gamma(\alpha + 1)}$ for $a \le b$ and $\alpha > 0$. -/
theorem norm_riemannLiouvilleContCLM_le {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) :
    ‖riemannLiouvilleContCLM a b α‖ ≤ (b - a) ^ α / Real.Gamma (α + 1) := by
  classical
  simp only [riemannLiouvilleContCLM, hα, hab, ↓reduceDIte]
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hnn : 0 ≤ (b - a) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hG.le
  exact LinearMap.mkContinuous_norm_le _ hnn _

/-- Semigroup Index Law $I_{a^+}^{\alpha + \beta} = I_{a^+}^\alpha \circ I_{a^+}^\beta$ on
$C([a, b])$ for $\alpha, \beta > 0$ and all $a, b \in \mathbb{R}$. -/
theorem riemannLiouvilleContCLM_add (a b : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    riemannLiouvilleContCLM a b (α + β) =
      (riemannLiouvilleContCLM a b α).comp (riemannLiouvilleContCLM a b β) := by
  rcases lt_or_ge b a with hba | hab
  · classical simp only [riemannLiouvilleContCLM, add_pos hα hβ, hα, hβ, hba.not_ge, ↓reduceDIte]
    ext1 f; simp
  · ext1 f; ext ⟨t, ht⟩
    rw [ContinuousLinearMap.comp_apply, riemannLiouvilleContCLM_apply hab (add_pos hα hβ),
      riemannLiouvilleContCLM_apply hab hα]
    have hcongr : riemannLiouvilleIntegral α a
          (contClamp hab (riemannLiouvilleContCLM a b β f)) t =
        riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a (contClamp hab f)) t := by
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [contClamp_apply hab _ hs_Icc, riemannLiouvilleContCLM_apply hab hβ]
    rw [hcongr]
    exact (riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ
      (continuous_contClamp hab f).continuousOn ht).symm

/-- Operator-norm continuity of $\alpha \mapsto I_{a^+}^\alpha$ on $(0, \infty)$ into
$\mathcal{B}(C([a, b]))$. -/
theorem continuous_riemannLiouvilleContCLM (a b : ℝ) :
    Continuous (fun α : Ioi (0 : ℝ) ↦ riemannLiouvilleContCLM a b α.1) := by
  rcases lt_or_ge b a with hba | hab
  · have hzero : (fun α : Ioi (0 : ℝ) ↦ riemannLiouvilleContCLM a b α.1) = fun _ ↦ 0 :=
      funext fun α ↦ by
        classical simp [riemannLiouvilleContCLM, hba.not_ge]
    rw [hzero]; exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro α₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbound (α : Ioi (0 : ℝ)) :
        ‖riemannLiouvilleContCLM a b α.1 - riemannLiouvilleContCLM a b α₀.1‖ ≤
          ‖riemannLiouvilleKernelL1 a b α.2 - riemannLiouvilleKernelL1 a b α₀.2‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      refine (ContinuousMap.norm_le _
        (mul_nonneg (norm_nonneg _) (norm_nonneg f))).mpr fun ⟨t, ht⟩ ↦ ?_
      let F : ℝ → ℝ := fun s ↦ contClamp hab f (t - s + a)
      have hF_cont : Continuous F :=
        (continuous_contClamp hab f).comp
          ((continuous_const.sub continuous_id).add continuous_const)
      have hF_le : ∀ s, ‖F s‖ ≤ ‖f‖ := fun s ↦ norm_contClamp_le hab f (t - s + a)
      have hsub : Ioo a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hk_int (γ : ℝ) (hγ : 0 < γ) :
          IntegrableOn (riemannLiouvilleKernel a γ) (Ioo a t) volume :=
        (show IntegrableOn (riemannLiouvilleKernel a γ) (Icc a b) volume from
          memLp_one_iff_integrable.mp (memLp_one_riemannLiouvilleKernel a b hγ)).mono_set hsub
      have h_int (γ : ℝ) (hγ : 0 < γ) :
          IntegrableOn (fun s ↦ riemannLiouvilleKernel a γ s * F s) (Ioo a t) volume := by
        have hm : Integrable (fun s ↦ F s * riemannLiouvilleKernel a γ s)
            (volume.restrict (Ioo a t)) :=
          (hk_int γ hγ).bdd_mul hF_cont.aestronglyMeasurable (Eventually.of_forall hF_le)
        exact IntegrableOn.congr_fun hm (fun s _ ↦ mul_comm _ _) measurableSet_Ioo
      have hshift (γ : ℝ) : riemannLiouvilleIntegral γ a (contClamp hab f) t =
          ∫ s in Ioo a t, riemannLiouvilleKernel a γ s * F s := by
        rw [riemannLiouvilleIntegral_eq_intervalIntegral_shift ht.1,
          intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          rw [riemannLiouvilleKernel_apply]
      have hdom_sub : IntegrableOn
          (fun s ↦ |riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s| * ‖f‖)
          (Ioo a t) volume :=
        ((hk_int α.1 α.2).sub (hk_int α₀.1 α₀.2)).norm.mul_const ‖f‖
      have h1 : ‖∫ s in Ioo a t,
            (riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s) * F s‖ ≤
          ∫ s in Ioo a t,
            |riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s| * ‖f‖ := by
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ hdom_sub
          measurableSet_Ioo fun s _ ↦ ?_)
        · exact ((h_int α.1 α.2).sub (h_int α₀.1 α₀.2)).congr_fun
            (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo |>.norm
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hF_le s) (abs_nonneg _)
      have h2 : ∫ s in Ioo a t,
            |riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s| * ‖f‖ =
          (∫ s in Ioo a t,
            |riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s|) * ‖f‖ :=
        integral_mul_const _ _
      have hk_diff_int : IntegrableOn
          (fun s ↦ |(riemannLiouvilleKernelL1 a b α.2 : ℝ → ℝ) s -
            (riemannLiouvilleKernelL1 a b α₀.2 : ℝ → ℝ) s|) (Icc a b) volume :=
        IntegrableOn.congr_fun
          (((memLp_one_iff_integrable.mp (Lp.memLp (riemannLiouvilleKernelL1 a b α.2))).sub
            (memLp_one_iff_integrable.mp (Lp.memLp (riemannLiouvilleKernelL1 a b α₀.2)))).norm)
          (fun s _ ↦ Real.norm_eq_abs _) measurableSet_Icc
      have h3 : ∫ s in Ioo a t, |riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s| ≤
          ∫ s in Icc a b, |(riemannLiouvilleKernelL1 a b α.2 : ℝ → ℝ) s -
            (riemannLiouvilleKernelL1 a b α₀.2 : ℝ → ℝ) s| := by
        have hcongr : ∫ s in Ioo a t,
              |riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s| =
            ∫ s in Ioo a t, |(riemannLiouvilleKernelL1 a b α.2 : ℝ → ℝ) s -
              (riemannLiouvilleKernelL1 a b α₀.2 : ℝ → ℝ) s| := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
              (coeFn_riemannLiouvilleKernelL1 a b α.2),
            (ae_restrict_iff' measurableSet_Icc).mp
              (coeFn_riemannLiouvilleKernelL1 a b α₀.2)] with s hs1 hs2 hs_mem
          rw [hs1 (hsub hs_mem), hs2 (hsub hs_mem)]
        rw [hcongr]
        exact setIntegral_mono_set hk_diff_int
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset
      have hnormL1 : ‖riemannLiouvilleKernelL1 a b α.2 - riemannLiouvilleKernelL1 a b α₀.2‖ =
          ∫ s in Icc a b, |(riemannLiouvilleKernelL1 a b α.2 : ℝ → ℝ) s -
            (riemannLiouvilleKernelL1 a b α₀.2 : ℝ → ℝ) s| := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (riemannLiouvilleKernelL1 a b α.2)
          (riemannLiouvilleKernelL1 a b α₀.2)] with s hs
        rw [hs, Pi.sub_apply, Real.norm_eq_abs]
      have hdiff_eq : (riemannLiouvilleContCLM a b α.1 f -
            riemannLiouvilleContCLM a b α₀.1 f) ⟨t, ht⟩ =
          ∫ s in Ioo a t,
            (riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s) * F s := by
        rw [ContinuousMap.sub_apply, riemannLiouvilleContCLM_apply hab α.2,
          riemannLiouvilleContCLM_apply hab α₀.2, hshift α.1, hshift α₀.1,
          ← integral_sub (h_int α.1 α.2) (h_int α₀.1 α₀.2)]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      calc ‖(riemannLiouvilleContCLM a b α.1 f - riemannLiouvilleContCLM a b α₀.1 f) ⟨t, ht⟩‖
          = ‖∫ s in Ioo a t,
              (riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s) * F s‖ := by
            rw [hdiff_eq]
        _ ≤ (∫ s in Ioo a t,
              |riemannLiouvilleKernel a α.1 s - riemannLiouvilleKernel a α₀.1 s|) * ‖f‖ :=
            h1.trans_eq h2
        _ ≤ ‖riemannLiouvilleKernelL1 a b α.2 - riemannLiouvilleKernelL1 a b α₀.2‖ * ‖f‖ := by
            rw [hnormL1]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg f)
    have htend : Tendsto (fun α : Ioi (0 : ℝ) ↦
        ‖riemannLiouvilleKernelL1 a b α.2 - riemannLiouvilleKernelL1 a b α₀.2‖) (𝓝 α₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        ((continuous_riemannLiouvilleKernelL1 a b).continuousAt.tendsto)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

/-- Continuity of `riemannLiouvilleContCLM a b` on $(0, \infty)$ in operator norm. -/
theorem continuousOn_riemannLiouvilleContCLM (a b : ℝ) :
    ContinuousOn (riemannLiouvilleContCLM a b) (Ioi 0) :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_riemannLiouvilleContCLM a b)

/-- Injectivity of $I_{a^+}^\alpha$ on $C([a, b])$ for $a < b$ and $\alpha > 0$. -/
theorem injective_riemannLiouvilleContCLM {a b : ℝ} (hab : a < b) {α : ℝ} (hα : 0 < α) :
    Function.Injective (riemannLiouvilleContCLM a b α) := by
  intro f₁ f₂ heq
  apply contToL1_injective hab
  apply injective_riemannLiouvilleLpCLM 1 a b hα
  rw [← contToL1_riemannLiouvilleContCLM hab.le hα f₁,
    ← contToL1_riemannLiouvilleContCLM hab.le hα f₂, heq]

end ContinuousRiemannLiouville

/-! ### Continuous Causal Convolution $C_a$ on $C([a, b])$ -/

section ContinuousConv

private lemma continuous_intervalConv_contClamp {a b : ℝ} (hab : a ≤ b)
    (g f : C(Icc a b, ℝ)) :
    Continuous (fun t ↦ ∫ s in Ioo a b, (Ioo a t).indicator
      (fun s ↦ contClamp hab g (t - s + a) * contClamp hab f s) s) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hdom : Integrable (fun _ : ℝ ↦ ‖g‖ * ‖f‖) μ :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  rw [continuous_iff_continuousAt]
  intro t₀
  refine continuousAt_of_dominated ?_ ?_ hdom ?_
  · refine Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
    have hc : Continuous fun s ↦ contClamp hab g (t - s + a) * contClamp hab f s :=
      ((continuous_contClamp hab g).comp ((continuous_const.sub continuous_id).add
        continuous_const)).mul (continuous_contClamp hab f)
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ ?_
    by_cases hs : s ∈ Ioo a t
    · simp only [indicator_of_mem hs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (norm_contClamp_le hab g _) (norm_contClamp_le hab f _)
        (abs_nonneg _) (norm_nonneg g)
    · simp only [indicator_of_notMem hs, norm_zero]
      exact mul_nonneg (norm_nonneg g) (norm_nonneg f)
  · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₀ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with s hs hsne
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · have hct : ContinuousAt (fun t ↦ contClamp hab g (t - s + a) * contClamp hab f s) t₀ :=
        (((continuous_contClamp hab g).comp ((continuous_id.sub continuous_const).add
          continuous_const)).mul continuous_const).continuousAt
      refine hct.congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with t ht
      rw [indicator_of_mem (s := Ioo a t) ⟨hs.1, mem_Ioi.mp ht⟩]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hgt] with t ht
      rw [indicator_of_notMem (s := Ioo a t) fun h ↦ (mem_Iio.mp ht).not_gt h.2]

private noncomputable def convContToMap {a b : ℝ} (hab : a ≤ b) (g f : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) :=
  ⟨fun t ↦ intervalConv a (contClamp hab g) (contClamp hab f) t.1, by
    have heq : EqOn (intervalConv a (contClamp hab g) (contClamp hab f))
        (fun t ↦ ∫ s in Ioo a b, (Ioo a t).indicator
          (fun s ↦ contClamp hab g (t - s + a) * contClamp hab f s) s) (Icc a b) := by
      intro t ht
      have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
      dsimp only
      rw [intervalConv_def, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub]
    exact ((continuous_intervalConv_contClamp hab g f).continuousOn.congr heq).domRestrict⟩

private noncomputable def convContApplyCLMPos {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := convContToMap hab g
      map_add' f₁ f₂ := by
        ext ⟨t, ht⟩
        simp only [convContToMap, ContinuousMap.coe_mk, ContinuousMap.add_apply, intervalConv_def]
        have hi (f : C(Icc a b, ℝ)) :
            IntegrableOn (fun s ↦ contClamp hab g (t - s + a) * contClamp hab f s) (Ioo a t) :=
          (((continuous_contClamp hab g).comp ((continuous_const.sub continuous_id).add
            continuous_const)).mul (continuous_contClamp hab f)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have hcongr : (fun s ↦ contClamp hab g (t - s + a) * contClamp hab (f₁ + f₂) s) =
            fun s ↦ contClamp hab g (t - s + a) * contClamp hab f₁ s +
              contClamp hab g (t - s + a) * contClamp hab f₂ s := by
          ext s; rw [contClamp_add, mul_add]
        rw [hcongr]
        exact integral_add (hi f₁) (hi f₂)
      map_smul' c f := by
        ext ⟨t, ht⟩
        simp only [convContToMap, RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, intervalConv_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [contClamp_smul]; ring }
    ((b - a) * ‖g‖) fun f ↦ by
      have hC_nn : 0 ≤ (b - a) * ‖g‖ := mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg g)
      refine (ContinuousMap.norm_le _ (mul_nonneg hC_nn (norm_nonneg f))).mpr fun ⟨t, ht⟩ ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, convContToMap, ContinuousMap.coe_mk,
        intervalConv_def]
      have hdom : IntegrableOn (fun _ : ℝ ↦ ‖g‖ * ‖f‖) (Ioo a t) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hhi : IntegrableOn (fun s ↦ contClamp hab g (t - s + a) * contClamp hab f s)
          (Ioo a t) volume :=
        (((continuous_contClamp hab g).comp ((continuous_const.sub continuous_id).add
          continuous_const)).mul (continuous_contClamp hab f)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hle : ‖∫ s in Ioo a t, contClamp hab g (t - s + a) * contClamp hab f s‖ ≤
          ∫ s in Ioo a t, ‖g‖ * ‖f‖ :=
        (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hhi.norm hdom
          measurableSet_Ioo fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (norm_contClamp_le hab g _) (norm_contClamp_le hab f _)
              (abs_nonneg _) (norm_nonneg g))
      have heq_int : ∫ _ in Ioo a t, ‖g‖ * ‖f‖ = (t - a) * (‖g‖ * ‖f‖) := by
        simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
      calc ‖∫ s in Ioo a t, contClamp hab g (t - s + a) * contClamp hab f s‖
          ≤ (t - a) * (‖g‖ * ‖f‖) := hle.trans_eq heq_int
        _ ≤ (b - a) * (‖g‖ * ‖f‖) := by gcongr; exact ht.2
        _ = (b - a) * ‖g‖ * ‖f‖ := by ring

private lemma norm_convContApplyCLMPos_le {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, ℝ)) :
    ‖convContApplyCLMPos hab g‖ ≤ (b - a) * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg g)) _

/-- Shifted causal convolution operator $C_a : C([a, b]) \to \mathcal{B}(C([a, b]))$ for all
$a, b \in \mathbb{R}$. -/
noncomputable def convContCLM (a b : ℝ) :
    C(Icc a b, ℝ) →L[ℝ] (C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ)) := by
  classical
  exact if hab : a ≤ b then
    LinearMap.mkContinuous
      { toFun := convContApplyCLMPos hab
        map_add' g₁ g₂ := by
          ext1 f; ext ⟨t, ht⟩
          simp only [convContApplyCLMPos, convContToMap, FunLike.coe_add, Pi.add_apply,
            ContinuousMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply,
            ContinuousMap.coe_mk, intervalConv_def]
          have hi (g : C(Icc a b, ℝ)) :
              IntegrableOn (fun s ↦ contClamp hab g (t - s + a) * contClamp hab f s) (Ioo a t) :=
            (((continuous_contClamp hab g).comp ((continuous_const.sub continuous_id).add
              continuous_const)).mul (continuous_contClamp hab f)).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self
          have hcongr : (fun s ↦ contClamp hab (g₁ + g₂) (t - s + a) * contClamp hab f s) =
              fun s ↦ contClamp hab g₁ (t - s + a) * contClamp hab f s +
                contClamp hab g₂ (t - s + a) * contClamp hab f s := by
            ext s; rw [contClamp_add, add_mul]
          rw [hcongr]
          exact integral_add (hi g₁) (hi g₂)
        map_smul' c g := by
          ext1 f; ext ⟨t, ht⟩
          simp only [convContApplyCLMPos, convContToMap, RingHom.id_apply, FunLike.coe_smul,
            Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.mkContinuous_apply, ContinuousMap.coe_mk, intervalConv_def,
            ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [contClamp_smul]; ring }
      (b - a) fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact norm_convContApplyCLMPos_le hab g
  else 0

/-- Evaluation of `convContCLM` when $a \le b$. -/
theorem convContCLM_apply {a b : ℝ} (hab : a ≤ b) (g f : C(Icc a b, ℝ)) (t : Icc a b) :
    convContCLM a b g f t = intervalConv a (contClamp hab g) (contClamp hab f) t.1 := by
  classical simp only [convContCLM, hab, ↓reduceDIte]; rfl

/-- Operator-norm bound $\|C_a(g)\|_{\mathcal{B}(C[a, b])} \le (b - a) \|g\|_\infty$. -/
theorem norm_convContCLM_apply_le {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, ℝ)) :
    ‖convContCLM a b g‖ ≤ (b - a) * ‖g‖ := by
  classical
  simp only [convContCLM, hab, ↓reduceDIte, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact norm_convContApplyCLMPos_le hab g

/-- Compatibility between `convContCLM` and `intervalConvCLM 1` under `contToL1`. -/
theorem contToL1_convContCLM {a b : ℝ} (hab : a ≤ b) (g f : C(Icc a b, ℝ)) :
    contToL1 hab (convContCLM a b g f) =
      intervalConvCLM 1 a b (contToL1 hab g) (contToL1 hab f) := by
  refine Lp.ext ?_
  have hc1 := intervalConv_congr_left_Icc (contClamp hab f) (coeFn_contToL1 hab g)
  have hc2 := intervalConv_congr_right_Icc (contToL1 hab g : ℝ → ℝ) (coeFn_contToL1 hab f)
  filter_upwards [coeFn_contToL1 hab (convContCLM a b g f),
    coeFn_intervalConvCLM (p := 1) (contToL1 hab g) (contToL1 hab f),
    ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht
  rw [ht1, contClamp_apply hab _ ht, convContCLM_apply hab, ht2]
  exact (hc1 ht).symm.trans (hc2 ht).symm

/-- Commutativity of `convContCLM` on $C([a, b])$ for $a < b$. -/
theorem convContCLM_comm {a b : ℝ} (hab : a < b) (g f : C(Icc a b, ℝ)) :
    convContCLM a b g f = convContCLM a b f g := by
  apply contToL1_injective hab
  rw [contToL1_convContCLM hab.le, contToL1_convContCLM hab.le, intervalConvCLM_one_comm]

/-- Action of $C_a(f)$ on $1 \in C([a, b])$ equals $I_{a^+}^1 f$ for $a < b$. -/
theorem convContCLM_const_one {a b : ℝ} (hab : a < b) (f : C(Icc a b, ℝ)) :
    convContCLM a b f 1 = riemannLiouvilleContCLM a b 1 f := by
  apply contToL1_injective hab
  rw [contToL1_convContCLM hab.le, contToL1_riemannLiouvilleContCLM hab.le zero_lt_one]
  have hk1 : contToL1 hab.le 1 = riemannLiouvilleKernelL1 a b zero_lt_one := by
    refine Lp.ext ?_
    filter_upwards [coeFn_contToL1 hab.le 1, coeFn_riemannLiouvilleKernelL1 a b zero_lt_one,
      ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht
    rw [ht1, contClamp_apply hab.le _ ht, ht2, riemannLiouvilleKernel_apply]; simp
  rw [intervalConvCLM_one_comm, hk1, intervalConvCLM_riemannLiouvilleKernelL1 1 a b zero_lt_one]

/-- Polynomial kernel identity $C_a((t - a)^k) = k! \, (I_{a^+}^1)^{k+1}$ in
$\mathcal{B}(C([a, b]))$ for $a < b$. -/
theorem convContCLM_polyToCont_X_sub_pow {a b : ℝ} (hab : a < b) (k : ℕ) :
    convContCLM a b (polyToCont a b ((X - C a) ^ k)) =
      (k.factorial : ℝ) • (riemannLiouvilleContCLM a b 1) ^ (k + 1) := by
  ext1 f; apply contToL1_injective hab
  have h_pow (n : ℕ) : contToL1 hab.le (((riemannLiouvilleContCLM a b 1) ^ n) f) =
      ((riemannLiouvilleLpCLM 1 a b 1) ^ n) (contToL1 hab.le f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        contToL1_riemannLiouvilleContCLM hab.le zero_lt_one, ih]
  have hrl_pow : ∀ n : ℕ, riemannLiouvilleLpCLM 1 a b (n + 1 : ℝ) =
      (riemannLiouvilleLpCLM 1 a b 1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [pow_one]
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = 1 + (n + 1 : ℝ) by push_cast; ring,
        riemannLiouvilleLpCLM_add 1 a b zero_lt_one (by positivity), pow_succ',
        ContinuousLinearMap.mul_def, ← ih]
  have hkernel : contToL1 hab.le (polyToCont a b ((X - C a) ^ k)) =
      (k.factorial : ℝ) • riemannLiouvilleKernelL1 a b (by positivity : 0 < (k + 1 : ℝ)) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_contToL1 hab.le (polyToCont a b ((X - C a) ^ k)),
      Lp.coeFn_smul (k.factorial : ℝ)
        (riemannLiouvilleKernelL1 a b (by positivity : 0 < (k + 1 : ℝ))),
      coeFn_riemannLiouvilleKernelL1 a b (by positivity : 0 < (k + 1 : ℝ)),
      ae_restrict_mem measurableSet_Icc] with t ht1 hsmul hk ht
    rw [ht1, contClamp_apply hab.le _ ht, hsmul, Pi.smul_apply, smul_eq_mul, hk,
      riemannLiouvilleKernel_apply, show (k + 1 : ℝ) - 1 = (k : ℝ) by ring, Real.rpow_natCast,
      Real.Gamma_nat_eq_factorial k]
    simp only [polyToCont, ContinuousMap.coe_mk, eval_pow, eval_sub, eval_X, eval_C]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac]
  have hsmul : contToL1 hab.le (((k.factorial : ℝ) • (riemannLiouvilleContCLM a b 1) ^ (k + 1)) f) =
      (k.factorial : ℝ) • ((riemannLiouvilleLpCLM 1 a b 1) ^ (k + 1)) (contToL1 hab.le f) := by
    have hsm : contToL1 hab.le (((k.factorial : ℝ) • (riemannLiouvilleContCLM a b 1) ^ (k + 1)) f) =
        (k.factorial : ℝ) • contToL1 hab.le (((riemannLiouvilleContCLM a b 1) ^ (k + 1)) f) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_contToL1 hab.le
          (((k.factorial : ℝ) • (riemannLiouvilleContCLM a b 1) ^ (k + 1)) f),
        Lp.coeFn_smul (k.factorial : ℝ)
          (contToL1 hab.le (((riemannLiouvilleContCLM a b 1) ^ (k + 1)) f)),
        coeFn_contToL1 hab.le (((riemannLiouvilleContCLM a b 1) ^ (k + 1)) f),
        ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht3 ht
      rw [ht1, contClamp_apply hab.le _ ht, smul_apply, ContinuousMap.smul_apply,
        ht2, Pi.smul_apply, smul_eq_mul, ht3, contClamp_apply hab.le _ ht, smul_eq_mul]
    rw [hsm, h_pow]
  rw [contToL1_convContCLM hab.le, hkernel, map_smul,
    intervalConvCLM_riemannLiouvilleKernelL1 1 a b (by positivity : 0 < (k + 1 : ℝ)),
    hrl_pow k, hsmul]
  rfl

end ContinuousConv

end Papers.arxiv_2309_07148
