module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v2),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12903.Defs
public import Papers.arxiv_2312_12903.CandidateFlows
public import Papers.arxiv_2312_12903.OdeSplitting
public import Papers.arxiv_2312_12903.DiffeoFlowApprox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Lie Bracket-Generating Control Families and Commutator Flow Approximation

Formalization of Section 4.1 (`\label{sec:bracket-generating}`, Definition 4
`\label{def:Lie_family}` and commutator flow approximation for Corollary 1
`\label{th:UAP_Lie_F_to_HF}`) from Yifei Duan and Yongqiang Cai,
*A Minimal Control Family of Dynamical Systems for Universal Approximation*
(`arXiv:2312.12903v2`, `root.tex`, lines 859–894):

* `ControlFamily.IsSmooth`, `vecLieBracket`, `LieBracketClosure`, `lieGeneratedSubmodule`,
  and `ControlFamily.IsLieBracketGenerating` (Definition 4), using the
  paper's Lie bracket convention $[f, g](x) = Dg(x)(f(x)) - Df(x)(g(x))$.
* `cutoffVec`, `commStep`, and `commutator_flow_approx`: for smooth globally Lipschitz vector
  fields $f, g$, the 4-flow commutator
  $\phi_{-g}^{\sqrt{\Delta t}} \circ \phi_{-f}^{\sqrt{\Delta t}} \circ \phi_g^{\sqrt{\Delta t}}
  \circ \phi_f^{\sqrt{\Delta t}}$ approximates $\phi_{[f, g]}^{\Delta t}$ to order
  $O(\Delta t^{3/2})$ with spatial Lipschitz constant $1 + O(\Delta t)$, yielding uniform
  convergence on compact domains as $\Delta t = \tau / n \to 0$. (Inductive cutoff-flow
  approximation and Corollary 1 `hasCUAP_flowHypothesisSpace_of_dense_lie` are formalized in
  `LieBracketApprox.lean` and `LieBracketUAP.lean`.)

## Main declarations

* `ControlFamily.IsSmooth`, `vecLieBracket`, `LieBracketClosure`, `lieGeneratedSubmodule`,
  `ControlFamily.IsLieBracketGenerating`: Definition 4 (`root.tex:864-877`).
* `cutoffVec`, `commStep`: smooth compactly supported cutoff and 4-flow commutator step
  (`root.tex:878-884`).
* `commutator_flow_approx`: uniform approximation of the Lie-bracket flow $\phi_{[f, g]}^\tau$ by
  iterated 4-flow commutators (`root.tex:878-885`).

## Source correspondence

* `root.tex` (`arXiv:2312.12903v2`):
  - Definition 4 (`root.tex:864-877`): `ControlFamily.IsSmooth`,
    `vecLieBracket`, `LieBracketClosure`, `lieGeneratedSubmodule`,
    `ControlFamily.IsLieBracketGenerating`.
  - Commutator approximation (`root.tex:878-885`): `cutoffVec`, `commStep`,
    `commutator_flow_approx`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

/-! ### Definition 4: Smoothness, Lie Brackets, and Lie Bracket-Generating Families -/

/-- A control family $\mathcal{F}$ is smooth if every vector field $f \in \mathcal{F}$ is
$C^\infty$ (`root.tex`, Section 4.1). -/
def ControlFamily.IsSmooth {d : ℕ} (F : ControlFamily d) : Prop :=
  ∀ f ∈ F, ContDiff ℝ ∞ f

@[simp]
theorem ControlFamily.isSmooth_iff {d : ℕ} {F : ControlFamily d} :
    F.IsSmooth ↔ ∀ f ∈ F, ContDiff ℝ ∞ f := by rfl

/-- Lie bracket $[f, g](x) = Dg(x)(f(x)) - Df(x)(g(x))$ of two smooth vector fields on
$\mathbb{R}^d$ (`root.tex`, Section 4.1, line 877). -/
noncomputable def vecLieBracket {d : ℕ} (f g : Vec d → Vec d) (x : Vec d) : Vec d :=
  fderiv ℝ g x (f x) - fderiv ℝ f x (g x)

theorem vecLieBracket_def {d : ℕ} (f g : Vec d → Vec d) :
    vecLieBracket f g = fun x ↦ fderiv ℝ g x (f x) - fderiv ℝ f x (g x) := by rfl

@[simp]
theorem vecLieBracket_apply {d : ℕ} (f g : Vec d → Vec d) (x : Vec d) :
    vecLieBracket f g x = fderiv ℝ g x (f x) - fderiv ℝ f x (g x) := by rfl

theorem vecLieBracket_neg_left {d : ℕ} (f g : Vec d → Vec d) :
    vecLieBracket (-f) g = -vecLieBracket f g := by
  ext x
  simp only [vecLieBracket_apply, Pi.neg_apply, fderiv_neg, neg_apply, map_neg]
  abel_nf

theorem contDiff_vecLieBracket {d : ℕ} {f g : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (vecLieBracket f g) :=
  ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hf).sub
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hg)

/-- Closure of a control family $\mathcal{F}$ under iterated Lie brackets
(`root.tex`, Section 4.1). -/
inductive LieBracketClosure {d : ℕ} (F : ControlFamily d) : (Vec d → Vec d) → Prop
  | mem {f : Vec d → Vec d} (hf : f ∈ F) : LieBracketClosure F f
  | bracket {f g : Vec d → Vec d} (hf : LieBracketClosure F f) (hg : LieBracketClosure F g) :
      LieBracketClosure F (vecLieBracket f g)

theorem LieBracketClosure.contDiff {d : ℕ} {F : ControlFamily d} (hFSmooth : F.IsSmooth)
    {h : Vec d → Vec d} (hh : LieBracketClosure F h) :
    ContDiff ℝ ∞ h := by
  induction hh with
  | mem hf => exact hFSmooth _ hf
  | bracket _ _ ihf ihg => exact contDiff_vecLieBracket ihf ihg

theorem LieBracketClosure.neg {d : ℕ} {F : ControlFamily d} (hFSymm : F.IsSymmetric)
    {h : Vec d → Vec d} (hh : LieBracketClosure F h) :
    LieBracketClosure F (-h) := by
  have hSymm' := ControlFamily.isSymmetric_iff.mp hFSymm
  induction hh with
  | mem hf => exact LieBracketClosure.mem (hSymm' _ hf)
  | bracket _ hg ihf _ =>
    rw [← vecLieBracket_neg_left]
    exact LieBracketClosure.bracket ihf hg

/-- The Lie bracket-generated linear subspace $\mathrm{Lie}(\mathcal{F})$ spanned by
$\mathcal{F}$ and its iterated Lie brackets (`root.tex`, Section 4.1). -/
def lieGeneratedSubmodule {d : ℕ} (F : ControlFamily d) : Submodule ℝ (Vec d → Vec d) :=
  Submodule.span ℝ { h | LieBracketClosure F h }

theorem lieGeneratedSubmodule_def {d : ℕ} (F : ControlFamily d) :
    lieGeneratedSubmodule F = Submodule.span ℝ { h | LieBracketClosure F h } := by rfl

@[simp]
theorem mem_lieGeneratedSubmodule_iff {d : ℕ} {F : ControlFamily d} {h : Vec d → Vec d} :
    h ∈ lieGeneratedSubmodule F ↔ h ∈ Submodule.span ℝ { g | LieBracketClosure F g } := by rfl

/-- A smooth control family $\mathcal{F}$ is a Lie bracket-generating family on $\mathbb{R}^d$ if
$\mathrm{Lie}(\mathcal{F})|_x = \mathbb{R}^d$ for every $x \in \mathbb{R}^d$
(`root.tex`, Definition 4). -/
def ControlFamily.IsLieBracketGenerating {d : ℕ} (F : ControlFamily d) : Prop :=
  F.IsSmooth ∧ ∀ x : Vec d, ∀ v : Vec d, ∃ h ∈ lieGeneratedSubmodule F, h x = v

@[simp]
theorem ControlFamily.isLieBracketGenerating_iff {d : ℕ} {F : ControlFamily d} :
    F.IsLieBracketGenerating ↔
      F.IsSmooth ∧ ∀ x : Vec d, ∀ v : Vec d, ∃ h ∈ lieGeneratedSubmodule F, h x = v := by rfl

/-! ### Smooth Compact-Support Cutoffs and Trajectory Localization -/

private noncomputable def ballBump {d : ℕ} (R : ℝ) : ContDiffBump (0 : Vec d) where
  rIn := max R 1
  rOut := max R 1 + 1
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Smooth compactly supported cutoff of a vector field $h : \mathbb{R}^d \to \mathbb{R}^d$ agreeing
with $h$ on $\overline{B}(0, R)$ and vanishing outside $\overline{B}(0, \max(R, 1) + 1)$. -/
noncomputable def cutoffVec {d : ℕ} (R : ℝ) (h : Vec d → Vec d) (x : Vec d) : Vec d :=
  (ballBump R x) • h x

theorem cutoffVec_eq_on_closedBall {d : ℕ} (R : ℝ) (h : Vec d → Vec d)
    {x : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) R) :
    cutoffVec R h x = h x := by
  have hx' : x ∈ Metric.closedBall (0 : Vec d) (ballBump (d := d) R).rIn :=
    Metric.closedBall_subset_closedBall (le_max_left R 1) hx
  simp [cutoffVec, (ballBump (d := d) R).one_of_mem_closedBall hx']

theorem cutoffVec_eq_zero_of_not_mem_closedBall {d : ℕ} (R : ℝ) (h : Vec d → Vec d)
    {x : Vec d} (hx : x ∉ Metric.closedBall (0 : Vec d) (max R 1 + 1)) :
    cutoffVec R h x = 0 := by
  rw [Metric.mem_closedBall, not_le] at hx
  simp [cutoffVec, (ballBump (d := d) R).zero_of_le_dist hx.le]

theorem cutoffVec_neg {d : ℕ} (R : ℝ) (h : Vec d → Vec d) :
    cutoffVec R (-h) = -cutoffVec R h := by
  ext x; simp [cutoffVec]

theorem contDiff_cutoffVec {d : ℕ} (R : ℝ) {h : Vec d → Vec d} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (cutoffVec R h) :=
  (ballBump (d := d) R).contDiff.smul hh

theorem hasCompactSupport_cutoffVec {d : ℕ} (R : ℝ) (h : Vec d → Vec d) :
    HasCompactSupport (cutoffVec R h) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Vec d) (ballBump (d := d) R).rOut) fun x hx ↦ ?_
  rw [Function.mem_support, cutoffVec, smul_ne_zero_iff] at hx
  have hmem : x ∈ Function.support (ballBump (d := d) R) := Function.mem_support.mpr hx.1
  rw [(ballBump (d := d) R).support_eq] at hmem
  exact Metric.ball_subset_closedBall hmem

theorem isGloballyLipschitz_cutoffVec {d : ℕ} (R : ℝ) {h : Vec d → Vec d}
    (hh : ContDiff ℝ ∞ h) :
    IsGloballyLipschitz (cutoffVec R h) := by
  obtain ⟨K, hK⟩ := (contDiff_cutoffVec R hh).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_cutoffVec R h) (by simp)
  exact isGloballyLipschitz_iff.mpr ⟨K, hK⟩

theorem flowMap_neg_field {d : ℕ} (f : Vec d → Vec d) (hf : IsGloballyLipschitz f)
    (t : ℝ) (x : Vec d) :
    flowMap (-f) (isGloballyLipschitz_neg hf) t x = flowMap f hf (-t) x := by
  let γ : ℝ → Vec d := fun s ↦ flowMap f hf (-s) x
  have hγ : ∀ s : ℝ, HasDerivAt γ ((-f) (γ s)) s := fun s ↦ by
    have hd := HasDerivAt.scomp s (hasDerivAt_flowMap f hf x (-s)) (hasDerivAt_neg s)
    simpa [γ, Function.comp_def] using hd
  simpa [γ] using (eq_flowMap_of_hasDerivAt (isGloballyLipschitz_neg hf) hγ t).symm

theorem flowMap_eq_of_eqOn_closedBall {d : ℕ} {f₁ f₂ : Vec d → Vec d}
    (hf₁ : IsGloballyLipschitz f₁) (hf₂ : IsGloballyLipschitz f₂) {R t : ℝ} {x : Vec d}
    (heq : EqOn f₁ f₂ (Metric.closedBall (0 : Vec d) R))
    (hstay : ∀ s ∈ Set.uIcc 0 t, flowMap f₁ hf₁ s x ∈ Metric.closedBall (0 : Vec d) R) :
    flowMap f₂ hf₂ t x = flowMap f₁ hf₁ t x := by
  obtain ⟨K₁, hK₁⟩ := isGloballyLipschitz_iff.mp hf₁
  obtain ⟨K₂, hK₂⟩ := isGloballyLipschitz_iff.mp hf₂
  rw [flowMap_eq_flowOfLipschitz hf₂ hK₂, flowMap_eq_flowOfLipschitz hf₁ hK₁]
  refine TauCeti.flowOfLipschitz_apply_eq_of_eqOn hK₂ hK₁ fun s hs ↦ ?_
  have hs' := hstay s hs
  rw [flowMap_eq_flowOfLipschitz hf₁ hK₁] at hs'
  exact (heq hs').symm

private lemma norm_flowMap_le_of_norm_bound_on_ball {d : ℕ} {f : Vec d → Vec d}
    (hf : IsGloballyLipschitz f) {R₀ R M t : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ Metric.closedBall (0 : Vec d) R, ‖f y‖ ≤ M)
    {x : Vec d} (hx : ‖x‖ ≤ R₀) (hR : R₀ + M * |t| + 1 ≤ R) :
    ∀ s ∈ Set.uIcc 0 t, flowMap f hf s x ∈ Metric.closedBall (0 : Vec d) R := by
  have haux : ∀ (g : Vec d → Vec d) (hg : IsGloballyLipschitz g),
      (∀ y ∈ Metric.closedBall (0 : Vec d) R, ‖g y‖ ≤ M) →
      ∀ r : ℝ, 0 ≤ r → R₀ + M * r + 1 ≤ R →
      ∀ s ∈ Set.Icc (0 : ℝ) r, flowMap g hg s x ∈ Metric.closedBall (0 : Vec d) R := by
    intro g hg hg_bound r hr hrR s hs
    have hcont : Continuous (fun u : ℝ ↦ ‖flowMap g hg u x‖) :=
      (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_flowMap g hg x u).continuousAt).norm
    let T_b := R₀ + M * r + 1 / 2
    let E_set : Set ℝ := { u ∈ Set.Icc (0 : ℝ) r | T_b ≤ ‖flowMap g hg u x‖ }
    have hstay_tb : ∀ u ∈ Set.Icc (0 : ℝ) r, ‖flowMap g hg u x‖ ≤ T_b := by
      intro u hu; by_contra hgt; push Not at hgt
      have hE_closed : IsClosed E_set := isClosed_Icc.inter (isClosed_le continuous_const hcont)
      let u₀ := sInf E_set
      have hu₀_in : u₀ ∈ E_set := hE_closed.csInf_mem ⟨u, ⟨hu, hgt.le⟩⟩ ⟨0, fun _ hq ↦ hq.1.1⟩
      have hu₀_pos : 0 < u₀ := by
        refine lt_of_le_of_ne hu₀_in.1.1 fun h0 ↦ ?_
        have h0' := hu₀_in.2; rw [← h0, flowMap_zero] at h0'; dsimp [T_b] at h0'
        linarith [mul_nonneg hM hr]
      have hioo : Set.Ioo (0 : ℝ) u₀ ⊆ { w : ℝ | ‖flowMap g hg w x‖ ≤ T_b } := by
        intro w hw
        by_contra hw_gt
        have hw_gt' : T_b < ‖flowMap g hg w x‖ := lt_of_not_ge hw_gt
        exact not_lt.mpr (csInf_le (s := E_set) ⟨0, fun _ hq ↦ hq.1.1⟩
          ⟨⟨hw.1.le, hw.2.le.trans hu₀_in.1.2⟩, hw_gt'.le⟩) hw.2
      have hicc : Set.Icc (0 : ℝ) u₀ ⊆ { w : ℝ | ‖flowMap g hg w x‖ ≤ T_b } := by
        rw [← closure_Ioo hu₀_pos.ne]
        exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr hioo
      have hdisp : ‖flowMap g hg u₀ x - x‖ ≤ M * u₀ := by
        rw [flowMap_eq_add_integral g hg x u₀, add_sub_cancel_left]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun w hw ↦ ?_).trans_eq
          (by rw [sub_zero, abs_of_pos hu₀_pos])
        rw [Set.uIoc_of_le hu₀_pos.le] at hw
        have hw_le : ‖flowMap g hg w x‖ ≤ T_b := hicc ⟨hw.1.le, hw.2⟩
        exact hg_bound _
          (by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [T_b] at hw_le; linarith)
      have htri : ‖flowMap g hg u₀ x‖ ≤ ‖x‖ + ‖flowMap g hg u₀ x - x‖ := by
        simpa using norm_add_le x (flowMap g hg u₀ x - x)
      have hmu : M * u₀ ≤ M * r := mul_le_mul_of_nonneg_left hu₀_in.1.2 hM
      have h0' := hu₀_in.2; dsimp [T_b] at h0'; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [T_b] at hstay_tb; linarith [hstay_tb s hs]
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht]; rw [abs_of_nonneg ht] at hR; exact haux f hf hbound t ht hR
  · rw [Set.uIcc_of_ge ht]; rw [abs_of_nonpos ht] at hR; intro s hs
    rw [show s = -(-s) by ring, ← flowMap_neg_field]
    exact haux (-f) (isGloballyLipschitz_neg hf) (fun y hy ↦ by simpa using hbound y hy)
      (-t) (neg_nonneg.mpr ht) hR (-s) ⟨neg_nonneg.mpr hs.2, neg_le_neg hs.1⟩

private lemma norm_flowMap_sub_self_le {d : ℕ} {f : Vec d → Vec d} {K : ℝ≥0}
    (hfLip : IsGloballyLipschitz f) (hK : LipschitzWith K f)
    (x : Vec d) {t : ℝ} (ht : 0 ≤ t) :
    ‖flowMap f hfLip t x - x‖ ≤ ‖f x‖ * t * Real.exp ((K : ℝ) * t) := by
  have hcont : ContinuousOn (fun s ↦ flowMap f hfLip s x - x) (Set.Icc 0 t) :=
    ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_flowMap f hfLip x s).continuousAt).sub continuous_const).continuousOn
  have hderiv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun r ↦ flowMap f hfLip r x - x) (f (flowMap f hfLip s x))
        (Set.Ici s) s :=
    fun s _ ↦ ((hasDerivAt_flowMap f hfLip x s).sub_const x).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ico 0 t,
      ‖f (flowMap f hfLip s x)‖ ≤ (K : ℝ) * ‖flowMap f hfLip s x - x‖ + ‖f x‖ := by
    intro s _
    have h1 := hK.dist_le_mul (flowMap f hfLip s x) x
    rw [dist_eq_norm, dist_eq_norm] at h1
    rw [← sub_add_cancel (f (flowMap f hfLip s x)) (f x)]
    exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  have h0 : ‖flowMap f hfLip 0 x - x‖ ≤ 0 := by simp
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv h0 hbound t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgr
  refine hgr.trans ?_
  by_cases hK0 : (K : ℝ) = 0
  · simp [hK0, gronwallBound_K0]
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg K) (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]; simp only [zero_mul, zero_add]
    have hexp2 : (-((K : ℝ) * t) + 1) * Real.exp ((K : ℝ) * t) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((K : ℝ) * t)))
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    have hdiv : (Real.exp ((K : ℝ) * t) - 1) / (K : ℝ) ≤ t * Real.exp ((K : ℝ) * t) := by
      rw [div_le_iff₀ hKpos]; linarith
    rw [show ‖f x‖ / (K : ℝ) * (Real.exp ((K : ℝ) * t) - 1) =
        ‖f x‖ * ((Real.exp ((K : ℝ) * t) - 1) / (K : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)).trans_eq (by ring)

/-! ### Second-Order Flow Expansion and Commutator Flow Approximation -/

theorem exists_c2_bounds_on_ball {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec d → E} (hf : ContDiff ℝ 2 f) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ M₀ M₁ L₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ L₁ ∧
      (∀ y ∈ Metric.closedBall (0 : Vec d) R, ‖f y‖ ≤ M₀) ∧
      (∀ y ∈ Metric.closedBall (0 : Vec d) R, ‖fderiv ℝ f y‖ ≤ M₁) ∧
      (∀ y ∈ Metric.closedBall (0 : Vec d) R, ∀ z ∈ Metric.closedBall (0 : Vec d) R,
        ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L₁ * ‖y - z‖) := by
  let B := Metric.closedBall (0 : Vec d) R
  have hB_comp : IsCompact B := isCompact_closedBall (0 : Vec d) R
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  obtain ⟨c₀, hc₀⟩ := hB_comp.exists_bound_of_continuousOn hf.continuous.norm.continuousOn
  obtain ⟨c₁, hc₁⟩ := hB_comp.exists_bound_of_continuousOn hf1.continuous.norm.continuousOn
  obtain ⟨c₂, hc₂⟩ := hB_comp.exists_bound_of_continuousOn (hf2.norm).continuousOn
  refine ⟨max c₀ 0, max c₁ 0, max c₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · have h := hc₀ y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  · have h := hc₁ y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  · refine (convex_closedBall (0 : Vec d) R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hf1.differentiable one_ne_zero).differentiableAt) (fun w hw ↦ ?_) hz hy
    have h := hc₂ w hw
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)

private lemma norm_sub_fderiv_le_of_ball {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Vec d → E} (hf : ContDiff ℝ 2 f) {R L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hfd_lip : ∀ y ∈ Metric.closedBall (0 : Vec d) R, ∀ z ∈ Metric.closedBall (0 : Vec d) R,
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L₁ * ‖y - z‖)
    {x y : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) R)
    (hy : y ∈ Metric.closedBall (0 : Vec d) R) :
    ‖f y - (f x + fderiv ℝ f x (y - x))‖ ≤ L₁ * ‖y - x‖ ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f (x + t • (y - x)) (y - x)) t :=
    fun t _ ↦ ((hf.differentiable two_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (x + t • (y - x)) (y - x)) volume 0 1 :=
    (((hf.continuous_fderiv two_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).intervalIntegrable 0 1
  have hftc : f y - f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • (y - x)) (y - x) := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1).symm
  have hconst : fderiv ℝ f x (y - x) = ∫ _ in (0 : ℝ)..1, fderiv ℝ f x (y - x) := by simp
  rw [show f y - (f x + fderiv ℝ f x (y - x)) =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x) (y - x) by
    rw [← sub_sub, hftc, hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    simp only [sub_apply]]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := L₁ * ‖y - x‖ ^ 2) fun t ht ↦ ?_).trans_eq (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hseg : x + t • (y - x) ∈ Metric.closedBall (0 : Vec d) R := by
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [← hcomb]; exact (convex_closedBall (0 : Vec d) R) hx hy
      (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have h2 := hfd_lip (x + t • (y - x)) hseg x hx
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h2
  calc ‖(fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x) (y - x)‖
      ≤ ‖fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (L₁ * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = L₁ * t * ‖y - x‖ ^ 2 := by ring
    _ ≤ L₁ * 1 * ‖y - x‖ ^ 2 := by gcongr; exact ht.2
    _ = L₁ * ‖y - x‖ ^ 2 := by ring

private lemma flowMap_taylor2_bound {d : ℕ} {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f)
    (hfLip : IsGloballyLipschitz f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ x ∈ Metric.closedBall (0 : Vec d) R,
        ‖flowMap f hfLip s x - (x + s • f x + (s ^ 2 / 2) • fderiv ℝ f x (f x))‖ ≤ C * s ^ 3 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  obtain ⟨K, hK⟩ := isGloballyLipschitz_iff.mp hfLip
  obtain ⟨M_init, _, _, hM_init, _, _, hf_init, _, _⟩ := exists_c2_bounds_on_ball hf2 hR
  let R₁ := R + M_init * Real.exp (K : ℝ) + 1
  have hR_le_R₁ : R ≤ R₁ := by
    have : 0 ≤ M_init * Real.exp (K : ℝ) := by positivity
    dsimp [R₁]; linarith
  obtain ⟨M₀, M₁, L₁, hM₀, hM₁, hL₁, hf₀, hfd₁, hfd₂⟩ :=
    exists_c2_bounds_on_ball hf2 (by positivity : 0 ≤ R₁)
  refine ⟨L₁ * M₀ ^ 2 + M₁ ^ 2 * M₀, by positivity, fun {s} hs0 hs1 x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hstay : ∀ u ∈ Set.Icc (0 : ℝ) s, flowMap f hfLip u x ∈ Metric.closedBall (0 : Vec d) R₁ := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hgr := norm_flowMap_sub_self_le hfLip hK x hu.1
    have htri : ‖flowMap f hfLip u x‖ ≤ ‖x‖ + ‖flowMap f hfLip u x - x‖ := by
      simpa using norm_add_le x (flowMap f hfLip u x - x)
    have hfx_le : ‖f x‖ ≤ M_init := hf_init x hx
    have hexp_le : Real.exp ((K : ℝ) * u) ≤ Real.exp (K : ℝ) :=
      Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_nonneg K, hu.1, hu.2])
    have hprod_le : ‖f x‖ * u * Real.exp ((K : ℝ) * u) ≤ M_init * 1 * Real.exp (K : ℝ) := by
      have h1 : ‖f x‖ * u ≤ M_init * 1 :=
        mul_le_mul hfx_le (hu.2.trans hs1) hu.1 hM_init
      exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    dsimp [R₁]; linarith
  have hdisp1 : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖flowMap f hfLip u x - x‖ ≤ M₀ * u := by
    intro u hu; rw [flowMap_eq_add_integral f hfLip x u, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀) fun r hr ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hu.1])
    rw [Set.uIoc_of_le hu.1] at hr; exact hf₀ _ (hstay r ⟨hr.1.le, hr.2.trans hu.2⟩)
  have hdisp2 : ∀ u ∈ Set.Icc (0 : ℝ) s,
      ‖flowMap f hfLip u x - (x + u • f x)‖ ≤ M₁ * M₀ * u ^ 2 := by
    intro u hu
    have hint : IntervalIntegrable (fun r : ℝ ↦ f (flowMap f hfLip r x)) volume 0 u :=
      (hf.continuous.comp (continuous_iff_continuousAt.mpr fun r ↦
        (hasDerivAt_flowMap f hfLip x r).continuousAt)).intervalIntegrable 0 u
    rw [show flowMap f hfLip u x - (x + u • f x) =
        ∫ r in (0 : ℝ)..u, (f (flowMap f hfLip r x) - f x) by
      rw [flowMap_eq_add_integral f hfLip x u, ← sub_sub, add_sub_cancel_left,
        intervalIntegral.integral_sub hint intervalIntegrable_const]
      simp]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M₁ * M₀ * u) fun r hr ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hu.1]; ring)
    rw [Set.uIoc_of_le hu.1] at hr
    have hmvt := (convex_closedBall (0 : Vec d) R₁).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hf.differentiable (by simp)).differentiableAt) hfd₁
      (Metric.closedBall_subset_closedBall hR_le_R₁ hx)
      (hstay r ⟨hr.1.le, hr.2.trans hu.2⟩)
    exact hmvt.trans ((mul_le_mul_of_nonneg_left (hdisp1 r ⟨hr.1.le, hr.2.trans hu.2⟩) hM₁).trans
      (by nlinarith [hr.1, hr.2, mul_nonneg hM₁ hM₀]))
  have hint_f : IntervalIntegrable (fun u : ℝ ↦ f (flowMap f hfLip u x)) volume 0 s :=
    (hf.continuous.comp (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_flowMap f hfLip x u).continuousAt)).intervalIntegrable 0 s
  have hint_lin : IntervalIntegrable (fun u : ℝ ↦ f x + u • fderiv ℝ f x (f x)) volume 0 s :=
    (continuous_const.add (continuous_id.smul continuous_const)).intervalIntegrable 0 s
  have hint_u_val : ∫ u in (0 : ℝ)..s, u = s ^ 2 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (f := fun u : ℝ ↦ u ^ 2 / 2) (f' := fun u : ℝ ↦ u)
      (fun u _ ↦ by simpa using ((hasDerivAt_id u).pow 2).div_const 2)
      (continuous_id.intervalIntegrable 0 s)
    linarith [show s ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 = s ^ 2 / 2 by ring]
  have hint_term2 : IntervalIntegrable (fun u : ℝ ↦ u • fderiv ℝ f x (f x)) volume 0 s :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 s
  have hint_lin_val : ∫ u in (0 : ℝ)..s, (f x + u • fderiv ℝ f x (f x)) =
      s • f x + (s ^ 2 / 2) • fderiv ℝ f x (f x) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_term2,
      intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const, hint_u_val]
  rw [show flowMap f hfLip s x - (x + s • f x + (s ^ 2 / 2) • fderiv ℝ f x (f x)) =
      ∫ u in (0 : ℝ)..s, (f (flowMap f hfLip u x) - (f x + u • fderiv ℝ f x (f x))) by
    rw [add_assoc x, ← hint_lin_val, flowMap_eq_add_integral f hfLip x s,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint_f hint_lin]]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (L₁ * M₀ ^ 2 + M₁ ^ 2 * M₀) * s ^ 2) fun u hu ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hs0]; ring)
  rw [Set.uIoc_of_le hs0] at hu
  have hx₁ : x ∈ Metric.closedBall (0 : Vec d) R₁ :=
    Metric.closedBall_subset_closedBall hR_le_R₁ hx
  have h1 := norm_sub_fderiv_le_of_ball hf2 hL₁ hfd₂ hx₁ (hstay u ⟨hu.1.le, hu.2⟩)
  have h2 : ‖fderiv ℝ f x (flowMap f hfLip u x - (x + u • f x))‖ ≤
      M₁ * ‖flowMap f hfLip u x - (x + u • f x)‖ :=
    (ContinuousLinearMap.le_opNorm (fderiv ℝ f x) _).trans
      (mul_le_mul_of_nonneg_right (hfd₁ x hx₁) (norm_nonneg _))
  rw [show f (flowMap f hfLip u x) - (f x + u • fderiv ℝ f x (f x)) =
      (f (flowMap f hfLip u x) - (f x + fderiv ℝ f x (flowMap f hfLip u x - x))) +
        fderiv ℝ f x (flowMap f hfLip u x - (x + u • f x)) by
    rw [map_sub, map_sub, map_add, map_smul]; abel]
  have hsq : ‖flowMap f hfLip u x - x‖ ^ 2 ≤ (M₀ * u) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hM₀ hu.1.le)]
    exact hdisp1 u ⟨hu.1.le, hu.2⟩)
  have husq : u ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hu.1.le, abs_of_nonneg hs0]; exact hu.2)
  refine (norm_add_le _ _).trans (add_le_add h1 h2 |>.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hsq hL₁,
    mul_le_mul_of_nonneg_left (hdisp2 u ⟨hu.1.le, hu.2⟩) hM₁,
    mul_le_mul_of_nonneg_left husq (show 0 ≤ L₁ * M₀ ^ 2 + M₁ ^ 2 * M₀ by positivity)]

private lemma flowMap_compose_taylor2 {d : ℕ} {w : Vec d → Vec d} (hw : ContDiff ℝ ∞ w)
    (hwLip : IsGloballyLipschitz w) {R M_a M_b E : ℝ}
    (hR : 0 ≤ R) (hMa : 0 ≤ M_a) (hMb : 0 ≤ M_b) (hE : 0 ≤ E) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {x y a b : Vec d}, x ∈ Metric.closedBall (0 : Vec d) R →
        ‖a‖ ≤ M_a → ‖b‖ ≤ M_b → ‖y - (x + s • a + s ^ 2 • b)‖ ≤ E * s ^ 3 →
        ‖flowMap w hwLip s y - (x + s • (a + w x) +
          s ^ 2 • (b + fderiv ℝ w x a + (1 / 2 : ℝ) • fderiv ℝ w x (w x)))‖ ≤ C' * s ^ 3 := by
  let R_y := R + M_a + M_b + E
  have hRy : 0 ≤ R_y := by positivity
  obtain ⟨C_t, hCt, htaylor⟩ := flowMap_taylor2_bound hw hwLip hRy
  obtain ⟨M₀, M₁, L₁, hM₀, hM₁, hL₁, hw₀, hwd₁, hwd₂⟩ :=
    exists_c2_bounds_on_ball (hw.of_le (by simp)) hRy
  let D_yx := M_a + M_b + E
  let C' := C_t + E + L₁ * D_yx ^ 2 + M₁ * (M_b + E) +
    (1 / 2 : ℝ) * (L₁ * D_yx * M₀ + M₁ ^ 2 * D_yx)
  refine ⟨C', by positivity, fun {s} hs0 hs1 {x y a b} hx ha hb hy ↦ ?_⟩
  have hs2_le_s : s ^ 2 ≤ s := by nlinarith
  have hs3_le_s2 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have hy_sub_sa : ‖y - (x + s • a)‖ ≤ (M_b + E) * s ^ 2 := by
    rw [show y - (x + s • a) = (y - (x + s • a + s ^ 2 • b)) + s ^ 2 • b by abel]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s)]
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg s)]
  have hyx : ‖y - x‖ ≤ D_yx * s := by
    rw [show y - x = (y - (x + s • a)) + s • a by abel]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hs0]
    dsimp [D_yx]; nlinarith [mul_le_mul_of_nonneg_left ha hs0]
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_ball : y ∈ Metric.closedBall (0 : Vec d) R_y := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
    dsimp [R_y, D_yx]; nlinarith
  have hx_ball : x ∈ Metric.closedBall (0 : Vec d) R_y :=
    Metric.closedBall_subset_closedBall (by dsimp [R_y]; linarith) hx
  have h2 : ‖w y - (w x + s • fderiv ℝ w x a)‖ ≤ (L₁ * D_yx ^ 2 + M₁ * (M_b + E)) * s ^ 2 := by
    rw [show w y - (w x + s • fderiv ℝ w x a) =
      (w y - (w x + fderiv ℝ w x (y - x))) + fderiv ℝ w x (y - (x + s • a)) by
      rw [map_sub, map_sub, map_add, map_smul]; abel]
    have ha1 := norm_sub_fderiv_le_of_ball (hw.of_le (by simp)) hL₁ hwd₂ hx_ball hy_ball
    have ha2 : ‖fderiv ℝ w x (y - (x + s • a))‖ ≤ M₁ * ‖y - (x + s • a)‖ :=
      (ContinuousLinearMap.le_opNorm (fderiv ℝ w x) _).trans
        (mul_le_mul_of_nonneg_right (hwd₁ x hx_ball) (norm_nonneg _))
    have hsq : ‖y - x‖ ^ 2 ≤ (D_yx * s) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by positivity) hs0)]; exact hyx)
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hsq hL₁, mul_le_mul_of_nonneg_left hy_sub_sa hM₁]
  have h3 : ‖fderiv ℝ w y (w y) - fderiv ℝ w x (w x)‖ ≤ (L₁ * D_yx * M₀ + M₁ ^ 2 * D_yx) * s := by
    rw [show fderiv ℝ w y (w y) - fderiv ℝ w x (w x) =
      (fderiv ℝ w y - fderiv ℝ w x) (w y) + fderiv ℝ w x (w y - w x) by simp]
    have hb1 : ‖(fderiv ℝ w y - fderiv ℝ w x) (w y)‖ ≤ (L₁ * ‖y - x‖) * M₀ :=
      (ContinuousLinearMap.le_opNorm (fderiv ℝ w y - fderiv ℝ w x) _).trans
        (mul_le_mul (hwd₂ y hy_ball x hx_ball) (hw₀ y hy_ball) (norm_nonneg _) (by positivity))
    have hb2 : ‖fderiv ℝ w x (w y - w x)‖ ≤ M₁ * (M₁ * ‖y - x‖) :=
      (ContinuousLinearMap.le_opNorm (fderiv ℝ w x) _).trans
        ((mul_le_mul_of_nonneg_right (hwd₁ x hx_ball) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left
            ((convex_closedBall (0 : Vec d) R_y).norm_image_sub_le_of_norm_fderiv_le
              (fun z _ ↦ (hw.differentiable (by simp)).differentiableAt) hwd₁ hx_ball hy_ball) hM₁))
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hyx (mul_nonneg hL₁ hM₀),
      mul_le_mul_of_nonneg_left hyx (sq_nonneg M₁)]
  rw [show flowMap w hwLip s y - (x + s • (a + w x) +
      s ^ 2 • (b + fderiv ℝ w x a + (1 / 2 : ℝ) • fderiv ℝ w x (w x))) =
      (flowMap w hwLip s y - (y + s • w y + (s ^ 2 / 2) • fderiv ℝ w y (w y))) +
      (y - (x + s • a + s ^ 2 • b)) + s • (w y - (w x + s • fderiv ℝ w x a)) +
      (s ^ 2 / 2) • (fderiv ℝ w y (w y) - fderiv ℝ w x (w x)) by
    simp only [smul_add, smul_sub, smul_smul]; module]
  have hn3 : ‖s • (w y - (w x + s • fderiv ℝ w x a))‖ ≤
      (L₁ * D_yx ^ 2 + M₁ * (M_b + E)) * s ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left h2 hs0).trans_eq (by ring)
  have hn4 : ‖(s ^ 2 / 2) • (fderiv ℝ w y (w y) - fderiv ℝ w x (w x))‖ ≤
      ((1 / 2 : ℝ) * (L₁ * D_yx * M₀ + M₁ ^ 2 * D_yx)) * s ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (htaylor hs0 hs1 y hy_ball) hy)) hn3)) hn4
    |>.trans_eq ?_)
  dsimp [C']; ring

/-- Single 4-flow commutator step
$\phi_{-g}^s \circ \phi_{-f}^s \circ \phi_g^s \circ \phi_f^s$ (`root.tex`, lines 879–884). -/
noncomputable def commStep {d : ℕ} (f g : Vec d → Vec d)
    (hf : IsGloballyLipschitz f) (hg : IsGloballyLipschitz g) (s : ℝ) (x : Vec d) : Vec d :=
  flowMap (-g) (isGloballyLipschitz_neg hg) s
    (flowMap (-f) (isGloballyLipschitz_neg hf) s
      (flowMap g hg s (flowMap f hf s x)))

theorem commStep_def {d : ℕ} (f g : Vec d → Vec d)
    (hf : IsGloballyLipschitz f) (hg : IsGloballyLipschitz g) (s : ℝ) (x : Vec d) :
    commStep f g hf hg s x =
      flowMap (-g) (isGloballyLipschitz_neg hg) s
        (flowMap (-f) (isGloballyLipschitz_neg hf) s
          (flowMap g hg s (flowMap f hf s x))) := by rfl

private lemma commStep_taylor_bound {d : ℕ} {f g : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfLip : IsGloballyLipschitz f) (hgLip : IsGloballyLipschitz g) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ x ∈ Metric.closedBall (0 : Vec d) R,
        ‖commStep f g hfLip hgLip s x - (x + s ^ 2 • vecLieBracket f g x)‖ ≤ C * s ^ 3 := by
  obtain ⟨Mf₀, Mf₁, _, hMf₀, hMf₁, _, hf₀, hfd₁, _⟩ :=
    exists_c2_bounds_on_ball (hf.of_le (by simp)) hR
  obtain ⟨Mg₀, Mg₁, _, hMg₀, hMg₁, _, hg₀, hgd₁, _⟩ :=
    exists_c2_bounds_on_ball (hg.of_le (by simp)) hR
  obtain ⟨C₁, _, hstep1⟩ := flowMap_compose_taylor2 hf hfLip
    (R := R) (M_a := 0) (M_b := 0) (E := 0) hR le_rfl le_rfl le_rfl
  obtain ⟨C₂, _, hstep2⟩ := flowMap_compose_taylor2 hg hgLip
    (R := R) (M_a := Mf₀) (M_b := (1 / 2 : ℝ) * (Mf₁ * Mf₀)) (E := C₁)
    hR hMf₀ (by positivity) (by positivity : 0 ≤ C₁)
  obtain ⟨C₃, _, hstep3⟩ := flowMap_compose_taylor2 hf.neg (isGloballyLipschitz_neg hfLip)
    (R := R) (M_a := Mf₀ + Mg₀)
    (M_b := (1 / 2 : ℝ) * (Mf₁ * Mf₀) + Mg₁ * Mf₀ + (1 / 2 : ℝ) * (Mg₁ * Mg₀)) (E := C₂)
    hR (by positivity) (by positivity) (by positivity : 0 ≤ C₂)
  obtain ⟨C₄, hC₄, hstep4⟩ := flowMap_compose_taylor2 hg.neg (isGloballyLipschitz_neg hgLip)
    (R := R) (M_a := Mg₀)
    (M_b := (Mg₁ * Mf₀ + Mf₁ * Mg₀) + (1 / 2 : ℝ) * (Mg₁ * Mg₀)) (E := C₃)
    hR hMg₀ (by positivity) (by positivity : 0 ≤ C₃)
  refine ⟨C₄, hC₄, fun {s} hs0 hs1 x hx ↦ ?_⟩
  have h1 := hstep1 hs0 hs1 (x := x) (y := x) (a := 0) (b := 0) hx (by simp) (by simp) (by simp)
  simp only [zero_add, map_zero] at h1
  have hb₁ : ‖(1 / 2 : ℝ) • fderiv ℝ f x (f x)‖ ≤ (1 / 2 : ℝ) * (Mf₁ * Mf₀) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm (fderiv ℝ f x) _).trans
      (mul_le_mul (hfd₁ x hx) (hf₀ x hx) (norm_nonneg _) hMf₁)) (by positivity)
  have h2 := hstep2 hs0 hs1 (x := x) (y := flowMap f hfLip s x) (a := f x)
    (b := (1 / 2 : ℝ) • fderiv ℝ f x (f x)) hx (hf₀ x hx) hb₁ h1
  have hb₂ : ‖(1 / 2 : ℝ) • fderiv ℝ f x (f x) + fderiv ℝ g x (f x) +
      (1 / 2 : ℝ) • fderiv ℝ g x (g x)‖ ≤
      (1 / 2 : ℝ) * (Mf₁ * Mf₀) + Mg₁ * Mf₀ + (1 / 2 : ℝ) * (Mg₁ * Mg₀) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb₁ ?_)) ?_)
    · exact (ContinuousLinearMap.le_opNorm (fderiv ℝ g x) _).trans
        (mul_le_mul (hgd₁ x hx) (hf₀ x hx) (norm_nonneg _) hMg₁)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm (fderiv ℝ g x) _).trans
        (mul_le_mul (hgd₁ x hx) (hg₀ x hx) (norm_nonneg _) hMg₁)) (by positivity)
  have h3 := hstep3 hs0 hs1 (x := x) (y := flowMap g hgLip s (flowMap f hfLip s x))
    (a := f x + g x)
    (b := (1 / 2 : ℝ) • fderiv ℝ f x (f x) + fderiv ℝ g x (f x) +
      (1 / 2 : ℝ) • fderiv ℝ g x (g x))
    hx ((norm_add_le _ _).trans (add_le_add (hf₀ x hx) (hg₀ x hx))) hb₂ h2
  have ha₃_eq : f x + g x + -f x = g x := by abel
  have hb₃_eq : ((1 / 2 : ℝ) • fderiv ℝ f x (f x) + fderiv ℝ g x (f x) +
      (1 / 2 : ℝ) • fderiv ℝ g x (g x)) + fderiv ℝ (fun y ↦ -f y) x (f x + g x) +
      (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ -f y) x (-f x) =
      vecLieBracket f g x + (1 / 2 : ℝ) • fderiv ℝ g x (g x) := by
    have hfd_neg : fderiv ℝ (fun y ↦ -f y) x = -fderiv ℝ f x := fderiv_neg
    simp only [hfd_neg, neg_apply, map_neg, map_add, vecLieBracket_apply, neg_neg]; module
  rw [ha₃_eq, hb₃_eq] at h3
  have hb₃ : ‖vecLieBracket f g x + (1 / 2 : ℝ) • fderiv ℝ g x (g x)‖ ≤
      (Mg₁ * Mf₀ + Mf₁ * Mg₀) + (1 / 2 : ℝ) * (Mg₁ * Mg₀) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [vecLieBracket_apply, sub_eq_add_neg]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm (fderiv ℝ g x) _).trans
          (mul_le_mul (hgd₁ x hx) (hf₀ x hx) (norm_nonneg _) hMg₁)
      · rw [norm_neg]; exact (ContinuousLinearMap.le_opNorm (fderiv ℝ f x) _).trans
          (mul_le_mul (hfd₁ x hx) (hg₀ x hx) (norm_nonneg _) hMf₁)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm (fderiv ℝ g x) _).trans
        (mul_le_mul (hgd₁ x hx) (hg₀ x hx) (norm_nonneg _) hMg₁)) (by positivity)
  have h4 := hstep4 hs0 hs1 (x := x)
    (y := flowMap (-f) (isGloballyLipschitz_neg hfLip) s (flowMap g hgLip s (flowMap f hfLip s x)))
    (a := g x) (b := vecLieBracket f g x + (1 / 2 : ℝ) • fderiv ℝ g x (g x))
    hx (hg₀ x hx) hb₃ h3
  have ha₄_eq : g x + -g x = 0 := by abel
  have hb₄_eq : (vecLieBracket f g x + (1 / 2 : ℝ) • fderiv ℝ g x (g x)) +
      fderiv ℝ (fun y ↦ -g y) x (g x) + (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ -g y) x (-g x) =
      vecLieBracket f g x := by
    have hgd_neg : fderiv ℝ (fun y ↦ -g y) x = -fderiv ℝ g x := fderiv_neg
    simp only [hgd_neg, neg_apply, map_neg, neg_neg]; module
  rwa [ha₄_eq, hb₄_eq, smul_zero, add_zero] at h4

private lemma contDiff_flowMap_uncurry {d : ℕ} {w : Vec d → Vec d} (hw : ContDiff ℝ ∞ w)
    (hwLip : IsGloballyLipschitz w) :
    ContDiff ℝ 3 (fun p : ℝ × Vec d ↦ flowMap w hwLip p.1 p.2) := by
  obtain ⟨K, hK⟩ := isGloballyLipschitz_iff.mp hwLip
  have heq : (fun p : ℝ × Vec d ↦ flowMap w hwLip p.1 p.2) =
      Function.uncurry (TauCeti.flowOfLipschitz w hK).toFun := by
    funext p; exact flowMap_eq_flowOfLipschitz hwLip hK p.1 p.2
  rw [heq]
  exact TauCeti.contDiff_flowOfLipschitz 2 w hK (hw.of_le (by simp))

private lemma hasDerivAt_flowMap_comp_zero {d : ℕ} {w : Vec d → Vec d} (hw : ContDiff ℝ ∞ w)
    (hwLip : IsGloballyLipschitz w) {γ : ℝ → Vec d} {y v₀ : Vec d}
    (hγ0 : γ 0 = y) (hγ : HasDerivAt γ v₀ 0) :
    HasDerivAt (fun s : ℝ ↦ flowMap w hwLip s (γ s)) (w y + v₀) 0 := by
  have hw3 := contDiff_flowMap_uncurry hw hwLip
  have hfd := ((hw3.differentiable (by decide)).differentiableAt (x := ((0 : ℝ), y))).hasFDerivAt
  have hγ_pair : HasDerivAt (fun s : ℝ ↦ (s, γ s)) ((1 : ℝ), v₀) 0 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) hγ
  have hfd' : HasFDerivAt (fun p : ℝ × Vec d ↦ flowMap w hwLip p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Vec d ↦ flowMap w hwLip p.1 p.2) ((0 : ℝ), y)) ((0 : ℝ), γ 0) := by
    rwa [hγ0]
  have hcomp := hfd'.comp_hasDerivAt (0 : ℝ) hγ_pair
  have h0_pair : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : Vec d)) 0 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) y)
  have ht : fderiv ℝ (fun p : ℝ × Vec d ↦ flowMap w hwLip p.1 p.2) ((0 : ℝ), y) (1, 0) = w y :=
    (hfd.comp_hasDerivAt (0 : ℝ) h0_pair).unique
      (by simpa [Function.comp_def] using hasDerivAt_flowMap w hwLip y 0)
  have hx : fderiv ℝ (fun p : ℝ × Vec d ↦ flowMap w hwLip p.1 p.2) ((0 : ℝ), y) (0, v₀) = v₀ := by
    have hy_pair : HasFDerivAt (fun z : Vec d ↦ ((0 : ℝ), z))
        ((0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d))) y := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    have hx' := hfd.comp y hy_pair
    have h0 : ((fun p : ℝ × Vec d ↦ flowMap w hwLip p.1 p.2) ∘ Prod.mk 0) = id := by ext z; simp
    rw [h0] at hx'
    simpa using congr_arg (fun L : Vec d →L[ℝ] Vec d ↦ L v₀)
      (hx'.unique (hasFDerivAt_id (𝕜 := ℝ) y))
  have hsplit : ((1 : ℝ), v₀) = ((1 : ℝ), (0 : Vec d)) + ((0 : ℝ), v₀) := by simp
  rw [Function.comp_def, hsplit, map_add, ht, hx] at hcomp
  exact hcomp

private lemma commStep_lipschitz_on_ball {d : ℕ} {f g : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfLip : IsGloballyLipschitz f) (hgLip : IsGloballyLipschitz g) (R : ℝ) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ x ∈ Metric.closedBall (0 : Vec d) R, ∀ y ∈ Metric.closedBall (0 : Vec d) R,
        ‖commStep f g hfLip hgLip s x - commStep f g hfLip hgLip s y‖ ≤
          (1 + C_lip * s ^ 2) * ‖x - y‖ := by
  let Φ : ℝ × Vec d → Vec d := fun p ↦ commStep f g hfLip hgLip p.1 p.2
  have hΦ3 : ContDiff ℝ 3 Φ := by
    have h1 := contDiff_flowMap_uncurry hf hfLip
    have h2 := (contDiff_flowMap_uncurry hg hgLip).comp (contDiff_fst.prodMk h1)
    have h3 := (contDiff_flowMap_uncurry hf.neg (isGloballyLipschitz_neg hfLip)).comp
      (contDiff_fst.prodMk h2)
    exact (contDiff_flowMap_uncurry hg.neg (isGloballyLipschitz_neg hgLip)).comp
      (contDiff_fst.prodMk h3)
  let embX : Vec d →L[ℝ] ℝ × Vec d := (0 : Vec d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec d))
  let J : ℝ × Vec d → (Vec d →L[ℝ] Vec d) := fun p ↦ (fderiv ℝ Φ p).comp embX
  have hJ2 : ContDiff ℝ 2 J := (hΦ3.fderiv_right (m := 2) le_rfl).clm_comp contDiff_const
  have hJ_eq : ∀ s : ℝ, ∀ z : Vec d, fderiv ℝ (commStep f g hfLip hgLip s) z = J (s, z) :=
    fun s z ↦ (((hΦ3.differentiable (by decide)).differentiableAt
      (x := (s, z))).hasFDerivAt.comp z ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))).fderiv
  have hΦ_t0 : ∀ y : Vec d, fderiv ℝ Φ ((0 : ℝ), y) (1, 0) = 0 := by
    intro y
    have h1 := hasDerivAt_flowMap_comp_zero hf hfLip (rfl : y = y) (hasDerivAt_const 0 y)
    rw [add_zero] at h1
    have h2 := hasDerivAt_flowMap_comp_zero hg hgLip (y := y) (flowMap_zero f hfLip y) h1
    have h3 := hasDerivAt_flowMap_comp_zero hf.neg (isGloballyLipschitz_neg hfLip) (y := y)
      (by simp [flowMap_zero]) h2
    have h4 := hasDerivAt_flowMap_comp_zero hg.neg (isGloballyLipschitz_neg hgLip) (y := y)
      (by simp [flowMap_zero]) h3
    have h0y_pair : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : Vec d)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) y)
    have h4_eq : (fun s : ℝ ↦ Φ (s, y)) =
        (fun s ↦ flowMap (fun x ↦ -g x) (isGloballyLipschitz_neg hgLip) s
          (flowMap (fun x ↦ -f x) (isGloballyLipschitz_neg hfLip) s
            (flowMap g hgLip s (flowMap f hfLip s y)))) := by
      funext s; dsimp [Φ]; rw [commStep_def]; rfl
    have h4' : HasDerivAt (fun s : ℝ ↦ Φ (s, y)) 0 0 := by
      rw [h4_eq, show (0 : Vec d) = -g y + (-f y + (g y + f y)) by abel]
      exact h4
    exact (((hΦ3.differentiable (by decide)).differentiableAt
      (x := ((0 : ℝ), y))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0y_pair).unique
        (show HasDerivAt (Φ ∘ fun s ↦ (s, y)) 0 0 from h4')
  have hJs0 : ∀ z : Vec d, fderiv ℝ (fun s : ℝ ↦ J (s, z)) 0 = 0 := by
    intro z
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have h0z_pair : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : Vec d)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) z)
    have hJ_d0 := ((hJ2.differentiable two_ne_zero).differentiableAt
      (x := ((0 : ℝ), z))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0z_pair
    have hJ_d0_eq : fderiv ℝ (fun s : ℝ ↦ J (s, z)) 0 1 = fderiv ℝ J ((0 : ℝ), z) (1, 0) := by
      simpa [Function.comp_def] using
        congr_arg (fun L : ℝ →L[ℝ] (Vec d →L[ℝ] Vec d) ↦ L 1) hJ_d0.hasFDerivAt.fderiv
    have h_ev : HasDerivAt (fun s : ℝ ↦ J (s, z) v)
        (fderiv ℝ (fun s : ℝ ↦ J (s, z)) 0 1 v) 0 := by
      rw [hJ_d0_eq]
      simpa [Function.comp_def] using hJ_d0.clm_apply (hasDerivAt_const (0 : ℝ) v)
    have hΦ_dt :=
      (((hΦ3.fderiv_right (m := 2) le_rfl).differentiable two_ne_zero).differentiableAt
        (x := ((0 : ℝ), z))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0z_pair
    have h_phi : HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ (s, z) (0, v))
        (fderiv ℝ (fderiv ℝ Φ) ((0 : ℝ), z) (1, 0) (0, v)) 0 := by
      simpa [Function.comp_def] using hΦ_dt.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
    have hzv_pair : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), z + t • v)) ((0 : ℝ), v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const v))
    have hΦ_dx_base : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) ((0 : ℝ), z))
        ((0 : ℝ), z + (0 : ℝ) • v) := by
      simpa using
        (((hΦ3.fderiv_right (m := 2) le_rfl).differentiable two_ne_zero).differentiableAt
          (x := ((0 : ℝ), z))).hasFDerivAt
    have hΦ_dx := hΦ_dx_base.comp_hasDerivAt (0 : ℝ) hzv_pair
    have h_x : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ ((0 : ℝ), z + t • v) ((1 : ℝ), (0 : Vec d)))
        (fderiv ℝ (fderiv ℝ Φ) ((0 : ℝ), z) ((0 : ℝ), v) ((1 : ℝ), (0 : Vec d))) 0 := by
      simpa [Function.comp_def] using
        hΦ_dx.clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : Vec d)))
    have h_zero : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ ((0 : ℝ), z + t • v) ((1 : ℝ), (0 : Vec d)))
        0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : Vec d)).congr_of_eventuallyEq
        (.of_forall fun t ↦ hΦ_t0 (z + t • v))
    have h11 : fderiv ℝ (fun s : ℝ ↦ J (s, z)) 0 u v =
        u • fderiv ℝ (fun s : ℝ ↦ J (s, z)) 0 1 v := by
      have : u = u • (1 : ℝ) := by simp
      rw [this, map_smul, smul_apply]; simp
    simp only [zero_apply]
    rw [h11, h_ev.unique h_phi,
      ((hΦ3.contDiffAt (x := ((0 : ℝ), z))).isSymmSndFDerivAt (by norm_num)).eq
        ((1 : ℝ), (0 : Vec d)) ((0 : ℝ), v),
      h_x.unique h_zero, smul_zero]
  have hJ2_cont : Continuous (fderiv ℝ (fderiv ℝ J)) :=
    (hJ2.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  obtain ⟨c₂, hc₂⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec d) R)).exists_bound_of_continuousOn
      (hJ2_cont.norm).continuousOn
  let L_J := max c₂ 0
  refine ⟨L_J, le_max_right _ _, fun {s} hs0 hs1 x hx y hy ↦ ?_⟩
  refine (convex_closedBall (0 : Vec d) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((hΦ3.differentiable (by decide)).differentiableAt (x := (s, z))).comp z
      ((differentiableAt_const s).prodMk differentiableAt_id))
    (fun z hz ↦ ?_) hy hx
  rw [hJ_eq s z]
  have hJ_s2 : ContDiff ℝ 2 (fun t : ℝ ↦ J (t, z)) := hJ2.comp (contDiff_id.prodMk contDiff_const)
  have h1d : ‖J (s, z) - J (0, z)‖ ≤ L_J * s ^ 2 := by
    have hstep : ∀ t ∈ Metric.closedBall (0 : ℝ) 1,
        ‖fderiv ℝ (fun u : ℝ ↦ J (u, z)) t - fderiv ℝ (fun u : ℝ ↦ J (u, z)) 0‖ ≤ L_J * |t| := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
      have h_lin : ∀ u : ℝ, fderiv ℝ (fun r : ℝ ↦ J (r, z)) u =
          (fderiv ℝ J (u, z)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0) := fun u ↦ by
        have hcomp_u := (((hJ2.differentiable two_ne_zero).differentiableAt
          (x := (u, z))).hasFDerivAt.comp u
          ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) z u))).fderiv
        exact hcomp_u
      have h_mvt := (convex_closedBall (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le (C := L_J)
        (fun u _ ↦
          ((hJ_s2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt)
        (fun u hu ↦ ?_) (Metric.mem_closedBall_self zero_le_one)
        (by rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
      · simpa [Real.norm_eq_abs] using h_mvt
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hu
        have hcomp2 : fderiv ℝ (fun r : ℝ ↦ fderiv ℝ (fun w : ℝ ↦ J (w, z)) r) u =
            ((ContinuousLinearMap.compL ℝ ℝ (ℝ × Vec d) (Vec d →L[ℝ] Vec d)).flip
              ((ContinuousLinearMap.id ℝ ℝ).prod 0)).comp
              ((fderiv ℝ (fderiv ℝ J) (u, z)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) := by
          rw [show (fun r : ℝ ↦ fderiv ℝ (fun w : ℝ ↦ J (w, z)) r) =
            fun r : ℝ ↦ (fderiv ℝ J (r, z)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0) from
              funext h_lin]
          have h1 :=
            ((hJ2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
              (x := (u, z)).hasFDerivAt.comp u
              ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) z u))
          exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × Vec d) (Vec d →L[ℝ] Vec d)).flip
            ((ContinuousLinearMap.id ℝ ℝ).prod 0)).hasFDerivAt.comp u h1).fderiv
        rw [hcomp2]
        have hp : ‖((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Vec d))‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp [Prod.norm_def]
        have hop1 : ‖((ContinuousLinearMap.compL ℝ ℝ (ℝ × Vec d) (Vec d →L[ℝ] Vec d)).flip
            ((ContinuousLinearMap.id ℝ ℝ).prod 0))‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦
            (ContinuousLinearMap.opNorm_comp_le L _).trans
              ((mul_le_mul_of_nonneg_left hp (norm_nonneg L)).trans_eq (by ring))
        have hb := hc₂ (u, z) ⟨hu, hz⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
        calc ‖(((ContinuousLinearMap.compL ℝ ℝ (ℝ × Vec d) (Vec d →L[ℝ] Vec d)).flip
                ((ContinuousLinearMap.id ℝ ℝ).prod 0)).comp
                ((fderiv ℝ (fderiv ℝ J) (u, z)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)))‖
            ≤ 1 * (L_J * 1) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hop1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul (hb.trans (le_max_left _ _)) hp (norm_nonneg _) (le_max_right _ _)))
                (norm_nonneg _) zero_le_one)
          _ = L_J := by ring
    have h_mvt0 := (convex_closedBall (0 : ℝ) s).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ ↦ (hJ_s2.differentiable two_ne_zero).differentiableAt)
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
        have h1 := hstep t (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact ht.trans hs1)
        rw [hJs0 z, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left ht (le_max_right _ _)))
      (Metric.mem_closedBall_self hs0)
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hs0])
    exact h_mvt0.trans_eq (by rw [sub_zero, Real.norm_of_nonneg hs0]; ring)
  have hJ0_eq : J (0, z) = ContinuousLinearMap.id ℝ (Vec d) := by
    rw [← hJ_eq 0 z]; have h0 : commStep f g hfLip hgLip 0 = id := by ext w; simp [commStep_def]
    rw [h0, fderiv_id]
  have hid_le : ‖ContinuousLinearMap.id ℝ (Vec d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have htri : ‖J (s, z)‖ ≤ ‖J (0, z)‖ + ‖J (s, z) - J (0, z)‖ := by
    simpa using norm_add_le (J (0, z)) (J (s, z) - J (0, z))
  rw [hJ0_eq] at htri h1d; linarith

theorem commutator_flow_approx {d : ℕ} {f g h : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfLip : IsGloballyLipschitz f) (hgLip : IsGloballyLipschitz g) (hhLip : IsGloballyLipschitz h)
    {R_ball R_in τ M_h : ℝ} (hRin : 0 ≤ R_in) (hτ : 0 ≤ τ) (hMh : 0 ≤ M_h)
    (heq : EqOn h (vecLieBracket f g) (Metric.closedBall (0 : Vec d) R_ball))
    (hbound : ∀ y ∈ Metric.closedBall (0 : Vec d) R_ball, ‖h y‖ ≤ M_h)
    (hR_ball : R_in + M_h * τ + 1 ≤ R_ball) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Real.sqrt (τ / (n : ℝ)) ≤ 1 ∧
      ∀ k ≤ n, ∀ x ∈ Metric.closedBall (0 : Vec d) R_in,
        ‖flowMap h hhLip ((k : ℝ) * (τ / (n : ℝ))) x -
          (commStep f g hfLip hgLip (Real.sqrt (τ / (n : ℝ))))^[k] x‖ ≤ min ε (1 / 2) := by
  have hRball_nn : 0 ≤ R_ball := by nlinarith [mul_nonneg hMh hτ]
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · refine ⟨1, Nat.zero_lt_one, by simp, fun k hk x _ ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Nat.cast_zero, zero_mul, flowMap_zero, Function.iterate_zero, id_eq, sub_self,
        norm_zero]
      exact le_min hε.le (by norm_num)
    · simp only [Nat.cast_one, one_mul, zero_div, Real.sqrt_zero, Function.iterate_one,
        commStep_def, flowMap_zero, sub_self, norm_zero]
      exact le_min hε.le (by norm_num)
  obtain ⟨C_comm, hCcomm, hcomm_taylor⟩ := commStep_taylor_bound hf hg hfLip hgLip hRball_nn
  obtain ⟨C_lip, hClip, hcomm_lip⟩ := commStep_lipschitz_on_ball hf hg hfLip hgLip R_ball
  obtain ⟨_, L_br, _, _, hLbr, _, hbr_fd⟩ :=
    exists_c2_bounds_on_ball ((contDiff_vecLieBracket hf hg).of_le (by simp)) hRball_nn
  let C_step := L_br * M_h + C_comm
  let C_bound := Real.exp (C_lip * τ) * C_step * τ + 1
  have hCbound_pos : 0 < C_bound := by positivity
  let δ_tol := min (min ε (1 / 2)) 1
  have hδ_pos : 0 < δ_tol := lt_min (lt_min hε (by norm_num)) zero_lt_one
  let B_big := max τ (τ * C_bound ^ 2 / δ_tol ^ 2) + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B_big
  let n := max N₀ 1
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let Δt := τ / (n : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hτ_pos hn_rpos
  let s := Real.sqrt Δt
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg Δt
  have hs_sq : s ^ 2 = Δt := Real.sq_sqrt hΔt_pos.le
  have hn_gt_B : B_big < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hs_le_one : s ≤ 1 := by
    rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_; rw [div_le_one hn_rpos]
    have : τ ≤ B_big := (le_max_left _ _).trans (by linarith); linarith
  have hCb_s : C_bound * s ≤ δ_tol := by
    have hsq : (C_bound * s) ^ 2 ≤ δ_tol ^ 2 := by
      rw [mul_pow, hs_sq, mul_div_assoc', div_le_iff₀ hn_rpos]
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp (lt_of_le_of_lt
        ((le_max_right _ _).trans (by linarith)) hn_gt_B)
      nlinarith
    nlinarith
  have hcb_bound : ∀ j ≤ n, Real.exp ((j : ℝ) * C_lip * Δt) * ((j : ℝ) * C_step * Δt * s) ≤
      C_bound * s := by
    intro j hj
    have hjΔt : (j : ℝ) * Δt ≤ τ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hΔt_pos.le).trans_eq
        (mul_div_cancel₀ τ hn_rpos.ne')
    have h1 : Real.exp ((j : ℝ) * C_lip * Δt) ≤ Real.exp (C_lip * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : (j : ℝ) * C_step * Δt * s ≤ C_step * τ * s := by
      rw [show (j : ℝ) * C_step * Δt * s = C_step * ((j : ℝ) * Δt) * s by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjΔt (by positivity)) hs_nn
    dsimp [C_bound]; nlinarith [mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le]
  refine ⟨n, hn_pos, hs_le_one, fun k hk x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R_in := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hstay_rball : ∀ u ∈ Set.Icc (0 : ℝ) τ,
      flowMap h hhLip u x ∈ Metric.closedBall (0 : Vec d) R_ball :=
    fun u hu ↦ norm_flowMap_le_of_norm_bound_on_ball hhLip hMh hbound
      hx_norm (by rw [abs_of_nonneg hτ]; exact hR_ball) u (by rwa [Set.uIcc_of_le hτ])
  have hstay_h : ∀ u ∈ Set.Icc (0 : ℝ) τ,
      flowMap h hhLip u x ∈ Metric.closedBall (0 : Vec d) (R_in + M_h * τ + 1 / 2) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdisp : ‖flowMap h hhLip u x - x‖ ≤ M_h * u := by
      rw [flowMap_eq_add_integral h hhLip x u, add_sub_cancel_left]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_h) fun r hr ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_nonneg hu.1])
      rw [Set.uIoc_of_le hu.1] at hr
      exact hbound _ (hstay_rball r ⟨hr.1.le, hr.2.trans hu.2⟩)
    have htri : ‖flowMap h hhLip u x‖ ≤ ‖x‖ + ‖flowMap h hhLip u x - x‖ := by
      simpa using norm_add_le x (flowMap h hhLip u x - x)
    nlinarith [hu.2]
  have h_one_step : ∀ j < n,
      ‖flowMap h hhLip (((j + 1 : ℕ) : ℝ) * Δt) x -
        commStep f g hfLip hgLip s (flowMap h hhLip ((j : ℝ) * Δt) x)‖ ≤ C_step * Δt * s := by
    intro j hj
    let t_j := (j : ℝ) * Δt; let t_j1 := ((j + 1 : ℕ) : ℝ) * Δt
    have htj_nn : 0 ≤ t_j := mul_nonneg (Nat.cast_nonneg j) hΔt_pos.le
    have htj1_le : t_j1 ≤ τ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hΔt_pos.le).trans_eq
        (mul_div_cancel₀ τ hn_rpos.ne')
    have htj1_sub : t_j1 - t_j = Δt := by simp only [t_j, t_j1, Nat.cast_add, Nat.cast_one]; ring
    let y_j := flowMap h hhLip t_j x
    have hyj_ball : y_j ∈ Metric.closedBall (0 : Vec d) R_ball :=
      hstay_rball t_j ⟨htj_nn, by linarith⟩
    have hflow_j1 : flowMap h hhLip t_j1 x = flowMap h hhLip Δt y_j := by
      rw [flowMap_add, ← htj1_sub, sub_add_cancel]
    have hdisp_u : ∀ u ∈ Set.Icc (0 : ℝ) Δt,
        flowMap h hhLip u y_j ∈ Metric.closedBall (0 : Vec d) R_ball ∧
        ‖flowMap h hhLip u y_j - y_j‖ ≤ M_h * u := by
      intro u hu
      have hmem : flowMap h hhLip u y_j ∈ Metric.closedBall (0 : Vec d) R_ball := by
        rw [flowMap_add]
        exact hstay_rball (u + t_j) ⟨add_nonneg hu.1 htj_nn, by linarith [hu.2, htj1_sub]⟩
      refine ⟨hmem, ?_⟩
      rw [flowMap_eq_add_integral h hhLip y_j u, add_sub_cancel_left]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_h) fun r hr ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_nonneg hu.1])
      rw [Set.uIoc_of_le hu.1] at hr; rw [flowMap_add]
      exact hbound _ (hstay_rball (r + t_j)
        ⟨add_nonneg hr.1.le htj_nn, by linarith [hr.2, hu.2, htj1_sub]⟩)
    have hint : IntervalIntegrable (fun u : ℝ ↦ h (flowMap h hhLip u y_j)) volume 0 Δt :=
      (hhLip.continuous.comp (continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_flowMap h hhLip y_j u).continuousAt)).intervalIntegrable 0 Δt
    have hexact : ‖flowMap h hhLip t_j1 x - (y_j + Δt • vecLieBracket f g y_j)‖ ≤
        L_br * M_h * Δt ^ 2 := by
      have hconst_br : Δt • vecLieBracket f g y_j = ∫ _ in (0 : ℝ)..Δt, vecLieBracket f g y_j := by
        rw [intervalIntegral.integral_const, sub_zero]
      rw [hflow_j1, flowMap_eq_add_integral h hhLip y_j Δt,
        add_sub_add_left_eq_sub, hconst_br,
        ← intervalIntegral.integral_sub hint intervalIntegrable_const]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := L_br * M_h * Δt) fun u hu ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_pos hΔt_pos]; ring)
      rw [Set.uIoc_of_le hΔt_pos.le] at hu
      obtain ⟨hu_b, hu_d⟩ := hdisp_u u ⟨hu.1.le, hu.2⟩
      rw [heq hu_b]
      have hmvt := (convex_closedBall (0 : Vec d) R_ball).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ ((contDiff_vecLieBracket hf hg).differentiable (by simp)).differentiableAt)
        hbr_fd.2.1 hyj_ball hu_b
      exact hmvt.trans ((mul_le_mul_of_nonneg_left hu_d hLbr).trans
        (by nlinarith [hu.1, hu.2, mul_nonneg hLbr hMh]))
    have hcomm_t := hcomm_taylor hs_nn hs_le_one y_j hyj_ball
    have hs3_eq : s ^ 3 = Δt * s := by
      calc s ^ 3 = s ^ 2 * s := by ring
        _ = Δt * s := by rw [hs_sq]
    rw [hs3_eq, hs_sq] at hcomm_t
    have htri : ‖flowMap h hhLip t_j1 x - commStep f g hfLip hgLip s y_j‖ ≤
        ‖flowMap h hhLip t_j1 x - (y_j + Δt • vecLieBracket f g y_j)‖ +
        ‖commStep f g hfLip hgLip s y_j - (y_j + Δt • vecLieBracket f g y_j)‖ := by
      rw [norm_sub_rev (commStep f g hfLip hgLip s y_j),
        ← sub_add_sub_cancel (flowMap h hhLip t_j1 x) (y_j + Δt • vecLieBracket f g y_j)
          (commStep f g hfLip hgLip s y_j)]
      exact norm_add_le _ _
    have hs_le_s : Δt ^ 2 ≤ Δt * s := by
      rw [← hs_sq]
      calc (s ^ 2) ^ 2 = s ^ 2 * s * s := by ring
        _ ≤ s ^ 2 * s * 1 := mul_le_mul_of_nonneg_left hs_le_one (by positivity)
        _ = s ^ 2 * s := by ring
    calc ‖flowMap h hhLip t_j1 x - commStep f g hfLip hgLip s y_j‖
        ≤ L_br * M_h * Δt ^ 2 + C_comm * (Δt * s) := htri.trans (add_le_add hexact hcomm_t)
      _ ≤ L_br * M_h * (Δt * s) + C_comm * (Δt * s) :=
          add_le_add (mul_le_mul_of_nonneg_left hs_le_s (mul_nonneg hLbr hMh)) le_rfl
      _ = C_step * Δt * s := by dsimp [C_step]; ring
  have hind : ∀ k ≤ n,
      ‖flowMap h hhLip ((k : ℝ) * Δt) x - (commStep f g hfLip hgLip s)^[k] x‖ ≤
        Real.exp ((k : ℝ) * C_lip * Δt) * ((k : ℝ) * C_step * Δt * s) ∧
      (commStep f g hfLip hgLip s)^[k] x ∈ Metric.closedBall (0 : Vec d) R_ball := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, Function.iterate_zero, id_eq,
        flowMap_zero, sub_self, norm_zero, le_rfl, true_and]
      exact Metric.closedBall_subset_closedBall (by linarith [mul_nonneg hMh hτ]) hx
    | succ k ih =>
      have hk_lt : k < n := hk
      obtain ⟨ih_err, ih_ball⟩ := ih hk_lt.le
      have hkΔt_le : (k : ℝ) * Δt ≤ τ :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) hΔt_pos.le).trans_eq
          (mul_div_cancel₀ τ hn_rpos.ne')
      have hyk_ball : flowMap h hhLip ((k : ℝ) * Δt) x ∈ Metric.closedBall (0 : Vec d) R_ball :=
        Metric.closedBall_subset_closedBall (by linarith) (hstay_h _ ⟨by positivity, hkΔt_le⟩)
      have hst2 := hcomm_lip hs_nn hs_le_one _ hyk_ball _ ih_ball
      rw [hs_sq] at hst2
      have h1_le_exp : 1 + C_lip * Δt ≤ Real.exp (C_lip * Δt) := by
        linarith [Real.add_one_le_exp (C_lip * Δt)]
      have hexp_mul : Real.exp (C_lip * Δt) * Real.exp ((k : ℝ) * C_lip * Δt) =
          Real.exp (((k + 1 : ℕ) : ℝ) * C_lip * Δt) := by
        rw [← Real.exp_add]; congr 1; simp only [Nat.cast_add, Nat.cast_one]; ring
      have hstep_comb : ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x -
            (commStep f g hfLip hgLip s)^[k + 1] x‖ ≤
          Real.exp (((k + 1 : ℕ) : ℝ) * C_lip * Δt) * (((k + 1 : ℕ) : ℝ) * C_step * Δt * s) := by
        rw [Function.iterate_succ_apply']
        have htri : ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x -
              commStep f g hfLip hgLip s ((commStep f g hfLip hgLip s)^[k] x)‖ ≤
            ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x -
              commStep f g hfLip hgLip s (flowMap h hhLip ((k : ℝ) * Δt) x)‖ +
            ‖commStep f g hfLip hgLip s (flowMap h hhLip ((k : ℝ) * Δt) x) -
              commStep f g hfLip hgLip s ((commStep f g hfLip hgLip s)^[k] x)‖ := by
          rw [← sub_add_sub_cancel (flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x)
            (commStep f g hfLip hgLip s (flowMap h hhLip ((k : ℝ) * Δt) x))]
          exact norm_add_le _ _
        have hterm1 := h_one_step k hk_lt
        have hterm2 : ‖commStep f g hfLip hgLip s (flowMap h hhLip ((k : ℝ) * Δt) x) -
              commStep f g hfLip hgLip s ((commStep f g hfLip hgLip s)^[k] x)‖ ≤
            Real.exp (C_lip * Δt) *
              (Real.exp ((k : ℝ) * C_lip * Δt) * ((k : ℝ) * C_step * Δt * s)) :=
          hst2.trans ((mul_le_mul_of_nonneg_right h1_le_exp (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left ih_err (Real.exp_pos _).le))
        have hexp_ge1 : C_step * Δt * s ≤
            Real.exp (((k + 1 : ℕ) : ℝ) * C_lip * Δt) * (C_step * Δt * s) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
        have h12 : ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x -
              commStep f g hfLip hgLip s ((commStep f g hfLip hgLip s)^[k] x)‖ ≤
            C_step * Δt * s + Real.exp (C_lip * Δt) *
              (Real.exp ((k : ℝ) * C_lip * Δt) * ((k : ℝ) * C_step * Δt * s)) := by
          linarith
        calc ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x -
                commStep f g hfLip hgLip s ((commStep f g hfLip hgLip s)^[k] x)‖
            ≤ C_step * Δt * s + Real.exp (C_lip * Δt) *
                (Real.exp ((k : ℝ) * C_lip * Δt) * ((k : ℝ) * C_step * Δt * s)) := h12
          _ ≤ Real.exp (((k + 1 : ℕ) : ℝ) * C_lip * Δt) * (C_step * Δt * s) +
                Real.exp (((k + 1 : ℕ) : ℝ) * C_lip * Δt) * ((k : ℝ) * C_step * Δt * s) := by
              rw [← mul_assoc, hexp_mul]; exact add_le_add hexp_ge1 le_rfl
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * C_lip * Δt) *
                (((k + 1 : ℕ) : ℝ) * C_step * Δt * s) := by
              simp only [Nat.cast_add, Nat.cast_one]; ring
      refine ⟨hstep_comb, ?_⟩
      have hk1Δt_le : ((k + 1 : ℕ) : ℝ) * Δt ≤ τ :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le).trans_eq
          (mul_div_cancel₀ τ hn_rpos.ne')
      have hyk1 := hstay_h (((k + 1 : ℕ) : ℝ) * Δt) ⟨by positivity, hk1Δt_le⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hyk1 ⊢
      have herr_half : ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x -
          (commStep f g hfLip hgLip s)^[k + 1] x‖ ≤ 1 / 2 :=
        ((hstep_comb.trans (hcb_bound (k + 1) hk)).trans hCb_s).trans
          ((min_le_left _ _).trans (min_le_right _ _))
      have htri_norm : ‖(commStep f g hfLip hgLip s)^[k + 1] x‖ ≤
          ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x‖ +
          ‖flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x -
            (commStep f g hfLip hgLip s)^[k + 1] x‖ := by
        rw [norm_sub_rev (flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x)]
        simpa using norm_add_le (flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x)
          ((commStep f g hfLip hgLip s)^[k + 1] x - flowMap h hhLip (((k + 1 : ℕ) : ℝ) * Δt) x)
      linarith
  exact (((hind k hk).1.trans (hcb_bound k hk)).trans hCb_s).trans (min_le_left _ _)


end Papers.arxiv_2312_12903
