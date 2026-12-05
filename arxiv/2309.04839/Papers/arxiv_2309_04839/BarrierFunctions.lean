module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Safe Control of
   Euler-Lagrange Systems with Limited Model Information", arXiv:2309.04839 (v1),
   https://arxiv.org/abs/2309.04839. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.ExtendedClassK
public import PaperLib.Optimization.Control.ControlBarrier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Zeroing Control Barrier Functions and Barrier Lyapunov Functions

Formalization of Section II-A (`arXiv:2309.04839v1`, lines 197–228):

1. **Zeroing CBFs and Lemma 1 (`IsZeroingCbf`, `cbfAdmissibleSet`,
   `lemma_zeroing_cbf_forward_invariant`, `lemma_zeroing_cbf_maximal_invariant`)**:
   relative-degree-1 zeroing CBFs for $\dot{x} = f(x) + g(x) u$ via an `EReal`-valued supremum,
   admissible sets $K(x)$, global forward invariance of `Dynamics.safeSet h`, and maximal-interval
   invariance on `[0, ∞)` or `[0, T_max)`.
2. **Barrier Lyapunov Functions and Definition 1 (`IsBarrierLyapunovFunction`,
   `isBarrierLyapunovFunction_ball_log`)**:
   positive-definite $C^1$ BLFs diverging at `frontier D` and bounded along global forward
   solutions, with concrete instantiation for $\frac{1}{2}\log\frac{L^2}{L^2 - \|x\|^2}$ on
   `Metric.ball 0 L` under $\dot{x} = -x$.
3. **Tee–Ge–Tay BLF Confinement Lemma (`blfInterval`, `blfOpenRegion`, `blfLyapunov`,
   `lemma_tee_blf`, `isBarrierLyapunovFunction_blfLyapunov`, `lemma_tee_blf_autonomous`)**:
   Lemma 2 (`\label{lemmablf}`, `\cite[Lemma 1]{tee2009barrier}`) in time-varying
   piecewise-differentiable form off a countable switching set and autonomous locally Lipschitz
   global existence/uniqueness form.

## Main declarations

* `IsZeroingCbf`, `cbfAdmissibleSet`, `lemma_zeroing_cbf_forward_invariant`,
  `lemma_zeroing_cbf_maximal_invariant`
* `IsBarrierLyapunovFunction`, `isBarrierLyapunovFunction_ball_log`
* `blfInterval`, `blfOpenRegion`, `blfLyapunov`, `lemma_tee_blf`,
  `isBarrierLyapunovFunction_blfLyapunov`, `lemma_tee_blf_autonomous`

## Source correspondence (`main.tex`, `arXiv:2309.04839v1`)

* Lines 201–210 (Section II-A.1, Lemma 1 `\cite[Corollary 7]{Xu2015ADHS}`):
  `IsZeroingCbf`, `cbfAdmissibleSet`, `lemma_zeroing_cbf_forward_invariant`,
  `lemma_zeroing_cbf_maximal_invariant`.
* Lines 215–219 (Definition 1 `\cite[Definition 2]{tee2009barrier}`):
  `IsBarrierLyapunovFunction`, `isBarrierLyapunovFunction_ball_log`.
* Lines 223–228 (Lemma 2 `\label{lemmablf}`, `\cite[Lemma 1]{tee2009barrier}`):
  `blfInterval`, `blfOpenRegion`, `blfLyapunov`, `lemma_tee_blf`,
  `isBarrierLyapunovFunction_blfLyapunov`, `lemma_tee_blf_autonomous`.

## Axioms

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_04839

/-! ### 1. Zeroing Control Barrier Functions and Lemma 1 -/

section ZeroingCbf

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `C^1` function `h : E → ℝ` is a (zeroing) control barrier function (CBF) of relative
degree `1` with rate `γ > 0` for `ẋ = f x + g x u` (`u ∈ U`) if
`sup_{u ∈ U} (L_f h(x) + L_g h(x) u + γ h(x)) ≥ 0` in `EReal` for every `x : E`. -/
def IsZeroingCbf (f : E → E) (g : E → F →L[ℝ] E) (h : E → ℝ) (γ : ℝ) (U : Set F) : Prop :=
  ContDiff ℝ 1 h ∧ 0 < γ ∧
    ∀ x : E, (0 : EReal) ≤
      ⨆ u ∈ U, ((Dynamics.lieDeriv f h x +
        Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x : ℝ) : EReal)

theorem isZeroingCbf_def (f : E → E) (g : E → F →L[ℝ] E) (h : E → ℝ) (γ : ℝ) (U : Set F) :
    IsZeroingCbf f g h γ U = (ContDiff ℝ 1 h ∧ 0 < γ ∧
      ∀ x : E, (0 : EReal) ≤
        ⨆ u ∈ U, ((Dynamics.lieDeriv f h x +
          Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x : ℝ) : EReal)) := by rfl

@[simp, grind =]
theorem isZeroingCbf_iff {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ} {γ : ℝ} {U : Set F} :
    IsZeroingCbf f g h γ U ↔ ContDiff ℝ 1 h ∧ 0 < γ ∧
      ∀ x : E, (0 : EReal) ≤
        ⨆ u ∈ U, ((Dynamics.lieDeriv f h x +
          Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x : ℝ) : EReal) := by rfl

namespace IsZeroingCbf

variable {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ} {γ : ℝ} {U : Set F}

theorem contDiff (hcbf : IsZeroingCbf f g h γ U) : ContDiff ℝ 1 h := hcbf.1
theorem differentiable (hcbf : IsZeroingCbf f g h γ U) : Differentiable ℝ h :=
  hcbf.1.differentiable one_ne_zero
theorem continuous (hcbf : IsZeroingCbf f g h γ U) : Continuous h :=
  hcbf.differentiable.continuous
theorem gamma_pos (hcbf : IsZeroingCbf f g h γ U) : 0 < γ := hcbf.2.1
theorem iSup_nonneg (hcbf : IsZeroingCbf f g h γ U) (x : E) :
    (0 : EReal) ≤ ⨆ u ∈ U, ((Dynamics.lieDeriv f h x +
      Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x : ℝ) : EReal) := hcbf.2.2 x

end IsZeroingCbf

/-- Admissible control set `K(x) = {u ∈ U | L_f h(x) + L_g h(x) u + γ h(x) ≥ 0}`. -/
def cbfAdmissibleSet (f : E → E) (g : E → F →L[ℝ] E) (h : E → ℝ) (γ : ℝ)
    (U : Set F) (x : E) : Set F :=
  {u ∈ U | 0 ≤ Dynamics.lieDeriv f h x + Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x}

theorem cbfAdmissibleSet_def (f : E → E) (g : E → F →L[ℝ] E) (h : E → ℝ) (γ : ℝ)
    (U : Set F) (x : E) :
    cbfAdmissibleSet f g h γ U x =
      {u ∈ U |
        0 ≤ Dynamics.lieDeriv f h x + Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x} := by rfl

@[simp, grind =]
theorem mem_cbfAdmissibleSet_iff {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ} {γ : ℝ}
    {U : Set F} {x : E} {u : F} :
    u ∈ cbfAdmissibleSet f g h γ U x ↔
      u ∈ U ∧
        0 ≤ Dynamics.lieDeriv f h x + Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x := by rfl

/-- Exact equivalence between `cbfAdmissibleSet` and `Dynamics.cbfCondition` with zero
disturbance bound and linear comparison rate `r ↦ γ * r`. -/
theorem mem_cbfAdmissibleSet_iff_cbfCondition {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ}
    {γ : ℝ} {U : Set F} {x : E} {u : F} :
    u ∈ cbfAdmissibleSet f g h γ U x ↔
      u ∈ U ∧ 0 ≤ Dynamics.cbfCondition (fun y v ↦ f y + g y v) h 0 (fun r ↦ γ * r) x u := by
  simp only [mem_cbfAdmissibleSet_iff, Dynamics.cbfCondition_apply, Dynamics.lieDeriv_def,
    mul_zero, sub_zero, map_add]

/-- Pointwise feasibility of `cbfAdmissibleSet` with `ContDiff ℝ 1 h` and `0 < γ` gives
`IsZeroingCbf`. -/
theorem isZeroingCbf_of_forall_mem_cbfAdmissibleSet {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ}
    {γ : ℝ} {U : Set F} (hh : ContDiff ℝ 1 h) (hγ : 0 < γ)
    (hex : ∀ x : E, ∃ u, u ∈ cbfAdmissibleSet f g h γ U x) : IsZeroingCbf f g h γ U := by
  refine ⟨hh, hγ, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := hex x
  rw [mem_cbfAdmissibleSet_iff] at hu
  have hle : (0 : EReal) ≤
      ((Dynamics.lieDeriv f h x + Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x : ℝ) :
        EReal) := EReal.coe_nonneg.mpr hu.2
  exact hle.trans (le_iSup₂ (f := fun v (_ : v ∈ U) ↦
    ((Dynamics.lieDeriv f h x + Dynamics.lieDeriv (fun y ↦ g y v) h x + γ * h x : ℝ) : EReal))
    u hu.1)

/-- Convexity of `cbfAdmissibleSet f g h γ U x` when `U` is convex. -/
theorem convex_cbfAdmissibleSet {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ} {γ : ℝ} {U : Set F}
    (hU : Convex ℝ U) (x : E) : Convex ℝ (cbfAdmissibleSet f g h γ U x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_cbfAdmissibleSet_iff] at hu₁ hu₂ ⊢
  refine ⟨hU hu₁.1 hu₂.1 ha hb hab, ?_⟩
  have hlin : Dynamics.lieDeriv (fun y ↦ g y (a • u₁ + b • u₂)) h x =
      a * Dynamics.lieDeriv (fun y ↦ g y u₁) h x +
        b * Dynamics.lieDeriv (fun y ↦ g y u₂) h x := by
    simp only [Dynamics.lieDeriv_def, map_add, map_smul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hu₁.2 ha
  have h2 := mul_le_mul_of_nonneg_left hu₂.2 hb
  have hid : a * (Dynamics.lieDeriv f h x + γ * h x) +
      b * (Dynamics.lieDeriv f h x + γ * h x) = Dynamics.lieDeriv f h x + γ * h x := by
    rw [← add_mul, hab, one_mul]
  rw [hlin]; linarith

/-- Closedness of `cbfAdmissibleSet f g h γ U x` when `U` is closed. -/
theorem isClosed_cbfAdmissibleSet {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ} {γ : ℝ} {U : Set F}
    (hU : IsClosed U) (x : E) : IsClosed (cbfAdmissibleSet f g h γ U x) := by
  let φ : F → ℝ := fun u ↦
    Dynamics.lieDeriv f h x + Dynamics.lieDeriv (fun y ↦ g y u) h x + γ * h x
  have hφ_cont : Continuous φ := by
    have hlin : Continuous (fun u : F ↦ (fderiv ℝ h x) (g x u)) :=
      (fderiv ℝ h x).continuous.comp (g x).continuous
    change Continuous (fun u : F ↦ (fderiv ℝ h x) (f x) + (fderiv ℝ h x) (g x u) + γ * h x)
    fun_prop
  have heq : cbfAdmissibleSet f g h γ U x = U ∩ φ ⁻¹' Ici 0 := by ext u; simp [cbfAdmissibleSet, φ]
  rw [heq]; exact hU.inter (isClosed_Ici.preimage hφ_cont)

private lemma locallyLipschitzOn_clm_apply {g : E → F →L[ℝ] E} {u : E → F}
    (hg : LocallyLipschitzOn univ g) (hu : LocallyLipschitzOn univ u) :
    LocallyLipschitzOn univ (fun x ↦ g x (u x)) := by
  intro x _
  obtain ⟨Kg, sg, hsg, hlip_g⟩ := hg (mem_univ x)
  obtain ⟨Ku, su, hsu, hlip_u⟩ := hu (mem_univ x)
  rw [nhdsWithin_univ] at hsg hsu
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (inter_mem hsg hsu)
  let Mg : ℝ := ‖g x‖ + (Kg : ℝ) * r
  let Mu : ℝ := ‖u x‖ + (Ku : ℝ) * r
  have hMg : 0 ≤ Mg := by positivity
  refine ⟨⟨(Kg : ℝ) * Mu + Mg * (Ku : ℝ), by positivity⟩, ball x r,
    nhdsWithin_univ (a := x) ▸ Metric.ball_mem_nhds x hr,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hxb : x ∈ ball x r := Metric.mem_ball_self hr
  have hgz : ‖g z‖ ≤ Mg := by
    have h1 : ‖g z - g x‖ ≤ (Kg : ℝ) * dist z x := by
      simpa [dist_eq_norm] using hlip_g.dist_le_mul z (hsub hz).1 x (hsub hxb).1
    linarith [norm_sub_norm_le (g z) (g x),
      mul_le_mul_of_nonneg_left (mem_ball.mp hz).le Kg.coe_nonneg]
  have huy : ‖u y‖ ≤ Mu := by
    have h1 : ‖u y - u x‖ ≤ (Ku : ℝ) * dist y x := by
      simpa [dist_eq_norm] using hlip_u.dist_le_mul y (hsub hy).2 x (hsub hxb).2
    linarith [norm_sub_norm_le (u y) (u x),
      mul_le_mul_of_nonneg_left (mem_ball.mp hy).le Ku.coe_nonneg]
  have hdg : ‖g y - g z‖ ≤ (Kg : ℝ) * dist y z := by
    simpa [dist_eq_norm] using hlip_g.dist_le_mul y (hsub hy).1 z (hsub hz).1
  have hdu : ‖u y - u z‖ ≤ (Ku : ℝ) * dist y z := by
    simpa [dist_eq_norm] using hlip_u.dist_le_mul y (hsub hy).2 z (hsub hz).2
  have hsplit : g y (u y) - g z (u z) = (g y - g z) (u y) + g z (u y - u z) := by simp [map_sub]
  rw [dist_eq_norm, hsplit]
  calc ‖(g y - g z) (u y) + g z (u y - u z)‖
      ≤ ‖g y - g z‖ * ‖u y‖ + ‖g z‖ * ‖u y - u z‖ :=
        (norm_add_le _ _).trans (add_le_add ((g y - g z).le_opNorm _) ((g z).le_opNorm _))
    _ ≤ ((Kg : ℝ) * dist y z) * Mu + Mg * ((Ku : ℝ) * dist y z) :=
        add_le_add (mul_le_mul hdg huy (norm_nonneg _) (by positivity))
          (mul_le_mul hgz hdu (norm_nonneg _) hMg)
    _ = ((Kg : ℝ) * Mu + Mg * (Ku : ℝ)) * dist y z := by ring

private lemma cbf_deriv_ineq {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ} {γ : ℝ}
    {U : Set F} {u : E → F} (hh_diff : Differentiable ℝ h)
    (hu : ∀ x, u x ∈ cbfAdmissibleSet f g h γ U x) {x : ℝ → E} {s : ℝ}
    (hs : HasDerivWithinAt x (f (x s) + g (x s) (u (x s))) (Ici s) s) :
    HasDerivWithinAt (fun τ ↦ h (x τ))
      (fderiv ℝ h (x s) (f (x s) + g (x s) (u (x s)))) (Ici s) s ∧
      -(γ * h (x s)) ≤ fderiv ℝ h (x s) (f (x s) + g (x s) (u (x s))) := by
  refine ⟨(hh_diff (x s)).hasFDerivAt.comp_hasDerivWithinAt s hs, ?_⟩
  have hus := (mem_cbfAdmissibleSet_iff.mp (hu (x s))).2
  rw [Dynamics.lieDeriv_def, Dynamics.lieDeriv_def] at hus
  rw [map_add]; linarith

/-- **Lemma 1 (`\cite[Corollary 7]{Xu2015ADHS}`, global forward invariance)**:
if `h` is `C^1`, `γ > 0`, and `u x ∈ cbfAdmissibleSet f g h γ U x` everywhere, then
`Dynamics.safeSet h` is forward invariant for `x ↦ f x + g x (u x)`. -/
theorem lemma_zeroing_cbf_forward_invariant {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ}
    {γ : ℝ} {U : Set F} {u : E → F} (hh : ContDiff ℝ 1 h) (hγ : 0 < γ)
    (hu : ∀ x, u x ∈ cbfAdmissibleSet f g h γ U x) :
    ODE.IsForwardInvariant (fun x ↦ f x + g x (u x)) (Dynamics.safeSet h) := by
  intro x₀ hx₀ x hx t ht
  rw [Dynamics.mem_safeSet_iff] at hx₀ ⊢
  have hh_diff : Differentiable ℝ h := hh.differentiable one_ne_zero
  exact ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf
    (ODE.isExtendedClassKInf_mul_left hγ) (hh_diff.continuous.comp_continuousOn hx.continuousOn)
    (by simp [Function.comp_apply, hx.apply_zero, hx₀])
    (fun s hs ↦ (cbf_deriv_ineq hh_diff hu (hx.hasDerivWithinAt_Ici hs)).1)
    (fun s hs ↦ (cbf_deriv_ineq hh_diff hu (hx.hasDerivWithinAt_Ici hs)).2) t ht

/-- **Lemma 1 (`\cite[Corollary 7]{Xu2015ADHS}`, maximal-interval invariance)**:
on a Banach space `E`, if `f`, `g`, `u` are locally Lipschitz on `univ`, `IsZeroingCbf f g h γ U`,
and `u x ∈ cbfAdmissibleSet f g h γ U x`, then from any `x₀ ∈ Dynamics.safeSet h`, either the
unique global forward solution on `[0, ∞)` or the unique maximal forward solution on `[0, T_max)`
remains inside `Dynamics.safeSet h`. -/
theorem lemma_zeroing_cbf_maximal_invariant [CompleteSpace E]
    {f : E → E} {g : E → F →L[ℝ] E} {h : E → ℝ} {γ : ℝ} {U : Set F} {u : E → F}
    (hf : LocallyLipschitzOn univ f) (hg : LocallyLipschitzOn univ g)
    (hu_lip : LocallyLipschitzOn univ u)
    (hcbf : IsZeroingCbf f g h γ U) (hu : ∀ x, u x ∈ cbfAdmissibleSet f g h γ U x)
    {x₀ : E} (hx₀ : x₀ ∈ Dynamics.safeSet h) :
    (∃ x : ℝ → E, ODE.IsGlobalForwardODESol (fun z ↦ f z + g z (u z)) univ x₀ x ∧
      (∀ y : ℝ → E, ODE.IsGlobalForwardODESol (fun z ↦ f z + g z (u z)) univ x₀ y →
        EqOn y x (Ici 0)) ∧
      ∀ t ∈ Ici (0 : ℝ), x t ∈ Dynamics.safeSet h) ∨
    (∃ T_max > (0 : ℝ), ∃ x : ℝ → E,
      ODE.forwardExistenceSet (fun z ↦ f z + g z (u z)) univ x₀ = Ico 0 T_max ∧
      ODE.IsForwardODESolIco (fun z ↦ f z + g z (u z)) univ x₀ T_max x ∧
      (∀ y : ℝ → E, ODE.IsForwardODESolIco (fun z ↦ f z + g z (u z)) univ x₀ T_max y →
        EqOn y x (Ico 0 T_max)) ∧
      (∀ K : Set E, IsCompact K → ∃ t₀ ∈ Ico 0 T_max, ∀ t ∈ Ico t₀ T_max, x t ∉ K) ∧
      ∀ t ∈ Ico 0 T_max, x t ∈ Dynamics.safeSet h) := by
  have hvel_lip : LocallyLipschitzOn univ (fun z ↦ f z + g z (u z)) := fun z hz ↦ by
    obtain ⟨Kf, sf, hsf, hlip_f⟩ := hf hz
    obtain ⟨Kg, sg, hsg, hlip_g⟩ := (locallyLipschitzOn_clm_apply hg hu_lip) hz
    exact ⟨Kf + Kg, sf ∩ sg, inter_mem hsf hsg,
      (hlip_f.mono inter_subset_left).add (hlip_g.mono inter_subset_right)⟩
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hvel_lip (mem_univ x₀) with
    ⟨x, hx, huniq⟩ | ⟨T_max, hT, x, hset, hx, huniq, hexit⟩
  · exact Or.inl ⟨x, hx, huniq, fun t ht ↦
      lemma_zeroing_cbf_forward_invariant hcbf.contDiff hcbf.gamma_pos hu x₀ hx₀ x hx t ht⟩
  · refine Or.inr ⟨T_max, hT, x, hset, hx, huniq, fun K hK ↦ hexit K hK (subset_univ K), ?_⟩
    intro t ht
    rw [Dynamics.mem_safeSet_iff]
    exact ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf_Ico
      (ODE.isExtendedClassKInf_mul_left hcbf.gamma_pos)
      (hcbf.continuous.comp_continuousOn hx.continuousOn)
      (by simpa [Function.comp_apply, hx.apply_zero] using hx₀)
      (fun s hs ↦ (cbf_deriv_ineq hcbf.differentiable hu (hx.hasDerivWithinAt_Ici hs)).1)
      (fun s hs ↦ (cbf_deriv_ineq hcbf.differentiable hu (hx.hasDerivWithinAt_Ici hs)).2) t ht

end ZeroingCbf

/-! ### 2. Barrier Lyapunov Functions and Definition 1 -/

section BarrierLyapunovDef

/-- **Definition 1 (`\cite[Definition 2]{tee2009barrier}`)**:
a scalar function `V : E → ℝ` is a barrier Lyapunov function (BLF) for `ẋ = f x` on `D : Set E`
if `D` is open and contains `0`, `V` is continuous, positive definite, and `C^1` on `D`,
`V x → +∞` as `x → frontier D` within `D`, and every global forward solution in `D` stays
bounded in `V` by a positive constant `b > 0`. -/
def IsBarrierLyapunovFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (V : E → ℝ) (D : Set E) : Prop :=
  IsOpen D ∧ 0 ∈ D ∧ ContinuousOn V D ∧
    (V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
    ContDiffOn ℝ 1 V D ∧
    (∀ x₀ ∈ frontier D, Tendsto V (𝓝[D] x₀) atTop) ∧
    (∀ x₀ ∈ D, ∀ x, ODE.IsGlobalForwardODESol f D x₀ x →
      ∃ b > (0 : ℝ), ∀ t, 0 < t → V (x t) ≤ b)

theorem isBarrierLyapunovFunction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (V : E → ℝ) (D : Set E) :
    IsBarrierLyapunovFunction f V D =
      (IsOpen D ∧ 0 ∈ D ∧ ContinuousOn V D ∧
        (V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
        ContDiffOn ℝ 1 V D ∧
        (∀ x₀ ∈ frontier D, Tendsto V (𝓝[D] x₀) atTop) ∧
        (∀ x₀ ∈ D, ∀ x, ODE.IsGlobalForwardODESol f D x₀ x →
          ∃ b > (0 : ℝ), ∀ t, 0 < t → V (x t) ≤ b)) := by rfl

@[simp, grind =]
theorem isBarrierLyapunovFunction_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} {D : Set E} :
    IsBarrierLyapunovFunction f V D ↔
      IsOpen D ∧ 0 ∈ D ∧ ContinuousOn V D ∧
        (V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
        ContDiffOn ℝ 1 V D ∧
        (∀ x₀ ∈ frontier D, Tendsto V (𝓝[D] x₀) atTop) ∧
        (∀ x₀ ∈ D, ∀ x, ODE.IsGlobalForwardODESol f D x₀ x →
          ∃ b > (0 : ℝ), ∀ t, 0 < t → V (x t) ≤ b) := by rfl

namespace IsBarrierLyapunovFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {V : E → ℝ} {D : Set E}

theorem isOpen (hV : IsBarrierLyapunovFunction f V D) : IsOpen D := hV.1
theorem zero_mem (hV : IsBarrierLyapunovFunction f V D) : (0 : E) ∈ D := hV.2.1
theorem continuousOn (hV : IsBarrierLyapunovFunction f V D) : ContinuousOn V D := hV.2.2.1
theorem contDiffOn (hV : IsBarrierLyapunovFunction f V D) : ContDiffOn ℝ 1 V D := hV.2.2.2.2.1

end IsBarrierLyapunovFunction

/-- Non-degenerate instantiation of `IsBarrierLyapunovFunction` on `D = Metric.ball 0 L` (`L > 0`)
for `V x = (1 / 2) * Real.log (L ^ 2 / (L ^ 2 - ‖x‖ ^ 2))` under `f x = -x`. -/
theorem isBarrierLyapunovFunction_ball_log {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 < L) :
    IsBarrierLyapunovFunction (fun x : E ↦ -x)
      (fun x : E ↦ (1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖x‖ ^ 2)))
      (Metric.ball (0 : E) L) := by
  let D : Set E := Metric.ball (0 : E) L
  let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖x‖ ^ 2))
  have hden_pos : ∀ {x : E}, x ∈ D → 0 < L ^ 2 - ‖x‖ ^ 2 := fun {x} hx ↦ by
    have hnx : ‖x‖ < L := mem_ball_zero_iff.mp hx; nlinarith [norm_nonneg x]
  have hratio_pos : ∀ {x : E}, x ∈ D → 0 < L ^ 2 / (L ^ 2 - ‖x‖ ^ 2) := fun hx ↦
    div_pos (sq_pos_of_pos hL) (hden_pos hx)
  have hV_cd : ContDiffOn ℝ 1 V D := by
    have hnorm_sq : ContDiff ℝ 1 (fun x : E ↦ ‖x‖ ^ 2) := by
      convert (contDiff_id : ContDiff ℝ 1 (id : E → E)).inner ℝ contDiff_id using 1
      ext x; simp
    have hden_cd : ContDiffOn ℝ 1 (fun x : E ↦ L ^ 2 - ‖x‖ ^ 2) D :=
      (contDiff_const.sub hnorm_sq).contDiffOn
    have hratio_cd : ContDiffOn ℝ 1 (fun x : E ↦ L ^ 2 / (L ^ 2 - ‖x‖ ^ 2)) D :=
      contDiffOn_const.div hden_cd (fun _ hx ↦ (hden_pos hx).ne')
    exact contDiffOn_const.mul (hratio_cd.log (fun _ hx ↦ (hratio_pos hx).ne'))
  have hV_nonneg : ∀ {x : E}, x ∈ D → 0 ≤ V x := fun {x} hx ↦
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (hden_pos hx)).mpr
      (by nlinarith [sq_nonneg ‖x‖])))
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hL, hV_cd.continuousOn, ⟨?_, ?_⟩, hV_cd,
    ?_, ?_⟩
  · dsimp [V]; simp [div_self (sq_pos_of_pos hL).ne']
  · intro x hxD hne
    have hgt : 1 < L ^ 2 / (L ^ 2 - ‖x‖ ^ 2) :=
      (one_lt_div (hden_pos hxD)).mpr (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne)])
    exact mul_pos (by norm_num) (Real.log_pos hgt)
  · intro x₀ hx₀
    have hx₀_norm : ‖x₀‖ = L := mem_sphere_zero_iff_norm.mp (Metric.frontier_ball_subset_sphere hx₀)
    have htend_den : Tendsto (fun x : E ↦ L ^ 2 - ‖x‖ ^ 2) (𝓝[D] x₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ mem_Ioi.mpr (hden_pos hx)⟩
      have hcont : Continuous (fun x : E ↦ L ^ 2 - ‖x‖ ^ 2) :=
        continuous_const.sub (continuous_norm.pow 2)
      simpa [hx₀_norm] using
        (hcont.continuousAt (x := x₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := D))
    have htend_ratio : Tendsto (fun x : E ↦ L ^ 2 / (L ^ 2 - ‖x‖ ^ 2)) (𝓝[D] x₀) atTop := by
      simpa only [div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_nhdsGT_zero.comp htend_den).const_mul_atTop (sq_pos_of_pos hL)
    exact (Real.tendsto_log_atTop.comp htend_ratio).const_mul_atTop (by norm_num)
  · intro x₀ hx₀ x hx
    refine ⟨V x₀ + 1, add_pos_of_nonneg_of_pos (hV_nonneg hx₀) zero_lt_one, fun t ht ↦ ?_⟩
    have hcont_sq : ContinuousOn (fun s ↦ ‖x s‖ ^ 2) (Ici 0) :=
      (continuous_norm.pow 2).comp_continuousOn hx.continuousOn
    have hd_sq : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2) (-(2 * ‖x s‖ ^ 2)) (Ici s) s := fun s hs ↦ by
      have hsq := ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs)
      have heq : 2 * inner ℝ (x s) (-x s) = -(2 * ‖x s‖ ^ 2) := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq]; ring
      rwa [heq] at hsq
    have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2) hcont_sq hd_sq
      (fun _ _ ↦ by linarith) ht.le
    have hnorm_le : ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2 := by
      rw [hx.apply_zero] at hdec
      exact hdec.trans (mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith)))
    have hlog_le : Real.log (L ^ 2 / (L ^ 2 - ‖x t‖ ^ 2)) ≤
        Real.log (L ^ 2 / (L ^ 2 - ‖x₀‖ ^ 2)) :=
      Real.log_le_log (hratio_pos (hx.mem_domain ht.le))
        (div_le_div_of_nonneg_left (sq_nonneg L) (hden_pos hx₀) (by linarith))
    dsimp [V]; linarith

end BarrierLyapunovDef

/-! ### 3. Tee–Ge–Tay Barrier Lyapunov Stability (Lemma 2) -/

section TeeBlf

/-- Open barrier interval `Z₁ = (-ka₁, kb₁) ⊆ ℝ`. -/
def blfInterval (ka₁ kb₁ : ℝ) : Set ℝ := Ioo (-ka₁) kb₁

theorem blfInterval_def (ka₁ kb₁ : ℝ) : blfInterval ka₁ kb₁ = Ioo (-ka₁) kb₁ := by rfl

@[simp, grind =]
theorem mem_blfInterval_iff {ka₁ kb₁ z₁ : ℝ} :
    z₁ ∈ blfInterval ka₁ kb₁ ↔ -ka₁ < z₁ ∧ z₁ < kb₁ := by rfl

theorem isOpen_blfInterval {ka₁ kb₁ : ℝ} : IsOpen (blfInterval ka₁ kb₁) := isOpen_Ioo

theorem zero_mem_blfInterval {ka₁ kb₁ : ℝ} (hka : 0 < ka₁) (hkb : 0 < kb₁) :
    (0 : ℝ) ∈ blfInterval ka₁ kb₁ := ⟨neg_lt_zero.mpr hka, hkb⟩

/-- Product open region `N = E ×ˢ (-ka₁, kb₁) ⊆ E × ℝ`. -/
def blfOpenRegion (E : Type*) (ka₁ kb₁ : ℝ) : Set (E × ℝ) := univ ×ˢ blfInterval ka₁ kb₁

theorem blfOpenRegion_def (E : Type*) (ka₁ kb₁ : ℝ) :
    blfOpenRegion E ka₁ kb₁ = univ ×ˢ blfInterval ka₁ kb₁ := by rfl

@[simp, grind =]
theorem mem_blfOpenRegion_iff {E : Type*} {ka₁ kb₁ : ℝ} {η : E × ℝ} :
    η ∈ blfOpenRegion E ka₁ kb₁ ↔ -ka₁ < η.2 ∧ η.2 < kb₁ := by simp [blfOpenRegion]

theorem isOpen_blfOpenRegion (E : Type*) [TopologicalSpace E] {ka₁ kb₁ : ℝ} :
    IsOpen (blfOpenRegion E ka₁ kb₁) := isOpen_univ.prod isOpen_blfInterval

theorem zero_mem_blfOpenRegion {E : Type*} [Zero E] {ka₁ kb₁ : ℝ}
    (hka : 0 < ka₁) (hkb : 0 < kb₁) : (0 : E × ℝ) ∈ blfOpenRegion E ka₁ kb₁ :=
  ⟨mem_univ 0, zero_mem_blfInterval hka hkb⟩

/-- Composite barrier Lyapunov function `V(w, z₁) = V₁(z₁) + U(w)`. -/
def blfLyapunov {E : Type*} (U : E → ℝ) (V₁ : ℝ → ℝ) (η : E × ℝ) : ℝ := V₁ η.2 + U η.1

theorem blfLyapunov_def {E : Type*} (U : E → ℝ) (V₁ : ℝ → ℝ) :
    blfLyapunov U V₁ = fun η ↦ V₁ η.2 + U η.1 := by rfl

@[simp, grind =]
theorem blfLyapunov_apply {E : Type*} (U : E → ℝ) (V₁ : ℝ → ℝ) (η : E × ℝ) :
    blfLyapunov U V₁ η = V₁ η.2 + U η.1 := by rfl

/-- Fréchet differentiability of `blfLyapunov U V₁` at every point of `blfOpenRegion E ka₁ kb₁`. -/
theorem hasFDerivAt_blfLyapunov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ka₁ kb₁ : ℝ} {U : E → ℝ} {V₁ : ℝ → ℝ}
    (hU : ContDiff ℝ 1 U) (hV₁ : ContDiffOn ℝ 1 V₁ (blfInterval ka₁ kb₁))
    {η : E × ℝ} (hη : η ∈ blfOpenRegion E ka₁ kb₁) :
    HasFDerivAt (blfLyapunov U V₁)
      ((fderiv ℝ V₁ η.2).comp (ContinuousLinearMap.snd ℝ E ℝ) +
        (fderiv ℝ U η.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) η := by
  have hV₁_diff : DifferentiableAt ℝ V₁ η.2 :=
    (hV₁.differentiableOn one_ne_zero).differentiableAt
      (isOpen_blfInterval.mem_nhds (mem_blfOpenRegion_iff.mp hη))
  have hd1 := hV₁_diff.hasFDerivAt.comp η (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
  have hd2 := (hU.differentiable one_ne_zero η.1).hasFDerivAt.comp η
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  change HasFDerivAt (V₁ ∘ Prod.snd + U ∘ Prod.fst) _ η
  exact hd1.add hd2

/-- Componentwise evaluation of `fderiv ℝ (blfLyapunov U V₁) η v`. -/
theorem fderiv_blfLyapunov_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ka₁ kb₁ : ℝ} {U : E → ℝ} {V₁ : ℝ → ℝ}
    (hU : ContDiff ℝ 1 U) (hV₁ : ContDiffOn ℝ 1 V₁ (blfInterval ka₁ kb₁))
    {η : E × ℝ} (hη : η ∈ blfOpenRegion E ka₁ kb₁) (v : E × ℝ) :
    fderiv ℝ (blfLyapunov U V₁) η v = fderiv ℝ V₁ η.2 v.2 + fderiv ℝ U η.1 v.1 := by
  rw [(hasFDerivAt_blfLyapunov hU hV₁ hη).fderiv]; simp

/-- **Lemma 2 (`\label{lemmablf}`, `\cite[Lemma 1]{tee2009barrier}`, time-varying
piecewise-differentiable form)**:
along a continuous trajectory `η = (w, z₁)` solving `η'(t) = h t (η t)` outside a countable
switching set `S` on `[0, ∞)` with `z₁ 0 ∈ (-ka₁, kb₁)` and `V̇ ≤ 0` off `S`, `z₁ t` remains
in `(-ka₁, kb₁)` for all `t ≥ 0` with `U (w t) ≤ V₁ (z₁ 0) + U (w 0)` and
`γ₁ ‖w t‖ ≤ V₁ (z₁ 0) + γ₂ ‖w 0‖`, and `blfLyapunov U V₁` vanishes at `(0, 0)` on the open
origin-containing region `blfOpenRegion E ka₁ kb₁`. -/
theorem lemma_tee_blf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ka₁ kb₁ : ℝ} (hka : 0 < ka₁) (hkb : 0 < kb₁)
    {h : ℝ → E × ℝ → E × ℝ}
    {U : E → ℝ} {V₁ : ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hU_diff : ContDiff ℝ 1 U)
    (hV₁_diff : ContDiffOn ℝ 1 V₁ (blfInterval ka₁ kb₁))
    (hV₁_posdef : V₁ 0 = 0 ∧ ∀ z₁ ∈ blfInterval ka₁ kb₁, z₁ ≠ 0 → 0 < V₁ z₁)
    (hV₁_left : Tendsto V₁ (𝓝[>] (-ka₁)) atTop)
    (hV₁_right : Tendsto V₁ (𝓝[<] kb₁) atTop)
    (hγ₁ : ODE.IsClassKInf γ₁) (hγ₂ : ODE.IsClassKInf γ₂)
    (hU_bound : ∀ w : E, γ₁ ‖w‖ ≤ U w ∧ U w ≤ γ₂ ‖w‖)
    {w : ℝ → E} {z₁ : ℝ → ℝ} {S : Set ℝ}
    (hw_cont : ContinuousOn w (Ici 0))
    (hz₁_cont : ContinuousOn z₁ (Ici 0))
    (hS : S.Countable)
    (hsol : ∀ t ∈ Ici (0 : ℝ) \ S, (w t, z₁ t) ∈ blfOpenRegion E ka₁ kb₁ →
      HasDerivWithinAt (fun s ↦ (w s, z₁ s)) (h t (w t, z₁ t)) (Ici t) t)
    (hz₀ : z₁ 0 ∈ blfInterval ka₁ kb₁)
    (hdiss : ∀ t ∈ Ici (0 : ℝ) \ S, (w t, z₁ t) ∈ blfOpenRegion E ka₁ kb₁ →
      fderiv ℝ (blfLyapunov U V₁) (w t, z₁ t) (h t (w t, z₁ t)) ≤ 0) :
    (∀ t, 0 ≤ t →
      z₁ t ∈ blfInterval ka₁ kb₁ ∧
        blfLyapunov U V₁ (w t, z₁ t) ≤ blfLyapunov U V₁ (w 0, z₁ 0) ∧
        U (w t) ≤ blfLyapunov U V₁ (w 0, z₁ 0) ∧
        γ₁ ‖w t‖ ≤ V₁ (z₁ 0) + γ₂ ‖w 0‖) ∧
      (0 : E × ℝ) ∈ blfOpenRegion E ka₁ kb₁ ∧ blfLyapunov U V₁ (0, 0) = 0 := by
  let η : ℝ → E × ℝ := fun t ↦ (w t, z₁ t)
  let V : E × ℝ → ℝ := blfLyapunov U V₁
  have hV₁_nonneg : ∀ z ∈ blfInterval ka₁ kb₁, 0 ≤ V₁ z := fun z hz ↦
    (eq_or_ne z 0).elim (fun h0 ↦ h0 ▸ hV₁_posdef.1.ge) (fun hne ↦ (hV₁_posdef.2 z hz hne).le)
  have hU_nonneg : ∀ y : E, 0 ≤ U y := fun y ↦
    (hγ₁.isClassK.nonneg (norm_nonneg y)).trans (hU_bound y).1
  have hantitone : ∀ {s : Set ℝ}, Convex ℝ s → s ⊆ Ici 0 →
      (∀ t ∈ s, z₁ t ∈ blfInterval ka₁ kb₁) → AntitoneOn (V ∘ η) s := by
    intro s hs_conv hs_sub hs_mem
    have hV_cont : ContinuousOn (V ∘ η) s :=
      (hV₁_diff.continuousOn.comp (hz₁_cont.mono hs_sub) fun t ht ↦ hs_mem t ht).add
        ((hU_diff.differentiable one_ne_zero).continuous.comp_continuousOn (hw_cont.mono hs_sub))
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable hs_conv hV_cont hS fun t ht ↦ ?_
    have hη_mem : η t ∈ blfOpenRegion E ka₁ kb₁ := mem_blfOpenRegion_iff.mpr (hs_mem t ht.1)
    have hts : t ∈ Ici (0 : ℝ) \ S := ⟨hs_sub ht.1, ht.2⟩
    have hV_der := hasFDerivAt_blfLyapunov hU_diff hV₁_diff hη_mem
    have hV_fd := (hV_der.fderiv ▸ hV_der).comp_hasDerivWithinAt t (hsol t hts hη_mem)
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hV_fd.mono Ioi_subset_Ici_self)).2,
      EReal.coe_nonpos]
    exact hdiss t hts hη_mem
  have hz₁_mem : ∀ t, 0 ≤ t → z₁ t ∈ blfInterval ka₁ kb₁ := by
    intro t ht; by_contra hnot
    let K : Set ℝ := Icc 0 t ∩ z₁ ⁻¹' (blfInterval ka₁ kb₁)ᶜ
    have hK_closed : IsClosed K :=
      (hz₁_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        isOpen_blfInterval.isClosed_compl
    let T : ℝ := sInf K
    have hT_mem : T ∈ K := hK_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ hT_mem.2 (h0 ▸ hz₀)
    have hIco_mem : ∀ s ∈ Ico 0 T, z₁ s ∈ blfInterval ka₁ kb₁ := fun s hs ↦ by
      by_contra hnot_s
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hT_mem.1.2⟩, hnot_s⟩)
    have hanti_Ico := hantitone (convex_Ico 0 T) Ico_subset_Ici_self hIco_mem
    have hV₁_le : ∀ s ∈ Ico 0 T, V₁ (z₁ s) ≤ V (η 0) := fun s hs ↦ by
      have hmono := hanti_Ico ⟨le_rfl, hT_pos⟩ hs hs.1
      have hU0 := hU_nonneg (w s)
      dsimp [V, η, blfLyapunov] at hmono ⊢; linarith
    have hz₁_lim : Tendsto z₁ (𝓝[<] T) (𝓝 (z₁ T)) := by
      have hcontT := (hz₁_cont T hT_mem.1.1).mono (fun _ hs ↦ hs.1 : Ico 0 T ⊆ Ici 0)
      rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT hT_pos] at hcontT
    have hT_ge : -ka₁ ≤ z₁ T := ge_of_tendsto hz₁_lim <|
      Filter.mem_of_superset (Ico_mem_nhdsLT hT_pos) fun s hs ↦ (hIco_mem s hs).1.le
    have hT_le : z₁ T ≤ kb₁ := le_of_tendsto hz₁_lim <|
      Filter.mem_of_superset (Ico_mem_nhdsLT hT_pos) fun s hs ↦ (hIco_mem s hs).2.le
    have hT_bdry : z₁ T = -ka₁ ∨ z₁ T = kb₁ := by
      have hnot_mem : ¬ (-ka₁ < z₁ T ∧ z₁ T < kb₁) := hT_mem.2
      rw [not_and_or, not_lt, not_lt] at hnot_mem
      exact hnot_mem.elim (fun h ↦ Or.inl (le_antisymm h hT_ge))
        (fun h ↦ Or.inr (le_antisymm hT_le h))
    have hV₁_top : Tendsto (V₁ ∘ z₁) (𝓝[<] T) atTop := by
      rcases hT_bdry with hleft | hright
      · exact hV₁_left.comp (tendsto_nhdsWithin_iff.mpr ⟨hleft ▸ hz₁_lim,
          Filter.mem_of_superset (Ico_mem_nhdsLT hT_pos) fun s hs ↦ (hIco_mem s hs).1⟩)
      · exact hV₁_right.comp (tendsto_nhdsWithin_iff.mpr ⟨hright ▸ hz₁_lim,
          Filter.mem_of_superset (Ico_mem_nhdsLT hT_pos) fun s hs ↦ (hIco_mem s hs).2⟩)
    have hev_le : ∀ᶠ s in 𝓝[<] T, V₁ (z₁ s) ≤ V (η 0) :=
      Filter.eventually_of_mem (Ico_mem_nhdsLT hT_pos) hV₁_le
    obtain ⟨s, hs1, hs2⟩ := ((hV₁_top.eventually_ge_atTop (V (η 0) + 1)).and hev_le).exists
    change V (η 0) + 1 ≤ V₁ (z₁ s) at hs1
    linarith
  have hanti_Ici := hantitone (convex_Ici 0) Subset.rfl hz₁_mem
  refine ⟨fun t ht ↦ ?_, zero_mem_blfOpenRegion hka hkb, ?_⟩
  · have hV_le : V (η t) ≤ V (η 0) := hanti_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hU_le : U (w t) ≤ V (η 0) := by
      have h0 := hV₁_nonneg (z₁ t) (hz₁_mem t ht)
      dsimp [V, η, blfLyapunov] at hV_le ⊢; linarith
    have h1 := (hU_bound (w t)).1
    have h2 := (hU_bound (w 0)).2
    dsimp [V, η, blfLyapunov] at hV_le hU_le ⊢
    exact ⟨hz₁_mem t ht, hV_le, hU_le, by linarith⟩
  · have hU0 : U 0 = 0 := by
      have h1 := (hU_bound 0).1; have h2 := (hU_bound 0).2
      rw [norm_zero, hγ₁.isClassK.map_zero] at h1
      rw [norm_zero, hγ₂.isClassK.map_zero] at h2
      linarith
    simp [blfLyapunov_apply, hV₁_posdef.1, hU0]

/-- In the autonomous setting, `blfLyapunov U V₁` satisfies Definition 1
(`IsBarrierLyapunovFunction`) on `blfOpenRegion E ka₁ kb₁`. -/
theorem isBarrierLyapunovFunction_blfLyapunov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ka₁ kb₁ : ℝ} (hka : 0 < ka₁) (hkb : 0 < kb₁)
    {h : E × ℝ → E × ℝ} {U : E → ℝ} {V₁ : ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hU_diff : ContDiff ℝ 1 U)
    (hV₁_diff : ContDiffOn ℝ 1 V₁ (blfInterval ka₁ kb₁))
    (hV₁_posdef : V₁ 0 = 0 ∧ ∀ z₁ ∈ blfInterval ka₁ kb₁, z₁ ≠ 0 → 0 < V₁ z₁)
    (hV₁_left : Tendsto V₁ (𝓝[>] (-ka₁)) atTop)
    (hV₁_right : Tendsto V₁ (𝓝[<] kb₁) atTop)
    (hγ₁ : ODE.IsClassKInf γ₁) (hγ₂ : ODE.IsClassKInf γ₂)
    (hU_bound : ∀ w : E, γ₁ ‖w‖ ≤ U w ∧ U w ≤ γ₂ ‖w‖)
    (hdiss : ∀ η ∈ blfOpenRegion E ka₁ kb₁, fderiv ℝ (blfLyapunov U V₁) η (h η) ≤ 0) :
    IsBarrierLyapunovFunction h (blfLyapunov U V₁) (blfOpenRegion E ka₁ kb₁) := by
  have hV₁_nonneg : ∀ z ∈ blfInterval ka₁ kb₁, 0 ≤ V₁ z := fun z hz ↦
    (eq_or_ne z 0).elim (fun h0 ↦ h0 ▸ hV₁_posdef.1.ge) (fun hne ↦ (hV₁_posdef.2 z hz hne).le)
  have hU_nonneg : ∀ w : E, 0 ≤ U w := fun w ↦
    (hγ₁.isClassK.nonneg (norm_nonneg w)).trans (hU_bound w).1
  have hU0 : U 0 = 0 := by
    have h1 := (hU_bound 0).1; have h2 := (hU_bound 0).2
    rw [norm_zero, hγ₁.isClassK.map_zero] at h1
    rw [norm_zero, hγ₂.isClassK.map_zero] at h2
    linarith
  have hV_cd : ContDiffOn ℝ 1 (blfLyapunov U V₁) (blfOpenRegion E ka₁ kb₁) := by
    have h1 : ContDiffOn ℝ 1 (fun η : E × ℝ ↦ V₁ η.2) (blfOpenRegion E ka₁ kb₁) :=
      hV₁_diff.comp (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contDiffOn
        (fun _ hη ↦ (mem_blfOpenRegion_iff.mp hη))
    have h2 : ContDiffOn ℝ 1 (fun η : E × ℝ ↦ U η.1) (blfOpenRegion E ka₁ kb₁) :=
      (hU_diff.comp (ContinuousLinearMap.fst ℝ E ℝ).contDiff).contDiffOn
    exact h1.add h2
  refine ⟨isOpen_blfOpenRegion E, zero_mem_blfOpenRegion hka hkb, hV_cd.continuousOn,
    ⟨by simp [blfLyapunov_apply, hV₁_posdef.1, hU0], ?_⟩, hV_cd, ?_, ?_⟩
  · rintro ⟨w, z⟩ hmem hne
    have hne' : w ≠ 0 ∨ z ≠ 0 := by
      by_contra hnot; rw [not_or, not_ne_iff, not_ne_iff] at hnot
      exact hne (Prod.ext hnot.1 hnot.2)
    have hnz := mem_blfOpenRegion_iff.mp hmem
    rcases hne' with hw | hz
    · have hw_pos : 0 < U w := (hγ₁.isClassK.pos (norm_pos_iff.mpr hw)).trans_le (hU_bound w).1
      linarith [hV₁_nonneg z hnz, blfLyapunov_apply U V₁ (w, z)]
    · linarith [hV₁_posdef.2 z hnz hz, hU_nonneg w, blfLyapunov_apply U V₁ (w, z)]
  · intro η₀ hη₀
    have hcl : η₀ ∈ closure (blfOpenRegion E ka₁ kb₁) := hη₀.1
    have hint : η₀ ∉ interior (blfOpenRegion E ka₁ kb₁) := hη₀.2
    rw [(isOpen_blfOpenRegion E).interior_eq] at hint
    have hcl2 : η₀.2 ∈ Icc (-ka₁) kb₁ := by
      have hsub : closure (blfOpenRegion E ka₁ kb₁) ⊆ univ ×ˢ Icc (-ka₁) kb₁ := by
        rw [blfOpenRegion_def, closure_prod_eq, closure_univ]
        exact prod_mono_right (isClosed_Icc.closure_subset_iff.mpr Ioo_subset_Icc_self)
      exact (hsub hcl).2
    have hbdry : η₀.2 = -ka₁ ∨ η₀.2 = kb₁ := by
      have hnot : ¬ (-ka₁ < η₀.2 ∧ η₀.2 < kb₁) := fun hmem ↦
        hint (mem_blfOpenRegion_iff.mpr hmem)
      rw [not_and_or, not_lt, not_lt] at hnot
      exact hnot.elim (fun h ↦ Or.inl (le_antisymm h hcl2.1))
        (fun h ↦ Or.inr (le_antisymm hcl2.2 h))
    have hsnd_lim : Tendsto (Prod.snd : E × ℝ → ℝ) (𝓝[blfOpenRegion E ka₁ kb₁] η₀) (𝓝 η₀.2) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hV₁_top : Tendsto (fun η : E × ℝ ↦ V₁ η.2) (𝓝[blfOpenRegion E ka₁ kb₁] η₀) atTop := by
      rcases hbdry with hleft | hright
      · exact hV₁_left.comp (tendsto_nhdsWithin_iff.mpr ⟨hleft ▸ hsnd_lim,
          Filter.eventually_of_mem self_mem_nhdsWithin fun η hη ↦ (mem_blfOpenRegion_iff.mp hη).1⟩)
      · exact hV₁_right.comp (tendsto_nhdsWithin_iff.mpr ⟨hright ▸ hsnd_lim,
          Filter.eventually_of_mem self_mem_nhdsWithin fun η hη ↦ (mem_blfOpenRegion_iff.mp hη).2⟩)
    exact tendsto_atTop_mono (fun η ↦ by
      simp only [blfLyapunov_apply]; linarith [hU_nonneg η.1]) hV₁_top
  · intro η₀ hη₀ η hη
    have hblf := (lemma_tee_blf hka hkb hU_diff hV₁_diff hV₁_posdef hV₁_left hV₁_right hγ₁ hγ₂
      hU_bound (w := fun t ↦ (η t).1) (z₁ := fun t ↦ (η t).2)
      (continuous_fst.comp_continuousOn hη.continuousOn)
      (continuous_snd.comp_continuousOn hη.continuousOn) countable_empty
      (fun t ht _ ↦ hη.hasDerivWithinAt_Ici ht.1) (mem_blfOpenRegion_iff.mp (hη.apply_zero ▸ hη₀))
      (fun t _ hmem ↦ hdiss (η t) hmem)).1
    have hV₀_nonneg : 0 ≤ blfLyapunov U V₁ η₀ := by
      rw [blfLyapunov_apply]
      exact add_nonneg (hV₁_nonneg η₀.2 (mem_blfOpenRegion_iff.mp hη₀)) (hU_nonneg η₀.1)
    refine ⟨blfLyapunov U V₁ η₀ + 1, add_pos_of_nonneg_of_pos hV₀_nonneg zero_lt_one, fun t ht ↦ ?_⟩
    have h1 := (hblf t ht.le).2.1
    rw [Prod.mk.eta, Prod.mk.eta, hη.apply_zero] at h1
    linarith

/-- **Lemma 2 (`\label{lemmablf}`, `\cite[Lemma 1]{tee2009barrier}`, autonomous locally Lipschitz
existence/uniqueness form)**:
on a proper normed space `E`, if `h : E × ℝ → E × ℝ` is locally Lipschitz on
`blfOpenRegion E ka₁ kb₁` and `fderiv ℝ (blfLyapunov U V₁) η (h η) ≤ 0` on
`blfOpenRegion E ka₁ kb₁`, then `blfLyapunov U V₁` is a BLF (Definition 1) and from any
`(w₀, z₀)` with `z₀ ∈ (-ka₁, kb₁)` there exists a unique global forward solution `η` remaining in
`blfOpenRegion E ka₁ kb₁` with `U (η t).1 ≤ blfLyapunov U V₁ (w₀, z₀)` and
`γ₁ ‖(η t).1‖ ≤ V₁ z₀ + γ₂ ‖w₀‖` for all `t ≥ 0`. -/
theorem lemma_tee_blf_autonomous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {ka₁ kb₁ : ℝ} (hka : 0 < ka₁) (hkb : 0 < kb₁)
    {h : E × ℝ → E × ℝ}
    (hh_lip : LocallyLipschitzOn (blfOpenRegion E ka₁ kb₁) h)
    {U : E → ℝ} {V₁ : ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hU_diff : ContDiff ℝ 1 U)
    (hV₁_diff : ContDiffOn ℝ 1 V₁ (blfInterval ka₁ kb₁))
    (hV₁_posdef : V₁ 0 = 0 ∧ ∀ z₁ ∈ blfInterval ka₁ kb₁, z₁ ≠ 0 → 0 < V₁ z₁)
    (hV₁_left : Tendsto V₁ (𝓝[>] (-ka₁)) atTop)
    (hV₁_right : Tendsto V₁ (𝓝[<] kb₁) atTop)
    (hγ₁ : ODE.IsClassKInf γ₁) (hγ₂ : ODE.IsClassKInf γ₂)
    (hU_bound : ∀ w : E, γ₁ ‖w‖ ≤ U w ∧ U w ≤ γ₂ ‖w‖)
    (hdiss : ∀ η ∈ blfOpenRegion E ka₁ kb₁, fderiv ℝ (blfLyapunov U V₁) η (h η) ≤ 0)
    {w₀ : E} {z₀ : ℝ} (hz₀ : z₀ ∈ blfInterval ka₁ kb₁) :
    IsBarrierLyapunovFunction h (blfLyapunov U V₁) (blfOpenRegion E ka₁ kb₁) ∧
      ∃ η : ℝ → E × ℝ,
        ODE.IsGlobalForwardODESol h (blfOpenRegion E ka₁ kb₁) (w₀, z₀) η ∧
        (∀ t, 0 ≤ t →
          (η t).2 ∈ blfInterval ka₁ kb₁ ∧
            U (η t).1 ≤ blfLyapunov U V₁ (w₀, z₀) ∧
            γ₁ ‖(η t).1‖ ≤ V₁ z₀ + γ₂ ‖w₀‖) ∧
        ∀ y : ℝ → E × ℝ,
          ODE.IsGlobalForwardODESol h (blfOpenRegion E ka₁ kb₁) (w₀, z₀) y → EqOn y η (Ici 0) := by
  let V : E × ℝ → ℝ := blfLyapunov U V₁
  let c : ℝ := V (w₀, z₀)
  have hV₁_nonneg : ∀ z ∈ blfInterval ka₁ kb₁, 0 ≤ V₁ z := fun z hz ↦
    (eq_or_ne z 0).elim (fun h0 ↦ h0 ▸ hV₁_posdef.1.ge) (fun hne ↦ (hV₁_posdef.2 z hz hne).le)
  have hU_nonneg : ∀ w : E, 0 ≤ U w := fun w ↦
    (hγ₁.isClassK.nonneg (norm_nonneg w)).trans (hU_bound w).1
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hγ₁.tendsto_atTop.eventually_ge_atTop (c + 1))
  let R : ℝ := max R₀ 0
  obtain ⟨δ₁, _, hδ₁_bd⟩ := Metric.mem_nhdsWithin_iff.mp
    (hV₁_left.eventually (eventually_ge_atTop (c + 1)))
  obtain ⟨δ₂, _, hδ₂_bd⟩ := Metric.mem_nhdsWithin_iff.mp
    (hV₁_right.eventually (eventually_ge_atTop (c + 1)))
  let a : ℝ := min ((z₀ - ka₁) / 2) (-ka₁ + δ₁ / 2)
  let b : ℝ := max ((z₀ + kb₁) / 2) (kb₁ - δ₂ / 2)
  have ha_gt : -ka₁ < a := lt_min (by linarith [hz₀.1]) (by linarith [show 0 < δ₁ from ‹_›])
  have hb_lt : b < kb₁ := max_lt (by linarith [hz₀.2]) (by linarith [show 0 < δ₂ from ‹_›])
  let K : Set (E × ℝ) := Metric.closedBall (0 : E) R ×ˢ Icc a b
  have hsub : {η ∈ blfOpenRegion E ka₁ kb₁ | V η ≤ c} ⊆ K := by
    rintro ⟨w, z⟩ ⟨hmem, hVc⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]; by_contra hlt
      have h1 : c + 1 ≤ γ₁ ‖w‖ := hR₀ ‖w‖ ((le_max_left R₀ 0).trans (lt_of_not_ge hlt).le)
      have hv1 := hV₁_nonneg z (mem_blfOpenRegion_iff.mp hmem)
      dsimp [V, blfLyapunov] at hVc; linarith [(hU_bound w).1]
    · by_contra hlt
      have hz_mem : z ∈ ball (-ka₁) δ₁ ∩ Ioi (-ka₁) := by
        refine ⟨?_, (mem_blfOpenRegion_iff.mp hmem).1⟩
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (mem_blfOpenRegion_iff.mp hmem).1)]
        linarith [(lt_of_not_ge hlt).trans_le (min_le_right _ _)]
      have h1 : c + 1 ≤ V₁ z := hδ₁_bd hz_mem
      have hu := hU_nonneg w
      dsimp [V, blfLyapunov] at hVc; linarith
    · by_contra hlt
      have hz_mem : z ∈ ball kb₁ δ₂ ∩ Iio kb₁ := by
        refine ⟨?_, (mem_blfOpenRegion_iff.mp hmem).2⟩
        rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (mem_blfOpenRegion_iff.mp hmem).2)]
        linarith [(le_max_right _ _).trans_lt (lt_of_not_ge hlt)]
      have h1 : c + 1 ≤ V₁ z := hδ₂_bd hz_mem
      have hu := hU_nonneg w
      dsimp [V, blfLyapunov] at hVc; linarith
  obtain ⟨η, hη_sol, _, hη_V, huniq⟩ := ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    (isOpen_blfOpenRegion E) hh_lip ((isCompact_closedBall (0 : E) R).prod isCompact_Icc)
    (fun η hη ↦ ⟨mem_univ _, ha_gt.trans_le hη.2.1, hη.2.2.trans_lt hb_lt⟩)
    ⟨mem_univ w₀, hz₀⟩ hsub
    (fun η hη ↦ (hasFDerivAt_blfLyapunov hU_diff hV₁_diff hη).fderiv ▸
      hasFDerivAt_blfLyapunov hU_diff hV₁_diff hη)
    hdiss
  refine ⟨isBarrierLyapunovFunction_blfLyapunov hka hkb hU_diff hV₁_diff hV₁_posdef hV₁_left
      hV₁_right hγ₁ hγ₂ hU_bound hdiss, η, hη_sol, fun t ht ↦ ?_, huniq⟩
  have hmem_t : (η t).2 ∈ blfInterval ka₁ kb₁ := mem_blfOpenRegion_iff.mp (hη_sol.mem_domain ht)
  have hVt : V (η t) ≤ c := hη_V t ht
  have hv1 := hV₁_nonneg (η t).2 hmem_t
  dsimp [c, V, blfLyapunov] at hVt
  exact ⟨hmem_t, by simp only [blfLyapunov_apply]; linarith,
    by linarith [(hU_bound (η t).1).1, (hU_bound w₀).2]⟩

end TeeBlf

end Papers.arxiv_2309_04839
