module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.Characteristics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward-Convecting Characteristic Curves and Lipschitz Regularity

This module formalizes the forward-convecting characteristic family
$(s_f, \hat{x}, \hat{\xi}, \hat{x}_0)$ from `arXiv:2307.13195v1`, Section 6, including
Lipschitz continuity of $s_f$ via Gronwall's inequality (Lemma 4), continuity of $\hat{x}_0$
(Corollary 1), and joint continuity of $\hat{x}$.

## Main declarations

* `fwdZ`, `fwdW`, `charGap`: auxiliary global forward/backward flows and signed gap.
* `charTimef`, `charStartXHat0`, `charCurveXHat`, `charCurveXiHat`: meeting time $s_f$,
  intersection foot $\hat{x}_0$, and reversed curves $\hat{x}$, $\hat{\xi}$.
* `lipschitzOn_charTimef`, `continuousOn_charStartXHat0`, `continuousOn_charCurveXHat`: Lemma 4,
  Corollary 1, and joint continuity of $\hat{x}$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 6.1 (eqs. (101)–(108)), Section 6.2 (Lemma 4 `\label{sf_co}`, Corollary 1
    `\label{cor,x_0}`).

## Formalization Notes

None.
-/

public section

open Set MeasureTheory intervalIntegral

namespace Papers.arxiv_2307_13195

/-! ### 1. Auxiliary Characteristic Trajectories and Meeting Gap -/

/-- Backward characteristic flow $z(t)$ solving $\dot{z} = -\mu(z)$ from $z(0) = x$. -/
noncomputable def fwdZ (mu : ℝ → ℝ) (x t : ℝ) : ℝ :=
  invAntiderivPos mu (antiderivPos mu x - t)

theorem fwdZ_def (mu : ℝ → ℝ) (x : ℝ) :
    fwdZ mu x = fun t ↦ invAntiderivPos mu (antiderivPos mu x - t) := by ext t; rw [fwdZ]

theorem fwdZ_apply (mu : ℝ → ℝ) (x t : ℝ) :
    fwdZ mu x t = invAntiderivPos mu (antiderivPos mu x - t) := by rw [fwdZ]

/-- Forward characteristic flow $w_y(t)$ solving $\dot{w}_y = \lambda(w_y, y)$ from $\xi$. -/
noncomputable def fwdW (lam : ℝ → ℝ → ℝ) (y ξ t : ℝ) : ℝ :=
  invAntiderivPos (fun u ↦ lam u y) (antiderivPos (fun u ↦ lam u y) ξ + t)

theorem fwdW_def (lam : ℝ → ℝ → ℝ) (y ξ : ℝ) : fwdW lam y ξ = fun t ↦
    invAntiderivPos (fun u ↦ lam u y) (antiderivPos (fun u ↦ lam u y) ξ + t) := by
  ext t; rw [fwdW]

theorem fwdW_apply (lam : ℝ → ℝ → ℝ) (y ξ t : ℝ) : fwdW lam y ξ t =
    invAntiderivPos (fun u ↦ lam u y) (antiderivPos (fun u ↦ lam u y) ξ + t) := by rw [fwdW]

theorem fwdZ_zero {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x : ℝ) : fwdZ mu x 0 = x := by
  rw [fwdZ_apply, sub_zero]; exact invAntiderivPos_antiderivPos hmu_cont hmu_pos x

theorem fwdW_zero {lam : ℝ → ℝ → ℝ} {y : ℝ} (hlam_cont : ContinuousOn (fun u ↦ lam u y) unitIcc)
    (hlam_pos : ∀ u ∈ unitIcc, 0 < lam u y) (ξ : ℝ) : fwdW lam y ξ 0 = ξ := by
  rw [fwdW_apply, add_zero]; exact invAntiderivPos_antiderivPos hlam_cont hlam_pos ξ

theorem hasDerivAt_fwdZ {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x t : ℝ) :
    HasDerivAt (fwdZ mu x) (-posExt mu (fwdZ mu x t)) t := by
  rw [fwdZ_def]
  simpa [Function.comp_def, fwdZ_apply, mul_neg_one] using
    (hasDerivAt_invAntiderivPos hmu_cont hmu_pos
      (antiderivPos mu x - t)).comp t ((hasDerivAt_id t).const_sub (antiderivPos mu x))

theorem hasDerivAt_fwdW {lam : ℝ → ℝ → ℝ} {y : ℝ}
    (hlam_cont : ContinuousOn (fun u ↦ lam u y) unitIcc)
    (hlam_pos : ∀ u ∈ unitIcc, 0 < lam u y) (ξ t : ℝ) :
    HasDerivAt (fwdW lam y ξ) (posExt (fun u ↦ lam u y) (fwdW lam y ξ t)) t := by
  rw [fwdW_def]
  simpa [Function.comp_def, fwdW_apply, mul_one] using
    (hasDerivAt_invAntiderivPos hlam_cont hlam_pos
      (antiderivPos (fun u ↦ lam u y) ξ + t)).comp t ((hasDerivAt_id t).const_add _)

theorem strictAnti_fwdZ {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x : ℝ) : StrictAnti (fwdZ mu x) := fun _ _ hlt ↦ by
  rw [fwdZ_apply, fwdZ_apply]; exact strictMono_invAntiderivPos hmu_cont hmu_pos (by linarith)

theorem strictMono_fwdW {lam : ℝ → ℝ → ℝ} {y : ℝ}
    (hlam_cont : ContinuousOn (fun u ↦ lam u y) unitIcc) (hlam_pos : ∀ u ∈ unitIcc, 0 < lam u y)
    (ξ : ℝ) : StrictMono (fwdW lam y ξ) := fun _ _ hlt ↦ by
  rw [fwdW_apply, fwdW_apply]; exact strictMono_invAntiderivPos hlam_cont hlam_pos (by linarith)

/-- Signed gap $w_y(t) - z(t)$ whose unique zero is the meeting time $s_f(y, x, \xi)$. -/
noncomputable def charGap (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ t : ℝ) : ℝ :=
  fwdW lam y ξ t - fwdZ mu x t

theorem charGap_def (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) :
    charGap lam mu y x ξ = fun t ↦ fwdW lam y ξ t - fwdZ mu x t := by ext t; rw [charGap]

theorem charGap_apply (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ t : ℝ) :
    charGap lam mu y x ξ t = fwdW lam y ξ t - fwdZ mu x t := by rw [charGap]

theorem charGap_zero {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {y : ℝ}
    (hlam_cont : ContinuousOn (fun u ↦ lam u y) unitIcc)
    (hlam_pos : ∀ u ∈ unitIcc, 0 < lam u y) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) : charGap lam mu y x ξ 0 = ξ - x := by
  rw [charGap_apply, fwdW_zero hlam_cont hlam_pos, fwdZ_zero hmu_cont hmu_pos]

theorem strictMono_charGap {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {y : ℝ}
    (hlam_cont : ContinuousOn (fun u ↦ lam u y) unitIcc)
    (hlam_pos : ∀ u ∈ unitIcc, 0 < lam u y) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) : StrictMono (charGap lam mu y x ξ) :=
  fun _ _ hlt ↦ by
    rw [charGap_apply, charGap_apply]; exact sub_lt_sub
      (strictMono_fwdW hlam_cont hlam_pos ξ hlt) (strictAnti_fwdZ hmu_cont hmu_pos x hlt)

theorem continuous_fwdZ {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x : ℝ) : Continuous (fwdZ mu x) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_fwdZ hmu_cont hmu_pos x t).continuousAt

theorem continuous_fwdW {lam : ℝ → ℝ → ℝ} {y : ℝ}
    (hlam_cont : ContinuousOn (fun u ↦ lam u y) unitIcc)
    (hlam_pos : ∀ u ∈ unitIcc, 0 < lam u y) (ξ : ℝ) : Continuous (fwdW lam y ξ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_fwdW hlam_cont hlam_pos ξ t).continuousAt

private lemma hasDerivAt_charGap {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {y : ℝ}
    (hl : ContinuousOn (fun u ↦ lam u y) unitIcc) (hp : ∀ u ∈ unitIcc, 0 < lam u y)
    (hm : ContinuousOn mu unitIcc) (hmp : ∀ u ∈ unitIcc, 0 < mu u) (x ξ t : ℝ) :
    HasDerivAt (charGap lam mu y x ξ)
      (posExt (fun u ↦ lam u y) (fwdW lam y ξ t) + posExt mu (fwdZ mu x t)) t := by
  rw [charGap_def]
  have h := (hasDerivAt_fwdW hl hp ξ t).sub (hasDerivAt_fwdZ hm hmp x t)
  rw [sub_neg_eq_add] at h
  exact h

private lemma continuous_charGapDeriv {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {y : ℝ}
    (hl : ContinuousOn (fun u ↦ lam u y) unitIcc) (hp : ∀ u ∈ unitIcc, 0 < lam u y)
    (hm : ContinuousOn mu unitIcc) (hmp : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) :
    Continuous (fun t ↦
      posExt (fun u ↦ lam u y) (fwdW lam y ξ t) + posExt mu (fwdZ mu x t)) :=
  ((continuous_posExt hl hp).comp (continuous_fwdW hl hp ξ)).add
    ((continuous_posExt hm hmp).comp (continuous_fwdZ hm hmp x))

theorem bijective_charGap {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {y : ℝ}
    (hlam_cont : ContinuousOn (fun u ↦ lam u y) unitIcc)
    (hlam_pos : ∀ u ∈ unitIcc, 0 < lam u y) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) :
    Function.Bijective (charGap lam mu y x ξ) := by
  refine ⟨(strictMono_charGap hlam_cont hlam_pos hmu_cont hmu_pos x ξ).injective, fun r ↦ ?_⟩
  obtain ⟨εl, _, hεl, _, hbl⟩ := exists_posExt_bounds hlam_cont hlam_pos
  obtain ⟨εm, _, hεm, _, hbm⟩ := exists_posExt_bounds hmu_cont hmu_pos
  have hdg := hasDerivAt_charGap hlam_cont hlam_pos hmu_cont hmu_pos x ξ
  have hcg : Continuous (charGap lam mu y x ξ) :=
    continuous_iff_continuousAt.2 fun t ↦ (hdg t).continuousAt
  set c := εl + εm; have hc : 0 < c := add_pos hεl hεm
  have hmono : Monotone (fun t : ℝ ↦ charGap lam mu y x ξ t - c * t) := by
    rw [← monotoneOn_univ]
    refine monotoneOn_of_deriv_nonneg convex_univ
      (hcg.sub (continuous_const.mul continuous_id)).continuousOn
      (fun t _ ↦
        ((hdg t).sub ((hasDerivAt_id t).const_mul c)).differentiableAt.differentiableWithinAt)
      fun t _ ↦ ?_
    have hd1 : HasDerivAt (fun t : ℝ ↦ charGap lam mu y x ξ t - c * t)
        (posExt (fun u ↦ lam u y) (fwdW lam y ξ t) + posExt mu (fwdZ mu x t) - c * 1) t :=
      (hdg t).sub ((hasDerivAt_id t).const_mul c)
    rw [hd1.deriv]
    dsimp [c]
    linarith [(hbl (fwdW lam y ξ t)).1, (hbm (fwdZ mu x t)).1]
  set R : ℝ := (|r - (ξ - x)| + 1) / c + 1; have hR_pos : 0 < R := by positivity
  have hcR : c * R = |r - (ξ - x)| + 1 + c := by dsimp [R]; field_simp [hc.ne']
  have h0 := charGap_zero hlam_cont hlam_pos hmu_cont hmu_pos x ξ
  have hlo : charGap lam mu y x ξ (-R) ≤ r := by
    have h1 := hmono (by linarith : -R ≤ 0); dsimp at h1; linarith [neg_abs_le (r - (ξ - x))]
  have hhi : r ≤ charGap lam mu y x ξ R := by
    have h1 := hmono hR_pos.le; dsimp at h1; linarith [le_abs_self (r - (ξ - x))]
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcg.continuousOn ⟨hlo, hhi⟩
  exact ⟨t₀, ht₀⟩

theorem hlam_slice_cont {lam : ℝ → ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    {y : ℝ} (hy : y ∈ unitIcc) : ContinuousOn (fun u ↦ lam u y) unitIcc :=
  hlam_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hu ↦ ⟨hu, hy⟩

theorem hlam_slice_pos {lam : ℝ → ℝ → ℝ} (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    {y : ℝ} (hy : y ∈ unitIcc) : ∀ u ∈ unitIcc, 0 < lam u y := fun u hu ↦ hlam_pos (u, y) ⟨hu, hy⟩

/-! ### 2. Forward-Convecting Characteristic Curves $(s_f, \hat{x}, \hat{\xi}, \hat{x}_0)$ -/

/-- Characteristic meeting time $s_f(y, x, \xi) = T_y \ge 0$ (`arXiv:2307.13195v1`, eq. (101)
`\label{s_f_def}`). -/
noncomputable def charTimef (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) : ℝ :=
  Function.invFun (charGap lam mu y x ξ) 0

theorem charTimef_def (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y : ℝ) : charTimef lam mu y =
    fun x ξ ↦ Function.invFun (charGap lam mu y x ξ) 0 := by ext x ξ; rw [charTimef]

theorem charTimef_apply (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) :
    charTimef lam mu y x ξ = Function.invFun (charGap lam mu y x ξ) 0 := by rw [charTimef]

/-- Intersection position $\hat{x}_0(y, x, \xi) = z(s_f(y, x, \xi))$ (eq. (102)). -/
noncomputable def charStartXHat0 (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) : ℝ :=
  fwdZ mu x (charTimef lam mu y x ξ)

theorem charStartXHat0_def (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y : ℝ) : charStartXHat0 lam mu y =
    fun x ξ ↦ fwdZ mu x (charTimef lam mu y x ξ) := by ext x ξ; rw [charStartXHat0]

theorem charStartXHat0_apply (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) :
    charStartXHat0 lam mu y x ξ = fwdZ mu x (charTimef lam mu y x ξ) := by rw [charStartXHat0]

/-- Reversed characteristic curve $\hat{x}(y, x, \xi, s) = z(s_f(y, x, \xi) - s)$
(eqs. (104)–(106)). -/
noncomputable def charCurveXHat (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ s : ℝ) : ℝ :=
  fwdZ mu x (charTimef lam mu y x ξ - s)

theorem charCurveXHat_def (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) : charCurveXHat lam mu y x ξ =
    fun s ↦ fwdZ mu x (charTimef lam mu y x ξ - s) := by ext s; rw [charCurveXHat]

theorem charCurveXHat_apply (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ s : ℝ) :
    charCurveXHat lam mu y x ξ s = fwdZ mu x (charTimef lam mu y x ξ - s) := by rw [charCurveXHat]

/-- Reversed characteristic curve $\hat{\xi}(y, x, \xi, s) = w_y(s_f(y, x, \xi) - s)$
(eqs. (103), (107)–(108)). -/
noncomputable def charCurveXiHat (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ s : ℝ) : ℝ :=
  fwdW lam y ξ (charTimef lam mu y x ξ - s)

theorem charCurveXiHat_def (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) :
    charCurveXiHat lam mu y x ξ = fun s ↦ fwdW lam y ξ (charTimef lam mu y x ξ - s) := by
  ext s; rw [charCurveXiHat]

theorem charCurveXiHat_apply (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ s : ℝ) :
    charCurveXiHat lam mu y x ξ s = fwdW lam y ξ (charTimef lam mu y x ξ - s) := by
  rw [charCurveXiHat]

theorem fwdW_charTimef_eq_fwdZ {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y : ℝ} (hy : y ∈ unitIcc) (x ξ : ℝ) :
    fwdW lam y ξ (charTimef lam mu y x ξ) = fwdZ mu x (charTimef lam mu y x ξ) := by
  have hbij := bijective_charGap (hlam_slice_cont hlam_cont hy) (hlam_slice_pos hlam_pos hy)
    hmu_cont hmu_pos x ξ
  refine sub_eq_zero.1 ?_
  rw [← charGap_apply lam mu y x ξ (charTimef lam mu y x ξ), charTimef_apply]
  exact Function.rightInverse_invFun hbij.surjective 0

theorem charTimef_nonneg {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) : 0 ≤ charTimef lam mu y x ξ := by
  have hc := hlam_slice_cont hlam_cont hy; have hlp := hlam_slice_pos hlam_pos hy
  by_contra hlt; push Not at hlt
  have h1 := strictMono_charGap hc hlp hmu_cont hmu_pos x ξ hlt
  rw [charTimef_apply, Function.rightInverse_invFun
    (bijective_charGap hc hlp hmu_cont hmu_pos x ξ).surjective 0,
    charGap_zero hc hlp hmu_cont hmu_pos] at h1
  linarith [hp.2.1]

theorem fwdZ_mem_unitIcc {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ t : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) (ht : t ∈ Set.Icc 0 (charTimef lam mu y x ξ)) :
    fwdZ mu x t ∈ unitIcc := by
  have hc := hlam_slice_cont hlam_cont hy; have hlp := hlam_slice_pos hlam_pos hy
  have h1 := (strictAnti_fwdZ hmu_cont hmu_pos x).antitone ht.2
  rw [← fwdW_charTimef_eq_fwdZ hlam_cont hlam_pos hmu_cont hmu_pos hy x ξ] at h1
  have h2 := (strictMono_fwdW hc hlp ξ).monotone
    (charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp)
  rw [fwdW_zero hc hlp] at h2
  have h3 := (strictAnti_fwdZ hmu_cont hmu_pos x).antitone ht.1
  rw [fwdZ_zero hmu_cont hmu_pos] at h3
  exact ⟨hp.1.trans (h2.trans h1), h3.trans hp.2.2⟩

theorem fwdW_mem_unitIcc {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ t : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) (ht : t ∈ Set.Icc 0 (charTimef lam mu y x ξ)) :
    fwdW lam y ξ t ∈ unitIcc := by
  have hc := hlam_slice_cont hlam_cont hy; have hlp := hlam_slice_pos hlam_pos hy
  have h1 := (strictMono_fwdW hc hlp ξ).monotone ht.1; rw [fwdW_zero hc hlp] at h1
  have h2 := (strictMono_fwdW hc hlp ξ).monotone ht.2
  rw [fwdW_charTimef_eq_fwdZ hlam_cont hlam_pos hmu_cont hmu_pos hy x ξ] at h2
  have h3 := (strictAnti_fwdZ hmu_cont hmu_pos x).antitone
    (charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp)
  rw [fwdZ_zero hmu_cont hmu_pos] at h3
  exact ⟨hp.1.trans h1, h2.trans (h3.trans hp.2.2)⟩

private lemma charGap_integral_eq {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y : ℝ} (hy : y ∈ unitIcc) (x ξ : ℝ) :
    (∫ t in (0 : ℝ)..charTimef lam mu y x ξ,
      (posExt (fun u ↦ lam u y) (fwdW lam y ξ t) + posExt mu (fwdZ mu x t))) = x - ξ := by
  have hc := hlam_slice_cont hlam_cont hy; have hlp := hlam_slice_pos hlam_pos hy
  have hftc : (∫ t in (0 : ℝ)..charTimef lam mu y x ξ,
      (posExt (fun u ↦ lam u y) (fwdW lam y ξ t) + posExt mu (fwdZ mu x t))) =
      charGap lam mu y x ξ (charTimef lam mu y x ξ) - charGap lam mu y x ξ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_charGap hc hlp hmu_cont hmu_pos x ξ t)
      ((continuous_charGapDeriv hc hlp hmu_cont hmu_pos x ξ).intervalIntegrable (μ := volume) 0 _)
  rw [charGap_apply, fwdW_charTimef_eq_fwdZ hlam_cont hlam_pos hmu_cont hmu_pos hy x ξ, sub_self,
    charGap_zero hc hlp hmu_cont hmu_pos x ξ] at hftc
  linarith

theorem charTimef_le {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {ε_mu ε_lam : ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (hε_pos : 0 < ε_mu + ε_lam)
    (hε_mu : ∀ u ∈ unitIcc, ε_mu ≤ mu u) (hε_lam : ∀ p ∈ unitIcc ×ˢ unitIcc, ε_lam ≤ lam p.1 p.2)
    {y x ξ : ℝ} (hy : y ∈ unitIcc) (hp : (x, ξ) ∈ triDomain) :
    charTimef lam mu y x ξ ≤ (x - ξ) / (ε_mu + ε_lam) := by
  set sf := charTimef lam mu y x ξ
  have hcont := continuous_charGapDeriv (hlam_slice_cont hlam_cont hy)
    (hlam_slice_pos hlam_pos hy) hmu_cont hmu_pos x ξ
  have hmono := intervalIntegral.integral_mono_on
    (charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp)
    (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable (μ := volume) 0 sf)
    fun t ht ↦ by
      have hzt := fwdZ_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp ht
      have hwt := fwdW_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp ht
      rw [posExt_eq_of_mem hmu_pos hzt, posExt_eq_of_mem (hlam_slice_pos hlam_pos hy) hwt]
      exact add_le_add (hε_lam (fwdW lam y ξ t, y) ⟨hwt, hy⟩) (hε_mu _ hzt)
  have hid := charGap_integral_eq hlam_cont hlam_pos hmu_cont hmu_pos hy x ξ
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  rw [le_div_iff₀ hε_pos]; linarith

@[simp]
theorem charCurveXHat_zero (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (y x ξ : ℝ) :
    charCurveXHat lam mu y x ξ 0 = charStartXHat0 lam mu y x ξ := by
  rw [charCurveXHat_apply, sub_zero, charStartXHat0_apply]

@[simp]
theorem charCurveXHat_charTimef {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (y x ξ : ℝ) :
    charCurveXHat lam mu y x ξ (charTimef lam mu y x ξ) = x := by
  rw [charCurveXHat_apply, sub_self]; exact fwdZ_zero hmu_cont hmu_pos x

@[simp]
theorem charCurveXiHat_zero {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y : ℝ} (hy : y ∈ unitIcc) (x ξ : ℝ) :
    charCurveXiHat lam mu y x ξ 0 = charStartXHat0 lam mu y x ξ := by
  rw [charCurveXiHat_apply, sub_zero, charStartXHat0_apply]
  exact fwdW_charTimef_eq_fwdZ hlam_cont hlam_pos hmu_cont hmu_pos hy x ξ

@[simp]
theorem charCurveXiHat_charTimef {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {y : ℝ} (hy : y ∈ unitIcc)
    (x ξ : ℝ) : charCurveXiHat lam mu y x ξ (charTimef lam mu y x ξ) = ξ := by
  rw [charCurveXiHat_apply, sub_self]
  exact fwdW_zero (hlam_slice_cont hlam_cont hy) (hlam_slice_pos hlam_pos hy) ξ

theorem charCurveXiHat_le_charCurveXHat {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ s : ℝ} (hy : y ∈ unitIcc) (hs : 0 ≤ s) :
    charCurveXiHat lam mu y x ξ s ≤ charCurveXHat lam mu y x ξ s := by
  rw [charCurveXiHat_apply, charCurveXHat_apply]
  have hle : charTimef lam mu y x ξ - s ≤ charTimef lam mu y x ξ := by linarith
  have h1 := (strictMono_fwdW (hlam_slice_cont hlam_cont hy)
    (hlam_slice_pos hlam_pos hy) ξ).monotone hle
  rw [fwdW_charTimef_eq_fwdZ hlam_cont hlam_pos hmu_cont hmu_pos hy x ξ] at h1
  exact h1.trans ((strictAnti_fwdZ hmu_cont hmu_pos x).antitone hle)

theorem charCurveXHat_le_fst {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    (y x ξ : ℝ) {s : ℝ} (hs : s ≤ charTimef lam mu y x ξ) :
    charCurveXHat lam mu y x ξ s ≤ x := by
  rw [charCurveXHat_apply]
  have h1 := (strictAnti_fwdZ hmu_cont hmu_pos x).antitone (sub_nonneg.2 hs)
  rwa [fwdZ_zero hmu_cont hmu_pos] at h1

theorem charCurveXiHat_mem_unitIcc {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ s : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) (hs : s ∈ Set.Icc 0 (charTimef lam mu y x ξ)) :
    charCurveXiHat lam mu y x ξ s ∈ unitIcc := by
  rw [charCurveXiHat_apply]; exact fwdW_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp
    ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩

theorem charCurveXHat_mem_unitIcc {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ s : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) (hs : s ∈ Set.Icc 0 (charTimef lam mu y x ξ)) :
    charCurveXHat lam mu y x ξ s ∈ unitIcc := by
  rw [charCurveXHat_apply]; exact fwdZ_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp
    ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩

theorem charStartXHat0_mem_unitIcc {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) : charStartXHat0 lam mu y x ξ ∈ unitIcc := by
  rw [← charCurveXHat_zero]; exact charCurveXHat_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos
    hy hp ⟨le_rfl, charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp⟩

theorem charHat_pair_mem_triDomain {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ s : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) (hs : s ∈ Set.Icc 0 (charTimef lam mu y x ξ)) :
    (charCurveXHat lam mu y x ξ s, charCurveXiHat lam mu y x ξ s) ∈ triDomain :=
  ⟨(charCurveXiHat_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs).1,
    charCurveXiHat_le_charCurveXHat hlam_cont hlam_pos hmu_cont hmu_pos hy hs.1,
    (charCurveXHat_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs).2⟩

theorem hasDerivAt_charCurveXHat {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ s : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) (hs : s ∈ Set.Icc 0 (charTimef lam mu y x ξ)) :
    HasDerivAt (charCurveXHat lam mu y x ξ) (mu (charCurveXHat lam mu y x ξ s)) s := by
  have hmem := charCurveXHat_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs
  rw [charCurveXHat_apply] at hmem ⊢; rw [charCurveXHat_def]
  have hc := (hasDerivAt_fwdZ hmu_cont hmu_pos x (charTimef lam mu y x ξ - s)).comp s
    ((hasDerivAt_id s).const_sub _)
  simp only [mul_neg_one, neg_neg] at hc; rwa [posExt_eq_of_mem hmu_pos hmem] at hc

theorem hasDerivAt_charCurveXiHat {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x ξ s : ℝ} (hy : y ∈ unitIcc)
    (hp : (x, ξ) ∈ triDomain) (hs : s ∈ Set.Icc 0 (charTimef lam mu y x ξ)) :
    HasDerivAt (charCurveXiHat lam mu y x ξ) (-lam (charCurveXiHat lam mu y x ξ s) y) s := by
  have hmem := charCurveXiHat_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs
  rw [charCurveXiHat_apply] at hmem ⊢; rw [charCurveXiHat_def]
  have hc := (hasDerivAt_fwdW (hlam_slice_cont hlam_cont hy) (hlam_slice_pos hlam_pos hy)
    ξ (charTimef lam mu y x ξ - s)).comp s ((hasDerivAt_id s).const_sub _)
  simp only [mul_neg_one] at hc; rwa [posExt_eq_of_mem (hlam_slice_pos hlam_pos hy) hmem] at hc

/-! ### 3. Lipschitz and Continuity Regularity of $s_f$, $\hat{x}_0$, and $\hat{x}$ -/

private lemma abs_posExt_sub_le {f : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzOnWith L f unitIcc) (hf_pos : ∀ x ∈ unitIcc, 0 < f x) (a b : ℝ) :
    |posExt f a - posExt f b| ≤ L * |a - b| := by
  rw [posExt_eq_globExt hf_pos, posExt_eq_globExt hf_pos, globExt_apply, globExt_apply]
  have hl := hL.dist_le_mul (unitProj a) (unitProj_mem_unitIcc _)
    (unitProj b) (unitProj_mem_unitIcc _)
  rw [Real.dist_eq, Real.dist_eq] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (abs_unitProj_sub_le _ _) L.coe_nonneg)

private lemma abs_posExt_lam_sub_le {lam : ℝ → ℝ → ℝ} {L : NNReal}
    (hL : LipschitzOnWith L (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ unitIcc) (hy₂ : y₂ ∈ unitIcc) (w₁ w₂ : ℝ) :
    |posExt (fun u ↦ lam u y₁) w₁ - posExt (fun u ↦ lam u y₂) w₂| ≤
      L * max |w₁ - w₂| |y₁ - y₂| := by
  rw [posExt_eq_globExt (hlam_slice_pos hpos hy₁),
    posExt_eq_globExt (hlam_slice_pos hpos hy₂), globExt_apply, globExt_apply]
  have hl := hL.dist_le_mul (unitProj w₁, y₁) ⟨unitProj_mem_unitIcc _, hy₁⟩
    (unitProj w₂, y₂) ⟨unitProj_mem_unitIcc _, hy₂⟩
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left
    (max_le ((abs_unitProj_sub_le _ _).trans (le_max_left _ _)) (le_max_right _ _)) L.coe_nonneg)

/-- **Lemma 4** (`\label{sf_co}`, `arXiv:2307.13195v1` Section 6.2): For positive Lipschitz
$\lambda$ on $[0, 1]^2$ and $\mu$ on $[0, 1]$, $(y, x, \xi) \mapsto s_f(y, x, \xi)$ is Lipschitz
on $[0, 1] \times \mathcal{T}$ via Gronwall's inequality on the 3-state augmented ODE. -/
theorem lipschitzOn_charTimef {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x) :
    ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × ℝ × ℝ ↦ charTimef lam mu p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ triDomain) := by
  have hlam_cont := hlam_lip.continuousOn; have hmu_cont := hmu_lip.continuousOn
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := (isCompact_unitIcc.prod isCompact_unitIcc).exists_isMinOn
    (nonempty_unitIcc.prod nonempty_unitIcc) hlam_cont
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_unitIcc.exists_isMinOn nonempty_unitIcc hmu_cont
  set ε₁ : ℝ := mu xmin + lam pmin.1 pmin.2
  have hε₁_pos : 0 < ε₁ := add_pos (hmu_pos xmin hxmin_mem) (hlam_pos pmin hpmin_mem)
  set Ms : ℝ := 1 / ε₁; have hMs_pos : 0 < Ms := one_div_pos.2 hε₁_pos
  have hsf_le : ∀ p ∈ unitIcc ×ˢ triDomain, charTimef lam mu p.1 p.2.1 p.2.2 ≤ Ms := by
    rintro ⟨y, x, ξ⟩ ⟨hy, hp⟩
    exact (charTimef_le hlam_cont hlam_pos hmu_cont hmu_pos hε₁_pos
      (fun _ hu ↦ hxmin hu) (fun _ hq ↦ hpmin hq) hy hp).trans
      (div_le_div_of_nonneg_right (by linarith [hp.1, hp.2.2]) hε₁_pos.le)
  let V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦
    (0, -posExt mu q.2.1, posExt (fun u ↦ lam u (unitProj q.1)) q.2.2)
  set KV : NNReal := max L_mu L_lam
  have hV_lip : LipschitzWith KV V := by
    rw [lipschitzWith_iff_dist_le_mul]; intro q₁ q₂
    have h1 := abs_posExt_sub_le hmu_lip hmu_pos q₁.2.1 q₂.2.1
    have h2 := abs_posExt_lam_sub_le hlam_lip hlam_pos
      (unitProj_mem_unitIcc q₁.1) (unitProj_mem_unitIcc q₂.1) q₁.2.2 q₂.2.2
    simp only [V, Prod.dist_eq, Real.dist_eq, dist_neg_neg, dist_self]
    refine max_le (by positivity) (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul (NNReal.coe_le_coe.2 (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _) KV.coe_nonneg)
    · exact h2.trans (mul_le_mul (NNReal.coe_le_coe.2 (le_max_right _ _))
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((abs_unitProj_sub_le _ _).trans (le_max_left _ _)))
        (le_max_of_le_left (abs_nonneg _)) KV.coe_nonneg)
  set Cgron : ℝ := Real.exp ((KV : ℝ) * Ms)
  set Lout : ℝ := (2 + Ms * ((L_mu : ℝ) + (L_lam : ℝ)) * Cgron) / ε₁
  refine ⟨Real.toNNReal Lout, LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases p₁ with ⟨y₁, x₁, ξ₁⟩; rcases p₂ with ⟨y₂, x₂, ξ₂⟩
  obtain ⟨hy₁, htri₁⟩ := hp₁; obtain ⟨hy₂, htri₂⟩ := hp₂; dsimp only at hy₁ htri₁ hy₂ htri₂
  set d0 := dist (y₁, x₁, ξ₁) (y₂, x₂, ξ₂)
  set T₁ := charTimef lam mu y₁ x₁ ξ₁; set T₂ := charTimef lam mu y₂ x₂ ξ₂
  have hT₂_nn : 0 ≤ T₂ := charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy₂ htri₂
  have hT₂_le : T₂ ≤ Ms := hsf_le (y₂, x₂, ξ₂) ⟨hy₂, htri₂⟩
  let q : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun y x ξ t ↦ (y, fwdZ mu x t, fwdW lam y ξ t)
  have hgron : ∀ t ∈ Set.Icc 0 Ms, dist (q y₁ x₁ ξ₁ t) (q y₂ x₂ ξ₂ t) ≤ Cgron * d0 := by
    have hqd (y : ℝ) (hy : y ∈ unitIcc) (x ξ t : ℝ) : HasDerivAt (q y x ξ) (V (q y x ξ t)) t := by
      simpa [q, V, unitProj_of_mem hy] using (hasDerivAt_const t y).prodMk
        ((hasDerivAt_fwdZ hmu_cont hmu_pos x t).prodMk
          (hasDerivAt_fwdW (hlam_slice_cont hlam_cont hy) (hlam_slice_pos hlam_pos hy) ξ t))
    have hqc (y : ℝ) (hy : y ∈ unitIcc) (x ξ : ℝ) : Continuous (q y x ξ) :=
      continuous_const.prodMk ((continuous_fwdZ hmu_cont hmu_pos x).prodMk
        (continuous_fwdW (hlam_slice_cont hlam_cont hy) (hlam_slice_pos hlam_pos hy) ξ))
    intro t ht
    have hg := dist_le_of_trajectories_ODE (v := fun _ ↦ V) (fun _ ↦ hV_lip)
      (hqc y₁ hy₁ x₁ ξ₁).continuousOn (fun τ _ ↦ (hqd y₁ hy₁ x₁ ξ₁ τ).hasDerivWithinAt)
      (hqc y₂ hy₂ x₂ ξ₂).continuousOn (fun τ _ ↦ (hqd y₂ hy₂ x₂ ξ₂ τ).hasDerivWithinAt) le_rfl t ht
    have hq0 : dist (q y₁ x₁ ξ₁ 0) (q y₂ x₂ ξ₂ 0) = d0 := by
      simp [q, d0, fwdZ_zero hmu_cont hmu_pos,
        fwdW_zero (hlam_slice_cont hlam_cont hy₁) (hlam_slice_pos hlam_pos hy₁),
        fwdW_zero (hlam_slice_cont hlam_cont hy₂) (hlam_slice_pos hlam_pos hy₂)]
    rw [hq0, sub_zero] at hg
    exact hg.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 KV.coe_nonneg))
      (show 0 ≤ d0 from dist_nonneg)).trans_eq (mul_comm _ _))
  let g₁ : ℝ → ℝ := fun t ↦ posExt (fun u ↦ lam u y₁) (fwdW lam y₁ ξ₁ t) + posExt mu (fwdZ mu x₁ t)
  let g₂ : ℝ → ℝ := fun t ↦ posExt (fun u ↦ lam u y₂) (fwdW lam y₂ ξ₂ t) + posExt mu (fwdZ mu x₂ t)
  have hg₁_c := continuous_charGapDeriv (hlam_slice_cont hlam_cont hy₁)
    (hlam_slice_pos hlam_pos hy₁) hmu_cont hmu_pos x₁ ξ₁
  have hg₂_c := continuous_charGapDeriv (hlam_slice_cont hlam_cont hy₂)
    (hlam_slice_pos hlam_pos hy₂) hmu_cont hmu_pos x₂ ξ₂
  have hid₁ := charGap_integral_eq hlam_cont hlam_pos hmu_cont hmu_pos hy₁ x₁ ξ₁
  have hid₂ := charGap_integral_eq hlam_cont hlam_pos hmu_cont hmu_pos hy₂ x₂ ξ₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg₁_c.intervalIntegrable (μ := volume) 0 T₂) (hg₁_c.intervalIntegrable (μ := volume) T₂ T₁)
  have hdiff : (∫ t in T₂..T₁, g₁ t) =
      (x₁ - x₂) - (ξ₁ - ξ₂) - ∫ t in (0 : ℝ)..T₂, (g₁ t - g₂ t) := by
    rw [intervalIntegral.integral_sub (hg₁_c.intervalIntegrable (μ := volume) 0 T₂)
      (hg₂_c.intervalIntegrable (μ := volume) 0 T₂)]; dsimp [g₁, g₂]; linarith
  have hlhs_lower : ε₁ * |T₁ - T₂| ≤ |∫ t in T₂..T₁, g₁ t| := by
    have hg₁_lb (t : ℝ) : ε₁ ≤ g₁ t := by
      dsimp [g₁, ε₁]; rw [posExt_eq_globExt hmu_pos,
        posExt_eq_globExt (hlam_slice_pos hlam_pos hy₁), globExt_apply, globExt_apply]
      have h1 := isMinOn_iff.1 hxmin _ (unitProj_mem_unitIcc (fwdZ mu x₁ t))
      have h2 := isMinOn_iff.1 hpmin _
        (show (unitProj (fwdW lam y₁ ξ₁ t), y₁) ∈ unitIcc ×ˢ unitIcc from
          ⟨unitProj_mem_unitIcc _, hy₁⟩)
      dsimp only at h1 h2; linarith
    have hbd (a b : ℝ) (hab : a ≤ b) : ε₁ * (b - a) ≤ ∫ t in a..b, g₁ t := by
      have hm := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
        (hg₁_c.intervalIntegrable (μ := volume) a b) fun t _ ↦ hg₁_lb t
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
    rcases le_total T₂ T₁ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]; exact (hbd T₂ T₁ hle).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 hle), intervalIntegral.integral_symm, abs_neg]
      linarith [hbd T₁ T₂ hle, le_abs_self (∫ t in T₁..T₂, g₁ t)]
  have hrhs_upper :
      |∫ t in T₂..T₁, g₁ t| ≤ (2 + Ms * ((L_mu : ℝ) + (L_lam : ℝ)) * Cgron) * d0 := by
    rw [hdiff]
    have hde : d0 = max |y₁ - y₂| (max |x₁ - x₂| |ξ₁ - ξ₂|) := by
      simp [d0, Prod.dist_eq, Real.dist_eq]
    have hxy : |x₁ - x₂| + |ξ₁ - ξ₂| ≤ 2 * d0 := by
      rw [hde]
      linarith [(le_max_left |x₁ - x₂| |ξ₁ - ξ₂|).trans (le_max_right |y₁ - y₂| _),
        (le_max_right |x₁ - x₂| |ξ₁ - ξ₂|).trans (le_max_right |y₁ - y₂| _)]
    have hpt : ∀ t ∈ Set.uIcc 0 T₂, ‖g₁ t - g₂ t‖ ≤ ((L_mu : ℝ) + (L_lam : ℝ)) * Cgron * d0 := by
      intro t ht; rw [Set.uIcc_of_le hT₂_nn] at ht
      have hgt := hgron t ⟨ht.1, ht.2.trans hT₂_le⟩
      simp only [q, Prod.dist_eq, Real.dist_eq, max_le_iff] at hgt
      have hmu_t := (abs_posExt_sub_le hmu_lip hmu_pos _ _).trans
        (mul_le_mul_of_nonneg_left hgt.2.1 L_mu.coe_nonneg)
      have hlam_t := (abs_posExt_lam_sub_le hlam_lip hlam_pos hy₁ hy₂ _ _).trans
        (mul_le_mul_of_nonneg_left (max_le hgt.2.2 hgt.1) L_lam.coe_nonneg)
      have hg_eq : g₁ t - g₂ t = (posExt mu (fwdZ mu x₁ t) - posExt mu (fwdZ mu x₂ t)) +
          (posExt (fun u ↦ lam u y₁) (fwdW lam y₁ ξ₁ t) -
            posExt (fun u ↦ lam u y₂) (fwdW lam y₂ ξ₂ t)) := by dsimp [g₁, g₂]; ring
      rw [Real.norm_eq_abs, hg_eq]; exact (abs_add_le _ _).trans (by linarith)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht ↦ hpt t (Set.uIoc_subset_uIcc ht))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT₂_nn] at hnorm
    have hint := hnorm.trans (mul_le_mul_of_nonneg_left hT₂_le (by positivity))
    exact (abs_sub _ _).trans (by linarith [abs_sub (x₁ - x₂) (ξ₁ - ξ₂)])
  rw [Real.dist_eq]; dsimp [Lout]; rw [div_mul_eq_mul_div, le_div_iff₀ hε₁_pos]; linarith

/-- **Corollary 1** (`\label{cor,x_0}`, `arXiv:2307.13195v1` Section 6.2): Under the assumptions
of Lemma 4, $(y, x, \xi) \in [0, 1] \times \mathcal{T} \mapsto \hat{x}_0(y, x, \xi)$ is
continuous. -/
theorem continuousOn_charStartXHat0 {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ charStartXHat0 lam mu p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ triDomain) := by
  obtain ⟨_, hL⟩ := lipschitzOn_charTimef hlam_lip hmu_lip hlam_pos hmu_pos
  simp only [charStartXHat0_apply, fwdZ_apply]
  exact (continuous_invAntiderivPos hmu_lip.continuousOn hmu_pos).comp_continuousOn
    ((((contDiff_antiderivPos hmu_lip.continuousOn hmu_pos).continuous.comp
      (continuous_fst.comp continuous_snd)).continuousOn).sub hL.continuousOn)

theorem continuousOn_charCurveXHat {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x) :
    ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ charCurveXHat lam mu q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((unitIcc ×ˢ triDomain) ×ˢ univ) := by
  obtain ⟨_, hL⟩ := lipschitzOn_charTimef hlam_lip hmu_lip hlam_pos hmu_pos
  simp only [charCurveXHat_apply, fwdZ_apply]
  have hsf_sub : ContinuousOn
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ charTimef lam mu q.1.1 q.1.2.1 q.1.2.2)
      ((unitIcc ×ˢ triDomain) ×ˢ univ) :=
    hL.continuousOn.comp continuous_fst.continuousOn fun q hq ↦ hq.1
  exact (continuous_invAntiderivPos hmu_lip.continuousOn hmu_pos).comp_continuousOn
    ((((contDiff_antiderivPos hmu_lip.continuousOn hmu_pos).continuous.comp
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousOn).sub
      (hsf_sub.sub continuous_snd.continuousOn))

end Papers.arxiv_2307_13195
