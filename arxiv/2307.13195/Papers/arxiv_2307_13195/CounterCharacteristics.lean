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

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counter-Convecting Characteristic Curves and Regularity

This module formalizes the counter-convecting characteristic family $(s_F, \chi, \zeta, \chi_0)$
from `arXiv:2307.13195v1`, Section 6, including $C^1$ regularity of the exit time $s_F$
(Lemma 5), continuity of $\chi_0, \chi, \zeta$ (Corollary 2), the starting-point inequality
$\chi_0(x, \xi) \le x$ (eq. (143)), and the integral power estimate on $\chi$ (eq. (141)).

## Main declarations

* `charTimeF`, `charCurveZeta`, `charCurveChi`, `charStartChi0`: counter-convecting
  characteristic exit time $s_F(x, \xi)$, curves $\zeta(s)$, $\chi(s)$, and foot $\chi_0(x, \xi)$.
* `contDiffOn_charTimeF`: Lemma 5, $C^1$ regularity of $s_F$ on $\mathcal{T}$.
* `continuousOn_charStartChi0`: Corollary 2, continuity of $\chi_0$ on
  $\mathcal{T}$.
* `continuousOn_charCurveChi`, `continuousOn_charCurveZeta`: joint continuity of $\chi$, $\zeta$.
* `integral_pow_le_of_deriv`, `integral_charCurveChi_pow_le`, `charStartChi0_le`: characteristic
  integral power bound (eq. (141) `\eqref{ineqchi}`) and foot inequality (eq. (143)
  `\eqref{Chi0<x}`).

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 6.1 (eqs. (91)–(97)): `charTimeF`, `charCurveZeta`, `charCurveChi`, `charStartChi0`.
  - Section 6.2 (Lemma 5 `\label{s_Fc0}`, Corollary 2 `\label{cor,Xi_0}`):
    `contDiffOn_charTimeF`, `continuousOn_charStartChi0`.
  - Section 6.3 (eqs. (141) `\eqref{ineqchi}`, (143) `\eqref{Chi0<x}`):
    `integral_charCurveChi_pow_le`, `charStartChi0_le`.

## Formalization Notes

None.
-/

public section

open Set MeasureTheory intervalIntegral

namespace Papers.arxiv_2307_13195

/-! ### Counter-Convecting Characteristic Curves $(s_F, \chi, \zeta, \chi_0)$ (Eqs. (91)–(97)) -/

/-- Characteristic exit time $s_F(x, \xi) = \int_0^\xi \mu(u)^{-1}\,du$ (`arXiv:2307.13195v1`,
eq. (91) and Lemma 5 `\label{s_Fc0}`). -/
noncomputable def charTimeF (mu : ℝ → ℝ) (_x ξ : ℝ) : ℝ :=
  antiderivPos mu ξ

theorem charTimeF_def (mu : ℝ → ℝ) :
    charTimeF mu = fun _ ξ ↦ antiderivPos mu ξ := by
  ext x ξ; rw [charTimeF]

theorem charTimeF_apply (mu : ℝ → ℝ) (x ξ : ℝ) :
    charTimeF mu x ξ = antiderivPos mu ξ := by
  rw [charTimeF]

/-- Counter-convecting characteristic curve $\zeta(s)$ solving $\dot{\zeta}(s) = \mu(\zeta(s))$
with $\zeta(0) = 0$ and $\zeta(s_F(x, \xi)) = \xi$ (`arXiv:2307.13195v1`, eqs. (93), (96)–(97)). -/
noncomputable def charCurveZeta (mu : ℝ → ℝ) (_x _ξ s : ℝ) : ℝ :=
  invAntiderivPos mu s

theorem charCurveZeta_def (mu : ℝ → ℝ) (x ξ : ℝ) :
    charCurveZeta mu x ξ = fun s ↦ invAntiderivPos mu s := by
  ext s; rw [charCurveZeta]

theorem charCurveZeta_apply (mu : ℝ → ℝ) (x ξ s : ℝ) :
    charCurveZeta mu x ξ s = invAntiderivPos mu s := by
  rw [charCurveZeta]

/-- Counter-convecting characteristic curve $\chi(s)$ solving $\dot{\chi}(s) = \mu(\chi(s))$
with $\chi(s_F(x, \xi)) = x$ (`arXiv:2307.13195v1`, eqs. (92), (94)–(95)). -/
noncomputable def charCurveChi (mu : ℝ → ℝ) (x ξ s : ℝ) : ℝ :=
  invAntiderivPos mu (antiderivPos mu x - charTimeF mu x ξ + s)

theorem charCurveChi_def (mu : ℝ → ℝ) (x ξ : ℝ) :
    charCurveChi mu x ξ = fun s ↦ invAntiderivPos mu (antiderivPos mu x - charTimeF mu x ξ + s) :=
  by ext s; rw [charCurveChi]

theorem charCurveChi_apply (mu : ℝ → ℝ) (x ξ s : ℝ) :
    charCurveChi mu x ξ s = invAntiderivPos mu (antiderivPos mu x - charTimeF mu x ξ + s) := by
  rw [charCurveChi]

/-- Initial spatial foot $\chi_0(x, \xi) = \chi(0)$ (`arXiv:2307.13195v1`, eqs. (92), (95)). -/
noncomputable def charStartChi0 (mu : ℝ → ℝ) (x ξ : ℝ) : ℝ :=
  charCurveChi mu x ξ 0

theorem charStartChi0_def (mu : ℝ → ℝ) :
    charStartChi0 mu = fun x ξ ↦ charCurveChi mu x ξ 0 := by
  ext x ξ; rw [charStartChi0]

theorem charStartChi0_apply (mu : ℝ → ℝ) (x ξ : ℝ) :
    charStartChi0 mu x ξ = charCurveChi mu x ξ 0 := by
  rw [charStartChi0]

theorem charTimeF_nonneg {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) :
    0 ≤ charTimeF mu x ξ := by
  rw [charTimeF_apply, ← antiderivPos_zero mu]
  exact (strictMono_antiderivPos hmu_cont hmu_pos).monotone hp.1

theorem charTimeF_le {mu : ℝ → ℝ} {M_mu : ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (hM_mu : ∀ u ∈ unitIcc, (mu u)⁻¹ ≤ M_mu)
    {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) :
    charTimeF mu x ξ ≤ M_mu * ξ := by
  rw [charTimeF_apply, antiderivPos_apply]
  have hcont_inv : Continuous (fun v ↦ (posExt mu v)⁻¹) :=
    (continuous_posExt hmu_cont hmu_pos).inv₀ fun v ↦ (posExt_pos mu v).ne'
  have hmono : (∫ v in (0 : ℝ)..ξ, (posExt mu v)⁻¹) ≤ ∫ _ in (0 : ℝ)..ξ, M_mu :=
    intervalIntegral.integral_mono_on hp.1 (hcont_inv.intervalIntegrable (μ := volume) 0 ξ)
      intervalIntegrable_const fun v hv ↦ by
      have hv_mem : v ∈ unitIcc := ⟨hv.1, hv.2.trans (hp.2.1.trans hp.2.2)⟩
      rw [posExt_eq_of_mem hmu_pos hv_mem]
      exact hM_mu v hv_mem
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  linarith

@[simp]
theorem charCurveZeta_zero {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) :
    charCurveZeta mu x ξ 0 = 0 := by
  rw [charCurveZeta_apply]
  exact invAntiderivPos_zero hmu_cont hmu_pos

@[simp]
theorem charCurveZeta_charTimeF {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) :
    charCurveZeta mu x ξ (charTimeF mu x ξ) = ξ := by
  rw [charCurveZeta_apply, charTimeF_apply]
  exact invAntiderivPos_antiderivPos hmu_cont hmu_pos ξ

@[simp]
theorem charCurveChi_zero (mu : ℝ → ℝ) (x ξ : ℝ) :
    charCurveChi mu x ξ 0 = charStartChi0 mu x ξ := by
  rw [charStartChi0_apply]

@[simp]
theorem charCurveChi_charTimeF {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) :
    charCurveChi mu x ξ (charTimeF mu x ξ) = x := by
  rw [charCurveChi_apply, sub_add_cancel]
  exact invAntiderivPos_antiderivPos hmu_cont hmu_pos x

theorem charCurveZeta_mem_unitIcc {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ s : ℝ} (hp : (x, ξ) ∈ triDomain)
    (hs : s ∈ Set.Icc 0 (charTimeF mu x ξ)) :
    charCurveZeta mu x ξ s ∈ unitIcc := by
  have hmono := (strictMono_invAntiderivPos hmu_cont hmu_pos).monotone
  refine ⟨?_, ?_⟩
  · rw [← charCurveZeta_zero hmu_cont hmu_pos x ξ, charCurveZeta_apply, charCurveZeta_apply]
    exact hmono hs.1
  · have hle := hmono hs.2
    rw [charTimeF_apply, invAntiderivPos_antiderivPos hmu_cont hmu_pos] at hle
    rw [charCurveZeta_apply]
    exact hle.trans (hp.2.1.trans hp.2.2)

theorem charCurveZeta_le_charCurveChi {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) (s : ℝ) :
    charCurveZeta mu x ξ s ≤ charCurveChi mu x ξ s := by
  rw [charCurveZeta_apply, charCurveChi_apply, charTimeF_apply]
  have hle := (strictMono_antiderivPos hmu_cont hmu_pos).monotone hp.2.1
  exact (strictMono_invAntiderivPos hmu_cont hmu_pos).monotone (by linarith)

theorem charCurveChi_le_fst {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x ξ : ℝ) {s : ℝ}
    (hs : s ≤ charTimeF mu x ξ) :
    charCurveChi mu x ξ s ≤ x := by
  rw [charCurveChi_apply]
  have hle := (strictMono_invAntiderivPos hmu_cont hmu_pos).monotone
    (by linarith : antiderivPos mu x - charTimeF mu x ξ + s ≤ antiderivPos mu x)
  rwa [invAntiderivPos_antiderivPos hmu_cont hmu_pos] at hle

theorem charCurveChi_mem_unitIcc {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ s : ℝ} (hp : (x, ξ) ∈ triDomain)
    (hs : s ∈ Set.Icc 0 (charTimeF mu x ξ)) :
    charCurveChi mu x ξ s ∈ unitIcc :=
  ⟨(charCurveZeta_mem_unitIcc hmu_cont hmu_pos hp hs).1.trans
    (charCurveZeta_le_charCurveChi hmu_cont hmu_pos hp s),
    (charCurveChi_le_fst hmu_cont hmu_pos x ξ hs.2).trans hp.2.2⟩

theorem charCurve_pair_mem_triDomain {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ s : ℝ} (hp : (x, ξ) ∈ triDomain)
    (hs : s ∈ Set.Icc 0 (charTimeF mu x ξ)) :
    (charCurveChi mu x ξ s, charCurveZeta mu x ξ s) ∈ triDomain :=
  ⟨(charCurveZeta_mem_unitIcc hmu_cont hmu_pos hp hs).1,
    charCurveZeta_le_charCurveChi hmu_cont hmu_pos hp s,
    (charCurveChi_mem_unitIcc hmu_cont hmu_pos hp hs).2⟩

theorem hasDerivAt_charCurveZeta {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ s : ℝ} (hp : (x, ξ) ∈ triDomain)
    (hs : s ∈ Set.Icc 0 (charTimeF mu x ξ)) :
    HasDerivAt (charCurveZeta mu x ξ) (mu (charCurveZeta mu x ξ s)) s := by
  have hmem := charCurveZeta_mem_unitIcc hmu_cont hmu_pos hp hs
  rw [charCurveZeta_apply] at hmem ⊢
  rw [charCurveZeta_def]
  have hd := hasDerivAt_invAntiderivPos hmu_cont hmu_pos s
  rwa [posExt_eq_of_mem hmu_pos hmem] at hd

theorem hasDerivAt_charCurveChi {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ s : ℝ} (hp : (x, ξ) ∈ triDomain)
    (hs : s ∈ Set.Icc 0 (charTimeF mu x ξ)) :
    HasDerivAt (charCurveChi mu x ξ) (mu (charCurveChi mu x ξ s)) s := by
  have hmem := charCurveChi_mem_unitIcc hmu_cont hmu_pos hp hs
  rw [charCurveChi_apply] at hmem ⊢
  rw [charCurveChi_def]
  have hcomp := (hasDerivAt_invAntiderivPos hmu_cont hmu_pos
    (antiderivPos mu x - charTimeF mu x ξ + s)).comp s ((hasDerivAt_id s).const_add _)
  simp only [mul_one] at hcomp
  rwa [posExt_eq_of_mem hmu_pos hmem] at hcomp

/-- Starting-point inequality $\chi_0(x, \xi) \le x$ (`arXiv:2307.13195v1`, eq. (143)
`\eqref{Chi0<x}`). -/
theorem charStartChi0_le {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) :
    charStartChi0 mu x ξ ≤ x := by
  rw [charStartChi0_apply]
  exact charCurveChi_le_fst hmu_cont hmu_pos x ξ (charTimeF_nonneg hmu_cont hmu_pos hp)

theorem charStartChi0_nonneg {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) :
    0 ≤ charStartChi0 mu x ξ := by
  rw [charStartChi0_apply]
  exact (charCurveChi_mem_unitIcc hmu_cont hmu_pos hp
    ⟨le_rfl, charTimeF_nonneg hmu_cont hmu_pos hp⟩).1

theorem charStartChi0_mem_unitIcc {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) :
    charStartChi0 mu x ξ ∈ unitIcc :=
  ⟨charStartChi0_nonneg hmu_cont hmu_pos hp, (charStartChi0_le hmu_cont hmu_pos hp).trans hp.2.2⟩

/-- **Lemma 5** (`\label{s_Fc0}`, `arXiv:2307.13195v1` Section 6.2): For positive continuous
$\mu$, $(x, \xi) \in \mathcal{T} \mapsto s_F(x, \xi)$ is $C^1$. -/
theorem contDiffOn_charTimeF {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ charTimeF mu p.1 p.2) triDomain := by
  simp only [charTimeF_apply]
  exact ((contDiff_antiderivPos hmu_cont hmu_pos).comp contDiff_snd).contDiffOn

theorem continuousOn_charTimeF {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ charTimeF mu p.1 p.2) triDomain :=
  (contDiffOn_charTimeF hmu_cont hmu_pos).continuousOn

/-- **Corollary 2** (`\label{cor,Xi_0}`, `arXiv:2307.13195v1` Section 6.2): For positive
continuous $\mu$, $(x, \xi) \in \mathcal{T} \mapsto \chi_0(x, \xi)$ is continuous. -/
theorem continuousOn_charStartChi0 {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ charStartChi0 mu p.1 p.2) triDomain := by
  simp only [charStartChi0_apply, charCurveChi_apply, charTimeF_apply, add_zero]
  have h1 := (contDiff_antiderivPos hmu_cont hmu_pos).continuous
  have h2 := continuous_invAntiderivPos hmu_cont hmu_pos
  exact (h2.comp ((h1.comp continuous_fst).sub (h1.comp continuous_snd))).continuousOn

theorem continuousOn_charCurveChi {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ charCurveChi mu q.1.1 q.1.2 q.2)
      (triDomain ×ˢ univ) := by
  simp only [charCurveChi_apply, charTimeF_apply]
  have h1 := (contDiff_antiderivPos hmu_cont hmu_pos).continuous
  have h2 := continuous_invAntiderivPos hmu_cont hmu_pos
  exact (h2.comp (((h1.comp (continuous_fst.comp continuous_fst)).sub
    (h1.comp (continuous_snd.comp continuous_fst))).add continuous_snd)).continuousOn

theorem continuousOn_charCurveZeta {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ charCurveZeta mu q.1.1 q.1.2 q.2)
      (triDomain ×ˢ univ) := by
  simp only [charCurveZeta_apply]
  exact ((continuous_invAntiderivPos hmu_cont hmu_pos).comp continuous_snd).continuousOn

/-- Generic power integral bound along any characteristic $\gamma$ satisfying
$\dot{\gamma}(s) = \mu(\gamma(s))$ on $[0, T]$ with $\gamma(T) = x$. -/
theorem integral_pow_le_of_deriv {mu : ℝ → ℝ} {M_mu T x : ℝ} {γ : ℝ → ℝ}
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    (hM_mu : ∀ u ∈ unitIcc, (mu u)⁻¹ ≤ M_mu)
    (hT : 0 ≤ T) (hγ_mem : ∀ s ∈ Set.Icc 0 T, γ s ∈ unitIcc)
    (hγ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt γ (mu (γ s)) s)
    (hγ_T : γ T = x) (m : ℕ) :
    (∫ s in (0 : ℝ)..T, γ s ^ m) ≤ M_mu * (x ^ (m + 1) / (m + 1)) := by
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun s hs ↦
    (hγ_deriv s hs).continuousAt.continuousWithinAt
  have hprod_cont : ContinuousOn (fun s ↦ γ s ^ m * mu (γ s)) (Set.Icc 0 T) :=
    (hγ_cont.pow m).mul (hmu_cont.comp hγ_cont hγ_mem)
  have hM_nn : 0 ≤ M_mu :=
    (inv_nonneg.2 (hmu_pos 0 ⟨le_rfl, zero_le_one⟩).le).trans (hM_mu 0 ⟨le_rfl, zero_le_one⟩)
  have hpt : ∀ s ∈ Set.Icc 0 T, γ s ^ m ≤ M_mu * (γ s ^ m * mu (γ s)) := by
    intro s hs
    have hmem := hγ_mem s hs
    have hmupos := hmu_pos _ hmem
    have h1 : 1 ≤ M_mu * mu (γ s) := by
      have hmul := mul_le_mul_of_nonneg_right (hM_mu _ hmem) hmupos.le
      rwa [inv_mul_cancel₀ hmupos.ne'] at hmul
    calc γ s ^ m = γ s ^ m * 1 := by ring
      _ ≤ γ s ^ m * (M_mu * mu (γ s)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hmem.1 m)
      _ = M_mu * (γ s ^ m * mu (γ s)) := by ring
  have hmono : (∫ s in (0 : ℝ)..T, γ s ^ m) ≤
      ∫ s in (0 : ℝ)..T, (M_mu * (γ s ^ m * mu (γ s))) :=
    intervalIntegral.integral_mono_on hT ((hγ_cont.pow m).intervalIntegrable_of_Icc hT)
      ((hprod_cont.const_mul M_mu).intervalIntegrable_of_Icc hT) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hftc : (∫ s in (0 : ℝ)..T, γ s ^ m * mu (γ s)) =
      γ T ^ (m + 1) / (m + 1) - γ 0 ^ (m + 1) / (m + 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ γ s ^ (m + 1) / (m + 1)) (fun s hs ↦ ?_)
      (hprod_cont.intervalIntegrable_of_Icc hT)
    rw [Set.uIcc_of_le hT] at hs
    have hd := ((hγ_deriv s hs).pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert hd using 1
    · ext1; simp
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [hne]
  rw [hftc, hγ_T] at hmono
  have h0_nn : 0 ≤ γ 0 ^ (m + 1) / (m + 1) :=
    div_nonneg (pow_nonneg (hγ_mem 0 ⟨le_rfl, hT⟩).1 _) (by positivity)
  exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hM_nn)

/-- Characteristic integral power bound (`arXiv:2307.13195v1`, eq. (141) `\eqref{ineqchi}`):
$\int_0^{s_F(x, \xi)} \chi(s)^m\,ds \le M_\mu \frac{x^{m + 1}}{m + 1}$. -/
theorem integral_charCurveChi_pow_le {mu : ℝ → ℝ} {M_mu : ℝ}
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    (hM_mu : ∀ u ∈ unitIcc, (mu u)⁻¹ ≤ M_mu)
    {x ξ : ℝ} (hp : (x, ξ) ∈ triDomain) (m : ℕ) :
    (∫ s in (0 : ℝ)..charTimeF mu x ξ, charCurveChi mu x ξ s ^ m) ≤
      M_mu * (x ^ (m + 1) / (m + 1)) :=
  integral_pow_le_of_deriv hmu_cont hmu_pos hM_mu (charTimeF_nonneg hmu_cont hmu_pos hp)
    (fun _ hs ↦ charCurveChi_mem_unitIcc hmu_cont hmu_pos hp hs)
    (fun _ hs ↦ hasDerivAt_charCurveChi hmu_cont hmu_pos hp hs)
    (charCurveChi_charTimeF hmu_cont hmu_pos x ξ) m

end Papers.arxiv_2307_13195
