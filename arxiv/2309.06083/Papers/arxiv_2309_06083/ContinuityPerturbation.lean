/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béla Nagy and Szilárd Gy. Révész, "On the weighted trigonometric Bojanov-Chebyshev extremal
problem", arXiv:2309.06083 (arXiv:2309.06083v1), https://arxiv.org/abs/2309.06083v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2309_06083/README.md. -/

public import PaperLib.Analysis.SumOfTranslates.Comparison
public import PaperLib.Analysis.SumOfTranslates.Defs

import PaperLib.Analysis.SumOfTranslates.Continuity
import PaperLib.Analysis.SumOfTranslates.Perturbation
import PaperLib.Analysis.SumOfTranslates.TorusContinuity
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Instances.EReal

/-!
# Continuity and Perturbation Results for Toroidal Sum of Translates

This module formalizes Sections 3 and 4 of Nagy and Révész (`arXiv:2309.06083v1`):

1. **Continuity results (Section 3)**: real-valued continuity of `intervalMaxSup` on $[0, 1]^n$
   (`intervalMaxSup_continuousOn`, `lem:mbarcont`) and of `torusMaxSup` on $\mathbb{T}^n$
   (`torusMaxSup_continuous`, `prop:molstarcontinuous`), repaired continuity and upper
   semicontinuity of `torusArcMax` on $\overline{L} \setminus \Delta$ and for $n = 1$
   (`torusArcMax_continuousOn_of_singular`, `torusArcMax_continuousOn_of_continuous`,
   `torusArcMax_upperSemicontinuousOn`, `prop:mjstarcont`), everywhere continuity of `torusMaxInf`
   for singular kernels (`torusMaxInf_continuousOn_of_singular`), and the Section 3
   discontinuous-field example (`discontinuousField_torusArcMax_not_continuous`).
2. **Perturbation and comparison lemmas (Section 4)**: `widening_lemma_le`, `widening_lemma_lt`,
   `shortening_lemma_ge`, `shortening_lemma_gt` (`lem:widening`), `trivial_comparison_usc`,
   `trivial_comparison_continuousOn` (`lem:trivi-comprehensive`), repaired
   `gen_max_perturbation_torus` (`lem:gen-max-perturbation`), and the open-simplex perturbation
   corollary `gen_max_perturbation_torus_open`.

## Main declarations

* `Papers.arxiv_2309_06083.intervalMaxSup_continuousOn`,
  `Papers.arxiv_2309_06083.torusMaxSup_continuous`,
  `Papers.arxiv_2309_06083.torusArcMax_continuousOn_of_singular`,
  `Papers.arxiv_2309_06083.torusArcMax_continuousOn_of_continuous`,
  `Papers.arxiv_2309_06083.torusArcMax_upperSemicontinuousOn`,
  `Papers.arxiv_2309_06083.torusArcMax_continuousOn_of_one_of_singular`,
  `Papers.arxiv_2309_06083.torusArcMax_continuousOn_of_one_of_continuous`,
  `Papers.arxiv_2309_06083.torusArcMax_upperSemicontinuousOn_of_one`,
  `Papers.arxiv_2309_06083.torusMaxInf_continuousOn_of_singular`,
  `Papers.arxiv_2309_06083.discontExField`,
  `Papers.arxiv_2309_06083.discontinuousField_torusArcMax_not_continuous`.
* `Papers.arxiv_2309_06083.widening_lemma_le`, `Papers.arxiv_2309_06083.widening_lemma_lt`,
  `Papers.arxiv_2309_06083.shortening_lemma_ge`,
  `Papers.arxiv_2309_06083.shortening_lemma_gt`,
  `Papers.arxiv_2309_06083.trivial_comparison_usc`,
  `Papers.arxiv_2309_06083.trivial_comparison_continuousOn`,
  `Papers.arxiv_2309_06083.gen_max_perturbation_torus`,
  `Papers.arxiv_2309_06083.gen_max_perturbation_torus_open`.

## Source correspondence

* `main.tex` (`arXiv:2309.06083v1`): `lem:mbarcont`,
  `prop:molstarcontinuous`, repaired `prop:mjstarcont`, Section 3 Example, `lem:widening`,
  `lem:trivi-comprehensive`, repaired `lem:gen-max-perturbation`, and Section 4 Corollary.

## Formalization Notes

* In `arXiv:2309.06083v1`, `prop:mjstarcont` (all three parts) omits the diagonal exclusion
  $\overline{L} \setminus \Delta$ for $n \ge 2$, and `lem:gen-max-perturbation` claims strict
  pointwise inequalities whenever $J(t) \ne -\infty$ instead of when $F(\cdot, t) \ne -\infty$;
  both statements are formalized in their repaired forms here, with compiling counterexamples in
  `Papers.arxiv_2309_06083.Errata`.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2309_06083

/-! ### Positive scalar multiples of kernels -/

private theorem ereal_toReal_coe_mul_eq {c : ℝ} {x : EReal} (hc : 0 ≤ c) :
    ((c : EReal) * x).toReal = c * x.toReal := by
  rcases eq_or_ne x ⊥ with rfl | hnb
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · simp [EReal.coe_mul_bot_of_pos hc_pos]
  · rcases eq_or_ne x ⊤ with rfl | hnt
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simp
      · simp [EReal.coe_mul_top_of_pos hc_pos]
    · have hx : x = (x.toReal : EReal) := (EReal.coe_toReal hnt hnb).symm
      conv_lhs => rw [hx, ← EReal.coe_mul, EReal.toReal_coe]

private theorem isKernelFun_const_mul {c : ℝ} (hc : 0 < c) {K : ℝ → EReal}
    (hK : SumOfTranslates.IsKernelFun K) :
    SumOfTranslates.IsKernelFun (fun s ↦ (c : EReal) * K s) where
  ne_top t ht := (EReal.mul_ne_top _ _).mpr
    ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (EReal.coe_nonneg.mpr hc.le),
     Or.inl (EReal.coe_ne_top _), Or.inr (hK.ne_top t ht)⟩
  ne_bot_neg t ht := by
    have hcoe : K t = ((K t).toReal : EReal) :=
      (EReal.coe_toReal (hK.ne_top t ⟨ht.1.le, ht.2.le.trans zero_le_one⟩)
        (hK.ne_bot_neg t ht)).symm
    rw [hcoe, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  ne_bot_pos t ht := by
    have hcoe : K t = ((K t).toReal : EReal) :=
      (EReal.coe_toReal (hK.ne_top t ⟨by linarith [ht.1], ht.2.le⟩) (hK.ne_bot_pos t ht)).symm
    rw [hcoe, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  concave_neg :=
    (hK.concave_neg.smul hc.le).congr fun t _ ↦ (ereal_toReal_coe_mul_eq hc.le).symm
  concave_pos :=
    (hK.concave_pos.smul hc.le).congr fun t _ ↦ (ereal_toReal_coe_mul_eq hc.le).symm
  continuousAt_zero := EReal.Tendsto.const_mul hK.continuousAt_zero
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  continuousWithinAt_neg_one := EReal.Tendsto.const_mul hK.continuousWithinAt_neg_one
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  continuousWithinAt_one := EReal.Tendsto.const_mul hK.continuousWithinAt_one
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

private theorem isPeriodicKernel_const_mul {c : ℝ} (hc : 0 < c) {K : ℝ → EReal}
    (hK : SumOfTranslates.IsPeriodicKernel K) :
    SumOfTranslates.IsPeriodicKernel (fun s ↦ (c : EReal) * K s) :=
  ⟨isKernelFun_const_mul hc hK.1, fun s ↦ by dsimp only; rw [hK.2 s]⟩

private theorem isSingularKernel_const_mul {c : ℝ} (hc : 0 < c) {K : ℝ → EReal}
    (hKs : SumOfTranslates.IsSingularKernel K) :
    SumOfTranslates.IsSingularKernel (fun s ↦ (c : EReal) * K s) := by
  rw [SumOfTranslates.isSingularKernel_iff] at hKs ⊢
  rw [hKs, EReal.coe_mul_bot_of_pos hc]

/-! ### Continuity results and discontinuous-field example -/

/-- For positive weights $\nu_j > 0$, a kernel function $K$, and an $n$-field function $J$ on
$[0, 1]$, the interval global maximum $\overline{m}$ is real-valued and continuous on
$[0, 1]^n$. -/
theorem intervalMaxSup_continuousOn {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsKernelFun K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsFieldFunOnIcc n J) :
    ContinuousOn
      (fun x ↦
        (SumOfTranslates.intervalMaxSup (fun j s ↦ (ν j : EReal) * K s) J x).toReal)
      (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  have hKν : ∀ j, SumOfTranslates.IsKernelFun (Kν j) :=
    fun j ↦ isKernelFun_const_mul (hν j) hK
  refine EReal.continuousOn_toReal.comp (SumOfTranslates.continuousOn_intervalMaxSup hKν hJ)
    fun x hx ↦ ?_
  have hx' : ∀ j, x j ∈ Icc (0 : ℝ) 1 := fun j ↦ hx j trivial
  rintro (hbot | htop)
  · exact SumOfTranslates.intervalMaxSup_ne_bot hKν hJ hx' hbot
  · exact SumOfTranslates.intervalMaxSup_ne_top hKν hJ.1 hx' htop

/-- For positive weights $\nu_j > 0$, a $1$-periodic kernel $K$, and a $1$-periodic $n$-field
$J$, the torus global maximum $\overline{m}^*$ is finite and continuous on $\mathbb{T}^n$. -/
theorem torusMaxSup_continuous {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsPeriodicFieldFun n J) :
    Continuous (fun y ↦
      (SumOfTranslates.torusMaxSup (fun j s ↦ (ν j : EReal) * K s) J y).toReal) := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  have hKν : ∀ j, SumOfTranslates.IsPeriodicKernel (Kν j) :=
    fun j ↦ isPeriodicKernel_const_mul (hν j) hK
  refine EReal.continuousOn_toReal.comp_continuous (SumOfTranslates.continuous_torusMaxSup hKν hJ)
    fun y ↦ ?_
  rintro (hbot | htop)
  · exact SumOfTranslates.torusMaxSup_ne_bot hKν hJ y hbot
  · exact SumOfTranslates.torusMaxSup_ne_top hKν hJ.2.1 y htop

/-- When $K_0, \dots, K_{n-1}$ are singular $1$-periodic kernels and $J$ is a $1$-periodic
$n$-field, every arc maximum $m_k^*$ is extended continuous on $\overline{L} \setminus \Delta$. -/
theorem torusArcMax_continuousOn_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j))
    (hKs : ∀ j, SumOfTranslates.IsSingularKernel (K j))
    (hJ : SumOfTranslates.IsPeriodicFieldFun n J) (k : Fin n) :
    ContinuousOn (fun y ↦ SumOfTranslates.torusArcMax K J y k)
      (SumOfTranslates.closedTorusSimplex n \ SumOfTranslates.torusDiag n) :=
  SumOfTranslates.continuousOn_torusArcMax_of_singular hK hKs hJ.1 hJ.2.1 k

/-- When $K_0, \dots, K_{n-1}$ are $1$-periodic kernels and $J$ is an extended continuous
$1$-periodic $n$-field, every arc maximum $m_k^*$ is extended continuous on
$\overline{L} \setminus \Delta$. -/
theorem torusArcMax_continuousOn_of_continuous {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j))
    (hJ : SumOfTranslates.IsPeriodicFieldFun n J) (hJc : Continuous J) (k : Fin n) :
    ContinuousOn (fun y ↦ SumOfTranslates.torusArcMax K J y k)
      (SumOfTranslates.closedTorusSimplex n \ SumOfTranslates.torusDiag n) :=
  SumOfTranslates.continuousOn_torusArcMax_of_continuous hK hJ.1 hJ.ne_top hJc k

/-- When $K_0, \dots, K_{n-1}$ are $1$-periodic kernels and $J$ is an upper semicontinuous
$1$-periodic $n$-field, every arc maximum $m_k^*$ is upper semicontinuous on
$\overline{L} \setminus \Delta$. -/
theorem torusArcMax_upperSemicontinuousOn {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j))
    (hJ : SumOfTranslates.IsPeriodicFieldFun n J) (hJusc : UpperSemicontinuous J) (k : Fin n) :
    UpperSemicontinuousOn (fun y ↦ SumOfTranslates.torusArcMax K J y k)
      (SumOfTranslates.closedTorusSimplex n \ SumOfTranslates.torusDiag n) :=
  SumOfTranslates.upperSemicontinuousOn_torusArcMax_of_upperSemicontinuousOn
    hK hJ.1 hJ.ne_top hJusc k

/-- For $n = 1$, when $K_0$ is a singular $1$-periodic kernel and $J$ is a $1$-periodic $1$-field,
$m_0^*$ is extended continuous on all of `closedTorusSimplex 1`. -/
theorem torusArcMax_continuousOn_of_one_of_singular
    {K : Fin 1 → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j))
    (hKs : ∀ j, SumOfTranslates.IsSingularKernel (K j))
    (hJ : SumOfTranslates.IsPeriodicFieldFun 1 J) (k : Fin 1) :
    ContinuousOn (fun y ↦ SumOfTranslates.torusArcMax K J y k)
      (SumOfTranslates.closedTorusSimplex 1) :=
  SumOfTranslates.continuousOn_torusArcMax_of_one_of_singular hK hKs hJ.1 hJ.2.1 k

/-- For $n = 1$, when $K_0$ is a $1$-periodic kernel and $J$ is an extended continuous
$1$-periodic $1$-field, $m_0^*$ is extended continuous on all of `closedTorusSimplex 1`. -/
theorem torusArcMax_continuousOn_of_one_of_continuous
    {K : Fin 1 → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j))
    (hJ : SumOfTranslates.IsPeriodicFieldFun 1 J) (hJc : Continuous J) (k : Fin 1) :
    ContinuousOn (fun y ↦ SumOfTranslates.torusArcMax K J y k)
      (SumOfTranslates.closedTorusSimplex 1) :=
  SumOfTranslates.continuousOn_torusArcMax_of_one_of_continuous hK hJ.1 hJ.ne_top hJc k

/-- For $n = 1$, when $K_0$ is a $1$-periodic kernel and $J$ is an upper semicontinuous
$1$-periodic $1$-field, $m_0^*$ is upper semicontinuous on all of `closedTorusSimplex 1`. -/
theorem torusArcMax_upperSemicontinuousOn_of_one
    {K : Fin 1 → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j))
    (hJ : SumOfTranslates.IsPeriodicFieldFun 1 J) (hJusc : UpperSemicontinuous J) (k : Fin 1) :
    UpperSemicontinuousOn (fun y ↦ SumOfTranslates.torusArcMax K J y k)
      (SumOfTranslates.closedTorusSimplex 1) :=
  SumOfTranslates.upperSemicontinuousOn_torusArcMax_of_one hK hJ.1 hJ.ne_top hJusc k

/-- Continuity of `torusMaxInf` everywhere on $\overline{L}$ (including along $\Delta$) for
singular $1$-periodic kernels and a $1$-periodic $n$-field $J$. -/
theorem torusMaxInf_continuousOn_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j))
    (hKs : ∀ j, SumOfTranslates.IsSingularKernel (K j))
    (hJ : SumOfTranslates.IsPeriodicFieldFun n J) :
    ContinuousOn (SumOfTranslates.torusMaxInf K J) (SumOfTranslates.closedTorusSimplex n) :=
  SumOfTranslates.continuousOn_torusMaxInf_of_singular hK hKs hJ.1 hJ.2.1

/-- Explicit discontinuous $1$-periodic $2$-field: $J(t) = 0$ when $t \equiv 1/2 \pmod 1$ and
$J(t) = -1$ otherwise. -/
@[expose] def discontExField (t : ℝ) : EReal :=
  if (t : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) then 0 else -1

/-- Definitional formula for `discontExField`. -/
@[simp, grind =]
theorem discontExField_apply (t : ℝ) :
    discontExField t = if (t : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) then 0 else -1 :=
  rfl

/-- `discontExField` is a $1$-periodic $2$-field function. -/
theorem isPeriodicFieldFun_discontExField :
    SumOfTranslates.IsPeriodicFieldFun 2 discontExField := by
  rw [SumOfTranslates.isPeriodicFieldFun_def]
  refine ⟨fun t ↦ by
      simp only [discontExField_apply, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero],
    ⟨0, fun t ↦ by dsimp [discontExField]; split_ifs <;> norm_num⟩,
    ⟨{0, 1 / 4, 1 / 2}, fun t ht ↦ ?_, by norm_num⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;>
    exact ⟨by norm_num, by dsimp [discontExField]; split_ifs <;> decide⟩

private theorem torusArc_two_diag_zero (x : UnitAddCircle) :
    SumOfTranslates.torusArc (fun _ : Fin 2 ↦ x) 0 = {x} := by
  classical
  have hdef : SumOfTranslates.torusArc (fun _ : Fin 2 ↦ x) 0 =
      if (2 : ℕ) = 1 then univ else if (fun _ : Fin 2 ↦ x) ∈ SumOfTranslates.torusDiag 2 then
        if (0 : Fin 2).val + 1 = 2 then univ else {x}
      else SumOfTranslates.torusClosedArc x x := rfl
  have hd : (fun _ : Fin 2 ↦ x) ∈ SumOfTranslates.torusDiag 2 := fun _ _ ↦ rfl
  simp only [hdef, hd]
  split_ifs <;> simp_all

/-- When $K$ is a $1$-periodic kernel and $J$ is $1$-periodic, $m_0^*$ equals $J(x) + 2 K(0)$ along
the diagonal $(x, x)$, so for $K \equiv 0$ and `discontExField`, $m_0^*$ is discontinuous on $L$
at $(0, 1/2)$. -/
theorem discontinuousField_torusArcMax_not_continuous :
    (∀ (K : ℝ → EReal) (J : ℝ → EReal),
      SumOfTranslates.IsPeriodicKernel K → Function.Periodic J 1 → ∀ x : ℝ,
      SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ K) J
        (fun _ : Fin 2 ↦ (x : UnitAddCircle)) 0 = J x + (K 0 + K 0)) ∧
    ¬ ContinuousOn
      (fun y ↦
        SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ (0 : ℝ → EReal)) discontExField y 0)
      (SumOfTranslates.openTorusSimplex 2) := by
  refine ⟨fun K J hK hJ x ↦ ?_, fun hcont ↦ ?_⟩
  · have harc := torusArc_two_diag_zero (x : UnitAddCircle)
    rw [SumOfTranslates.torusArcMax_def, harc, iSup_singleton,
      SumOfTranslates.torusSumTranslates_apply, SumOfTranslates.torusPureSumTranslates_apply,
      SumOfTranslates.torusFun_coe_of_periodic hJ, Fin.sum_univ_two, sub_self,
      show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by rfl,
      SumOfTranslates.torusFun_coe_of_periodic hK.2]
  · let y₀ : Fin 2 → UnitAddCircle := fun i ↦ if i = 0 then 0 else ((1 / 2 : ℝ) : UnitAddCircle)
    have hy₀ : y₀ ∈ SumOfTranslates.openTorusSimplex 2 := by
      refine SumOfTranslates.mem_openTorusSimplex_iff.mpr
        ⟨fun i ↦ if i = 0 then 0 else 1 / 2, ?_, fun i ↦ by fin_cases i <;> simp [y₀]⟩
      rw [SumOfTranslates.mem_openLiftedCyclicSimplex_iff]
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
        fun _ ↦ by norm_num⟩
    have hy₀_val :
        SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ (0 : ℝ → EReal)) discontExField y₀ 0 = 0 := by
      have harc : ((1 / 2 : ℝ) : UnitAddCircle) ∈ SumOfTranslates.torusArc y₀ 0 := by
        have hnd : y₀ ∉ SumOfTranslates.torusDiag 2 := fun hd ↦ by
          have h0 :=
            (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp
              (hd 0 1).symm
          norm_num at h0
        rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd,
          SumOfTranslates.torusClosedArc_def]
        have hcut_inv : SumOfTranslates.torusCutInv (y₀ 0) (y₀ 1) = 1 / 2 := by
          have h0 : y₀ 0 = 0 := rfl
          have h1 : y₀ 1 = ((1 / 2 : ℝ) : UnitAddCircle) := rfl
          rw [h0, h1, SumOfTranslates.torusCutInv_def, sub_zero,
            SumOfTranslates.torusLift0_coe_of_mem (by norm_num)]
        rw [show (0 + 1 : Fin 2) = 1 from rfl, hcut_inv]
        exact ⟨1 / 2, by norm_num, by simp [SumOfTranslates.torusCut_apply, y₀]⟩
      refine le_antisymm ?_ ?_
      · rw [SumOfTranslates.torusArcMax_def]
        refine iSup₂_le fun t _ ↦ ?_
        have hpure0 :
            SumOfTranslates.torusPureSumTranslates (fun _ : Fin 2 ↦ (0 : ℝ → EReal)) y₀ t = 0 := by
          simp [SumOfTranslates.torusPureSumTranslates_apply, SumOfTranslates.torusFun_def]
        rw [SumOfTranslates.torusSumTranslates_apply, hpure0, add_zero,
          SumOfTranslates.torusFun_def]
        dsimp [discontExField]; split_ifs <;> norm_num
      · refine le_trans ?_ (le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusSumTranslates
          (fun _ ↦ (0 : ℝ → EReal)) discontExField y₀ t) ((1 / 2 : ℝ) : UnitAddCircle) harc)
        simp [SumOfTranslates.torusFun_def, discontExField_apply]
    let d : ℕ → ℝ := fun m ↦ 1 / 2 - 1 / ((m : ℝ) + 4)
    have hd_pos : ∀ m, 0 < d m := fun m ↦ by
      have h2 : (2 : ℝ) < (m : ℝ) + 4 := by linarith
      have hlt : 1 / ((m : ℝ) + 4) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h2
      dsimp [d]; linarith
    have hd_lt : ∀ m, d m < 1 / 2 := fun m ↦ by
      have hinv : 0 < 1 / ((m : ℝ) + 4) := by positivity
      dsimp [d]; linarith
    let yseq : ℕ → Fin 2 → UnitAddCircle :=
      fun m i ↦ if i = 0 then 0 else (d m : UnitAddCircle)
    have hyseq_open : ∀ m, yseq m ∈ SumOfTranslates.openTorusSimplex 2 := fun m ↦ by
      refine SumOfTranslates.mem_openTorusSimplex_iff.mpr
        ⟨fun i ↦ if i = 0 then 0 else d m, ?_, fun i ↦ by fin_cases i <;> simp [yseq]⟩
      rw [SumOfTranslates.mem_openLiftedCyclicSimplex_iff]
      refine ⟨fun i j hij ↦ by
          (fin_cases i <;> fin_cases j <;> simp at hij ⊢); linarith [hd_pos m],
        fun _ ↦ by simp; linarith [hd_lt m]⟩
    have hyseq_val : ∀ m,
        SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ (0 : ℝ → EReal)) discontExField
          (yseq m) 0 = -1 := fun m ↦ by
      have hnd : yseq m ∉ SumOfTranslates.torusDiag 2 := fun hd ↦ by
        have h0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico
          ⟨(hd_pos m).le, by linarith [hd_lt m]⟩).mp (hd 0 1).symm
        linarith [hd_pos m]
      have hcut_inv : SumOfTranslates.torusCutInv (yseq m 0) (yseq m 1) = d m := by
        have h0 : yseq m 0 = 0 := rfl
        have h1 : yseq m 1 = (d m : UnitAddCircle) := rfl
        rw [h0, h1, SumOfTranslates.torusCutInv_def, sub_zero,
          SumOfTranslates.torusLift0_coe_of_mem ⟨(hd_pos m).le, by linarith [hd_lt m]⟩]
      rw [SumOfTranslates.torusArcMax_def,
        SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd,
        SumOfTranslates.torusClosedArc_def, show (0 + 1 : Fin 2) = 1 from rfl, hcut_inv]
      refine le_antisymm (iSup₂_le fun t ht ↦ ?_) ?_
      · obtain ⟨s, hs, rfl⟩ := ht
        have hne_half :
            SumOfTranslates.torusCut (yseq m 0) s ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
          intro heq
          have h0 : yseq m 0 = 0 := rfl
          rw [h0, SumOfTranslates.torusCut_apply, add_zero] at heq
          have heq' := (AddCircle.coe_eq_coe_iff_of_mem_Ico
            ⟨hs.1, by linarith [hs.2, hd_lt m]⟩
            (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 (0 + 1))).mp heq
          linarith [hs.2, hd_lt m]
        have hJ_neg : SumOfTranslates.torusFun discontExField
            (SumOfTranslates.torusCut (yseq m 0) s) = -1 := by
          rw [SumOfTranslates.torusFun_def]
          dsimp [discontExField]
          rw [ite_eq_right (fun hcoe ↦ hne_half (by rwa [SumOfTranslates.coe_torusLift0] at hcoe))]
        have hpure0 :
            SumOfTranslates.torusPureSumTranslates (fun _ : Fin 2 ↦ (0 : ℝ → EReal))
              (yseq m) (SumOfTranslates.torusCut (yseq m 0) s) = 0 := by
          simp [SumOfTranslates.torusPureSumTranslates_apply, SumOfTranslates.torusFun_def]
        rw [SumOfTranslates.torusSumTranslates_apply, hpure0, add_zero, hJ_neg]
      · refine le_trans ?_ (le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusSumTranslates
          (fun _ ↦ (0 : ℝ → EReal)) discontExField (yseq m) t) (yseq m 0)
          ⟨0, by simp [(hd_pos m).le], by simp [SumOfTranslates.torusCut_apply]⟩)
        have h0 : yseq m 0 = ((0 : ℝ) : UnitAddCircle) := rfl
        have hne_half : ((0 : ℝ) : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun heq ↦ by
          have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))
            (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 (0 + 1))).mp heq
          norm_num at this
        have hpure0 :
            SumOfTranslates.torusPureSumTranslates (fun _ : Fin 2 ↦ (0 : ℝ → EReal))
              (yseq m) (yseq m 0) = 0 := by
          simp [SumOfTranslates.torusPureSumTranslates_apply, SumOfTranslates.torusFun_def]
        rw [SumOfTranslates.torusSumTranslates_apply, hpure0, add_zero, h0,
          SumOfTranslates.torusFun_coe_of_periodic isPeriodicFieldFun_discontExField.1,
          discontExField_apply, ite_eq_right (fun h ↦ False.elim (hne_half h))]
    have hyseq_tendsto : Tendsto yseq atTop (𝓝 y₀) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i
      · exact tendsto_const_nhds
      · refine (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp ?_
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [d, one_div] using tendsto_const_nhds.sub hinv
    have hlim := (hcont y₀ hy₀).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hyseq_tendsto, Eventually.of_forall hyseq_open⟩)
    have hconst : (fun m ↦ SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ (0 : ℝ → EReal))
        discontExField (yseq m) 0) = fun _ ↦ (-1 : EReal) := funext hyseq_val
    change Tendsto (fun m ↦ SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ (0 : ℝ → EReal))
        discontExField (yseq m) 0) atTop
      (𝓝 (SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ (0 : ℝ → EReal)) discontExField y₀ 0))
      at hlim
    rw [hconst, hy₀_val] at hlim
    have heq01 : (0 : EReal) = -1 := tendsto_nhds_unique hlim tendsto_const_nhds
    exact absurd (congrArg EReal.toReal heq01) (by norm_num)

/-! ### Perturbation and comparison lemmas -/

/-- Non-strict widening inequality outside $(\alpha, \beta)$ when
$\mu := \frac{p(a - \alpha)}{q(\beta - b)} = 1$. -/
theorem widening_lemma_le {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hab : a < b) (hbβ : b < β) (hβ : β ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hmu : p * (a - α) / (q * (β - b)) = 1)
    {t : ℝ} (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    (p : EReal) * K (t - α) + (q : EReal) * K (t - β) ≤
      (p : EReal) * K (t - a) + (q : EReal) * K (t - b) :=
  SumOfTranslates.widening_add_le hK hα hαa hab hbβ hβ hp hq
    ((div_eq_one_iff_eq (mul_pos hq (sub_pos.mpr hbβ)).ne').mp hmu) ht

/-- Strict widening inequality outside $(\alpha, \beta)$ when $K$ is strictly concave and
$\mu = 1$. -/
theorem widening_lemma_lt {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    (hKs : SumOfTranslates.IsStrictConcaveKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hab : a < b) (hbβ : b < β) (hβ : β ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hmu : p * (a - α) / (q * (β - b)) = 1)
    {t : ℝ} (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    (p : EReal) * K (t - α) + (q : EReal) * K (t - β) <
      (p : EReal) * K (t - a) + (q : EReal) * K (t - b) :=
  SumOfTranslates.widening_add_lt hK hKs hα hαa hab hbβ hβ hp hq
    ((div_eq_one_iff_eq (mul_pos hq (sub_pos.mpr hbβ)).ne').mp hmu) ht

/-- Non-strict shortening inequality inside $[a, b]$ when $\mu = 1$. -/
theorem shortening_lemma_ge {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hbβ : b < β) (hβ : β ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hmu : p * (a - α) / (q * (β - b)) = 1)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (p : EReal) * K (t - a) + (q : EReal) * K (t - b) ≤
      (p : EReal) * K (t - α) + (q : EReal) * K (t - β) :=
  SumOfTranslates.shortening_add_ge hK hα hαa hbβ hβ hp hq
    ((div_eq_one_iff_eq (mul_pos hq (sub_pos.mpr hbβ)).ne').mp hmu) ht

/-- Strict shortening inequality inside $[a, b]$ when $K$ is strictly concave and $\mu = 1$. -/
theorem shortening_lemma_gt {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    (hKs : SumOfTranslates.IsStrictConcaveKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hbβ : b < β) (hβ : β ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hmu : p * (a - α) / (q * (β - b)) = 1)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (p : EReal) * K (t - a) + (q : EReal) * K (t - b) <
      (p : EReal) * K (t - α) + (q : EReal) * K (t - β) :=
  SumOfTranslates.shortening_add_gt hK hKs hα hαa hbβ hβ hp hq
    ((div_eq_one_iff_eq (mul_pos hq (sub_pos.mpr hbβ)).ne').mp hmu) ht

/-- Strict supremum comparison under upper semicontinuity on a nonempty compact subset
$A \subseteq B$. -/
theorem trivial_comparison_usc {D : Type*} [TopologicalSpace D]
    {A B : Set D} (hAB : A ⊆ B) (hAne : A.Nonempty) (hAc : IsCompact A)
    {f g h : D → EReal}
    (hf : UpperSemicontinuousOn f A) (hh : UpperSemicontinuousOn h A)
    (hf_top : ∀ t ∈ A, f t ≠ ⊤) (hh_top : ∀ t ∈ A, h t ≠ ⊤)
    (hfg : ∀ t ∈ A, f t < g t) (hh_bot : ∃ t ∈ A, h t ≠ ⊥) :
    (⨆ t ∈ A, f t + h t) < ⨆ t ∈ B, g t + h t :=
  SumOfTranslates.iSup_add_lt_iSup_add_of_upperSemicontinuous
    hAB hAne hAc hf hh hf_top hh_top hfg hh_bot

/-- Strict supremum comparison when $f, g$ are extended continuous on $A$ and $h$ is locally
upper bounded on $A$. -/
theorem trivial_comparison_continuousOn {D : Type*} [TopologicalSpace D]
    {A B : Set D} (hAB : A ⊆ B) (hAne : A.Nonempty) (hAc : IsCompact A)
    {f g h : D → EReal}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (hf_top : ∀ t ∈ A, f t ≠ ⊤)
    (hh_bdd : ∀ t ∈ A, ∃ V ∈ 𝓝 t, ∃ M : ℝ, ∀ s ∈ V ∩ A, h s ≤ (M : EReal))
    (hfg : ∀ t ∈ A, f t < g t) (hh_bot : ∃ t ∈ A, h t ≠ ⊥) :
    (⨆ t ∈ A, f t + h t) < ⨆ t ∈ B, g t + h t :=
  SumOfTranslates.iSup_add_lt_iSup_add_of_continuousOn
    hAB hAne hAc hf hg hf_top hh_bdd hfg hh_bot

/-- General maximum perturbation lemma on the torus cyclic simplex $\overline{L}$, with strict
pointwise inequalities guarded by $F(\cdot, t) \ne -\infty$. -/
theorem gen_max_perturbation_torus {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsPeriodicFieldFun n J)
    {y : Fin n → UnitAddCircle} (hy : y ∈ SumOfTranslates.closedTorusSimplex n)
    {I Jset : Finset (Fin n)} (hI : I.Nonempty) (hJset : Jset.Nonempty)
    (hd : Disjoint I Jset) (hu : I ∪ Jset = Finset.univ)
    (hnondeg : ∀ i ∈ I, (SumOfTranslates.torusArc y i).Nontrivial) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' ∈ SumOfTranslates.closedTorusSimplex n,
      (∀ l, dist (y' l) (y l) < ε) ∧ y' ≠ y ∧
      (∀ l, ¬ ((l - 1 ∈ I ∧ l ∈ I) ∨ (l - 1 ∈ Jset ∧ l ∈ Jset)) → y' l ≠ y l) ∧
      (∀ l, ¬ (l - 1 ∈ Jset ∧ l ∈ Jset ∧ l + 1 ∈ Jset ∧ y l = y (l + 1)) →
        y' l ≠ y' (l + 1)) ∧
      (∀ i ∈ I, SumOfTranslates.torusArc y' i ⊆ SumOfTranslates.torusArc y i) ∧
      (∀ j ∈ Jset, SumOfTranslates.torusArc y j ⊆ SumOfTranslates.torusArc y' j) ∧
      (∀ i ∈ I, ∀ t ∈ SumOfTranslates.torusArc y' i,
        SumOfTranslates.torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y' t ≤
          SumOfTranslates.torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t) ∧
      (∀ j ∈ Jset, ∀ t ∈ SumOfTranslates.torusArc y j,
        SumOfTranslates.torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y t ≤
          SumOfTranslates.torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y' t) ∧
      (∀ i ∈ I, ∀ t ∈ SumOfTranslates.torusArc y' i,
        SumOfTranslates.torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y' t ≤
          SumOfTranslates.torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t) ∧
      (∀ j ∈ Jset, ∀ t ∈ SumOfTranslates.torusArc y j,
        SumOfTranslates.torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y t ≤
          SumOfTranslates.torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y' t) ∧
      (∀ i ∈ I, SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y' i ≤
        SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y i) ∧
      (∀ j ∈ Jset, SumOfTranslates.torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y j ≤
        SumOfTranslates.torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y' j) ∧
      (SumOfTranslates.IsStrictConcaveKernel K →
        (∀ i ∈ I, ∀ t ∈ SumOfTranslates.torusArc y' i,
          SumOfTranslates.torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t ≠ ⊥ →
            SumOfTranslates.torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y' t <
              SumOfTranslates.torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t) ∧
        (∀ j ∈ Jset, ∀ t ∈ SumOfTranslates.torusArc y j,
          SumOfTranslates.torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y' t ≠ ⊥ →
            SumOfTranslates.torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y t <
              SumOfTranslates.torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y' t) ∧
        (∀ i ∈ I, ∀ t ∈ SumOfTranslates.torusArc y' i,
          SumOfTranslates.torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t ≠ ⊥ →
            SumOfTranslates.torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y' t <
              SumOfTranslates.torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t) ∧
        (∀ j ∈ Jset, ∀ t ∈ SumOfTranslates.torusArc y j,
          SumOfTranslates.torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y' t ≠ ⊥ →
            SumOfTranslates.torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y t <
              SumOfTranslates.torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y' t) ∧
        (∀ i ∈ I, SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y i ≠ ⊥ →
          SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y' i <
            SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y i) ∧
        (∀ j ∈ Jset, SumOfTranslates.torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y j ≠ ⊥ →
          SumOfTranslates.torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y j <
            SumOfTranslates.torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y' j)) :=
  SumOfTranslates.exists_perturbation_torus hν hK hJ hy hI hJset hd hu hnondeg hε

/-- When $K$ is strictly concave, all arcs at $y$ are nonsingular, and either $K$ is singular or
$J$ is extended continuous, we can perturb $y$ inside the open torus simplex $L$
(`y'' ∈ openTorusSimplex n`) while preserving the strict arc-maximum inequalities. -/
theorem gen_max_perturbation_torus_open {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    (hKsc : SumOfTranslates.IsStrictConcaveKernel K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsPeriodicFieldFun n J)
    (hreg : SumOfTranslates.IsSingularKernel K ∨ Continuous J)
    {y : Fin n → UnitAddCircle} (hy : y ∈ SumOfTranslates.closedTorusSimplex n)
    {I Jset : Finset (Fin n)} (hI : I.Nonempty) (hJset : Jset.Nonempty)
    (hd : Disjoint I Jset) (hu : I ∪ Jset = Finset.univ)
    (hnondeg : ∀ i ∈ I, (SumOfTranslates.torusArc y i).Nontrivial)
    (hnonsing : ∀ k : Fin n,
      SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y k ≠ ⊥)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y'' ∈ SumOfTranslates.openTorusSimplex n,
      (∀ l, dist (y'' l) (y l) < ε) ∧
      (∀ i ∈ I,
        SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y'' i <
          SumOfTranslates.torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y i) ∧
      (∀ j ∈ Jset,
        SumOfTranslates.torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y j <
          SumOfTranslates.torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y'' j) := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * K s
  have hKν := fun j ↦ isPeriodicKernel_const_mul (hν j) hK
  obtain ⟨y', hy', hdist', _, _, hdeg', _, _, _, _, _, _, _, _, hstrict'⟩ :=
    SumOfTranslates.exists_perturbation_torus hν hK hJ hy hI hJset hd hu hnondeg (half_pos hε)
  obtain ⟨_, _, _, _, hI_lt, hJ_lt⟩ := hstrict' hKsc
  have hnd' : y' ∉ SumOfTranslates.torusDiag n := by
    intro hdiag
    obtain ⟨i₀, hi₀⟩ := hI
    have hi₀_not : ¬ (i₀ - 1 ∈ Jset ∧ i₀ ∈ Jset ∧ i₀ + 1 ∈ Jset ∧ y i₀ = y (i₀ + 1)) :=
      fun hmem ↦ (Finset.disjoint_left.mp hd hi₀) hmem.2.1
    exact hdeg' i₀ hi₀_not (hdiag i₀ (i₀ + 1))
  have hn2 : 2 ≤ n := by
    obtain ⟨i₀, hi₀⟩ := hI
    obtain ⟨j₀, hj₀⟩ := hJset
    have hne : i₀ ≠ j₀ := fun heq ↦ Finset.disjoint_left.mp hd hi₀ (heq ▸ hj₀)
    by_contra! hlt
    have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    exact hne (Subsingleton.elim i₀ j₀)
  obtain ⟨x', hx', hx'_proj⟩ := SumOfTranslates.mem_closedTorusSimplex_iff.mp hy'
  let x'' : ℝ → Fin n → ℝ := fun t k ↦ (1 - t) * x' k + t * (x' 0 + (k.val : ℝ) / n)
  let y'' : ℝ → Fin n → UnitAddCircle := fun t k ↦ (x'' t k : UnitAddCircle)
  have hx''_open : ∀ t ∈ Ioo (0 : ℝ) 1, x'' t ∈ SumOfTranslates.openLiftedCyclicSimplex n := by
    intro t ht
    rw [SumOfTranslates.mem_openLiftedCyclicSimplex_iff]
    refine ⟨fun i j hij ↦ ?_, fun _ ↦ ?_⟩
    · have h1 : (1 - t) * x' i ≤ (1 - t) * x' j :=
        mul_le_mul_of_nonneg_left (hx'.1 hij.le) (by linarith [ht.2])
      have h2 : (i.val : ℝ) / n < (j.val : ℝ) / n :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
      have h3 : t * (x' 0 + (i.val : ℝ) / n) < t * (x' 0 + (j.val : ℝ) / n) :=
        mul_lt_mul_of_pos_left (by linarith) ht.1
      dsimp [x'']; linarith
    · have h0 : x'' t 0 = x' 0 := by simp [x'']; ring
      have hwrap : x' ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ x' 0 + 1 :=
        hx'.2 (NeZero.pos n)
      have hdiv_lt :
          ((⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n).val : ℝ) / n < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast Nat.sub_lt (NeZero.pos n) Nat.one_pos
      dsimp [x''] at h0 ⊢
      rw [h0]
      nlinarith [ht.1, ht.2]
  have hy''_mem : ∀ t ∈ Ioo (0 : ℝ) 1,
      y'' t ∈ SumOfTranslates.closedTorusSimplex n \ SumOfTranslates.torusDiag n := by
    intro t ht
    have hxo := hx''_open t ht
    have hxm : x'' t ∈ SumOfTranslates.liftedCyclicSimplex n :=
      ⟨hxo.1.monotone, fun hn ↦ (hxo.2 hn).le⟩
    refine ⟨SumOfTranslates.mem_closedTorusSimplex_iff.mpr ⟨x'' t, hxm, fun _ ↦ rfl⟩, ?_⟩
    intro hdiag
    have h01 := hdiag 0 ⟨1, by omega⟩
    have hdiff_pos : 0 < x'' t ⟨1, by omega⟩ - x'' t 0 :=
      sub_pos.mpr (hxo.1 (Fin.lt_def.mpr (by simp)))
    have hdiff_lt : x'' t ⟨1, by omega⟩ - x'' t 0 < 1 := by
      have h1_last : x'' t ⟨1, by omega⟩ ≤
          x'' t ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
        hxo.1.monotone (Fin.le_def.mpr (by simp; omega))
      have hwrap : x'' t ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < x'' t 0 + 1 := by
        simpa using hxo.2 (NeZero.pos n)
      linarith
    have hcoe0 : ((x'' t ⟨1, by omega⟩ - x'' t 0 : ℝ) : UnitAddCircle) = 0 := by
      have h01' : ((x'' t ⟨1, by omega⟩ : ℝ) : UnitAddCircle) = ((x'' t 0 : ℝ) : UnitAddCircle) :=
        h01.symm
      rw [QuotientAddGroup.mk_sub, h01', sub_self]
    have heq0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hdiff_pos.le, hdiff_lt⟩).mp hcoe0
    linarith
  have hy''_tendsto : Tendsto y'' (𝓝 (0 : ℝ)) (𝓝 y') := by
    have heq_y' : y' = fun k ↦ (x' k : UnitAddCircle) := funext fun k ↦ (hx'_proj k).symm
    rw [heq_y']
    refine tendsto_pi_nhds.mpr fun k ↦
      (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp ?_
    have hlim : Tendsto (fun t : ℝ ↦ x'' t k) (𝓝 0) (𝓝 (x' k)) := by
      have hc : Continuous (fun t : ℝ ↦ x'' t k) := by dsimp [x'']; fun_prop
      simpa [x''] using hc.tendsto 0
    exact hlim
  have htend_arc : ∀ k : Fin n,
      Tendsto (fun t : ℝ ↦ SumOfTranslates.torusArcMax Kν J (y'' t) k)
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (SumOfTranslates.torusArcMax Kν J y' k)) := by
    intro k
    have hco : ContinuousOn (fun z ↦ SumOfTranslates.torusArcMax Kν J z k)
        (SumOfTranslates.closedTorusSimplex n \ SumOfTranslates.torusDiag n) := by
      rcases hreg with hKs | hJc
      · exact torusArcMax_continuousOn_of_singular hKν
          (fun j ↦ isSingularKernel_const_mul (hν j) hKs) hJ k
      · exact torusArcMax_continuousOn_of_continuous hKν hJ hJc k
    have htend : Tendsto y'' (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝[SumOfTranslates.closedTorusSimplex n \ SumOfTranslates.torusDiag n] y') :=
      tendsto_nhdsWithin_iff.mpr ⟨hy''_tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ hy''_mem t ht⟩
    exact (hco y' ⟨hy', hnd'⟩).tendsto.comp htend
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) 1] 0, t ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hev_dist : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) 1] 0, ∀ l, dist (y'' t l) (y' l) < ε / 2 := by
    rw [eventually_all]
    intro l
    exact (tendsto_pi_nhds.mp (hy''_tendsto.mono_left nhdsWithin_le_nhds) l)
      (Metric.ball_mem_nhds (y' l) (half_pos hε))
  have hev_I : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) 1] 0, ∀ i ∈ I,
      SumOfTranslates.torusArcMax Kν J (y'' t) i < SumOfTranslates.torusArcMax Kν J y i :=
    (Filter.eventually_all_finset I).mpr fun i hi ↦
      htend_arc i (Iio_mem_nhds (hI_lt i hi (hnonsing i)))
  have hev_J : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) 1] 0, ∀ j ∈ Jset,
      SumOfTranslates.torusArcMax Kν J y j < SumOfTranslates.torusArcMax Kν J (y'' t) j :=
    (Filter.eventually_all_finset Jset).mpr fun j hj ↦
      htend_arc j (Ioi_mem_nhds (hJ_lt j hj (hnonsing j)))
  have hneBot : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  obtain ⟨t, ht, hdist_t, hI_t, hJ_t⟩ :=
    (hev_mem.and (hev_dist.and (hev_I.and hev_J))).exists
  refine ⟨y'' t, SumOfTranslates.mem_openTorusSimplex_iff.mpr ⟨x'' t, hx''_open t ht,
    fun _ ↦ rfl⟩, fun l ↦ (dist_triangle (y'' t l) (y' l) (y l)).trans_lt
      (by linarith [hdist_t l, hdist' l]), hI_t, hJ_t⟩

end Papers.arxiv_2309_06083
