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

public import PaperLib.Analysis.SumOfTranslates.Defs
public import Papers.arxiv_2309_06083.Counterexamples

import PaperLib.Analysis.SumOfTranslates.Continuity
import PaperLib.Analysis.SumOfTranslates.TorusContinuity
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Formal Counterexamples to Statement Discrepancies in arXiv:2309.06083v1

This module provides compiling Lean 4 counterexamples on the canonical `SumOfTranslates` carriers
(satisfying all standing hypotheses of `arXiv:2309.06083v1`) refuting the unamended statements of:

1. **Proposition `prop:mjstarcont` (parts (a)--(c))**: continuity and upper semicontinuity
   of `torusArcMax` on all of `closedTorusSimplex n` fail along the diagonal `torusDiag n` when
   $n \ge 2$ (`n = 2`, $K = \log|\sin(\pi t)|$, $J \equiv 0$, $(1/(m+3), 0) \to (0, 0)$).
2. **Lemma `lem:gen-max-perturbation` (strict pointwise inequalities)**: when $K$ is singular,
   strict inequality $F(\mathbf{w}', t) > F(\mathbf{w}, t)$ does not hold at all points with
   $J(t) \ne -\infty$, because unmoved singular nodes force
   $F(\mathbf{w}', w_\ell) = F(\mathbf{w}, w_\ell) = -\infty$ even when $J(w_\ell) = 0$
   (`n = 3`, $K = \log|\sin(\pi t)|$, $\nu = (1,1,1)$, $J \equiv 0$, $\mathbf{w} = (0, 1/3, 2/3)$,
   $\mathcal{I} = \{0\}$, $\mathcal{J} = \{1, 2\}$, $t = 2/3$).
3. **Theorem `thm:partial-homeo`**: without the singularity hypothesis $K_j(0) = -\infty$,
   the difference mapping on $Y^*(a)$ need not surject onto $\mathbb{R}^n$ (`n = 1`, $a = 0$,
   $K_0(t) = K_1(t) = \mathrm{fract}(t)(1 - \mathrm{fract}(t))$, $J \equiv 0$).
4. **Section 7 (`ex:counterexample` and Section 7.2)**: (a) `ex:counterexample` (L2130--2131) and
   Section 7.2 (L2425--2426) swap the minimax symbol $M^*$ ($\widetilde{M}$) and maximin symbol
   $m^*$ ($\widetilde{m}$); (b) Section 7.2 (L2408--2410) claims that for
   $\mathbf{y} = (7/12, 11/12)$, $f(\mathbf{y}, \cdot)$ is strictly increasing on $(-1/12, 1/2]$,
   whereas it attains its peak $-2\log 2 + \log 3$ at $1/4$ and equals $-2\log 2$ at $1/2$.

## Main declarations

* `Papers.arxiv_2309_06083.prop_mjstarcont_counterexample`.
* `Papers.arxiv_2309_06083.lem_genMaxPerturbation_strict_counterexample`.
* `Papers.arxiv_2309_06083.quadKernel`,
  `Papers.arxiv_2309_06083.isPeriodicKernel_quadKernel`,
  `Papers.arxiv_2309_06083.isStrictConcaveKernel_quadKernel`,
  `Papers.arxiv_2309_06083.thm_partialHomeo_nonsingular_counterexample`.
* `Papers.arxiv_2309_06083.exCounterexample_and_section7_2_errata`.

## Source correspondence

* `main.tex` (`arXiv:2309.06083v1`): `prop:mjstarcont`,
  `lem:gen-max-perturbation`, `thm:partial-homeo`, and Section 7 (`ex:counterexample` and
  Section 7.2).

## Formalization Notes

All items documented in `README.md#formalization-notes` for `arXiv:2309.06083v1`.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2309_06083

private theorem isPeriodicFieldFun_zero (n : ℕ) :
    SumOfTranslates.IsPeriodicFieldFun n (fun _ : ℝ ↦ (0 : EReal)) := by
  rw [SumOfTranslates.isPeriodicFieldFun_def]
  refine ⟨fun _ ↦ rfl, ⟨0, fun _ ↦ le_rfl⟩, ⟨Finset.image
    (fun k : Fin (n + 1) ↦ (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) Finset.univ, fun t ht ↦ ?_, ?_⟩⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨⟨by positivity, ?_⟩, by simp⟩
    rw [div_lt_one (by positivity)]; exact_mod_cast k.isLt
  · have hinj : Set.InjOn (fun k : Fin (n + 1) ↦ (k.val : ℝ) / ((n + 1 : ℕ) : ℝ))
        ↑(Finset.univ : Finset (Fin (n + 1))) := by
      intro i _ j _ heq
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have heq' : (i.val : ℝ) = (j.val : ℝ) := (div_left_inj₀ hpos.ne').mp heq
      exact Fin.ext (by exact_mod_cast heq')
    rw [Finset.card_image_of_injOn hinj, Finset.card_fin]
    omega

private theorem torusArc_two_diag (y : Fin 2 → UnitAddCircle) (hy : y ∈ SumOfTranslates.torusDiag 2)
    (k : Fin 2) :
    SumOfTranslates.torusArc y k = if k.val + 1 = 2 then univ else {y k} := by
  classical
  have hdef : SumOfTranslates.torusArc y k =
      if (2 : ℕ) = 1 then univ else if y ∈ SumOfTranslates.torusDiag 2 then
        if k.val + 1 = 2 then univ else {y k}
      else SumOfTranslates.torusClosedArc (y k) (y (k + 1)) := rfl
  simp only [hdef, hy]
  split_ifs with h1 <;> simp_all

/-! ### Erratum 1: `prop:mjstarcont` at the torus diagonal `torusDiag n` ($n \ge 2$) -/

/-- Counterexample to the unamended global statement of `prop:mjstarcont` (all parts (a)--(c)):
with the singular $1$-periodic kernel $K = \log|\sin(\pi t)|$, $n = 2$, and the continuous
$1$-periodic $2$-field $J \equiv 0$, $m_0^*$ is neither continuous nor upper semicontinuous on
`closedTorusSimplex 2` at $(0, 0) \in \Delta$. -/
theorem prop_mjstarcont_counterexample :
    (∀ _ : Fin 2, SumOfTranslates.IsPeriodicKernel SumOfTranslates.logSinKernel) ∧
    SumOfTranslates.IsSingularKernel SumOfTranslates.logSinKernel ∧
    SumOfTranslates.IsPeriodicFieldFun 2 (fun _ : ℝ ↦ (0 : EReal)) ∧
    Continuous (fun _ : ℝ ↦ (0 : EReal)) ∧
    ¬ UpperSemicontinuousOn
      (fun y ↦ SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ SumOfTranslates.logSinKernel)
        (fun _ ↦ 0) y 0) (SumOfTranslates.closedTorusSimplex 2) ∧
    ¬ ContinuousOn
      (fun y ↦ SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ SumOfTranslates.logSinKernel)
        (fun _ ↦ 0) y 0) (SumOfTranslates.closedTorusSimplex 2) := by
  let K : Fin 2 → ℝ → EReal := fun _ ↦ SumOfTranslates.logSinKernel
  let J : ℝ → EReal := fun _ ↦ 0
  have hK : ∀ j, SumOfTranslates.IsPeriodicKernel (K j) :=
    fun _ ↦ SumOfTranslates.isPeriodicKernel_logSinKernel
  have hKs := SumOfTranslates.isSingularKernel_logSinKernel
  have hJ := isPeriodicFieldFun_zero 2
  let y₀ : Fin 2 → UnitAddCircle := fun _ ↦ 0
  have hy₀ : y₀ ∈ SumOfTranslates.closedTorusSimplex 2 :=
    SumOfTranslates.mem_closedTorusSimplex_iff.mpr
      ⟨fun _ ↦ 0, SumOfTranslates.mem_liftedCyclicSimplex_iff.mpr
        ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num⟩, fun _ ↦ rfl⟩
  have hy₀_val : SumOfTranslates.torusArcMax K J y₀ 0 = ⊥ := by
    have hd : y₀ ∈ SumOfTranslates.torusDiag 2 := fun _ _ ↦ rfl
    have harc : SumOfTranslates.torusArc y₀ 0 = {0} := by
      rw [torusArc_two_diag y₀ hd 0]; simp [y₀]
    rw [SumOfTranslates.torusArcMax_def, harc, iSup_singleton,
      SumOfTranslates.torusSumTranslates_apply, SumOfTranslates.torusPureSumTranslates_apply,
      Fin.sum_univ_two]
    have h0 : SumOfTranslates.torusFun (K 0) (0 - y₀ 0) = ⊥ := by
      dsimp [K, y₀]
      rw [sub_self, SumOfTranslates.torusFun_def,
        show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl,
        SumOfTranslates.torusLift0_coe_of_mem (by norm_num : (0 : ℝ) ∈ Ico 0 1)]
      exact SumOfTranslates.isSingularKernel_logSinKernel
    rw [h0, EReal.bot_add, EReal.add_bot]
  let yseq : ℕ → Fin 2 → UnitAddCircle := fun m i ↦
    if i = 0 then ((1 / ((m : ℝ) + 3) : ℝ) : UnitAddCircle) else 0
  have hyseq_mem : ∀ m : ℕ, yseq m ∈ SumOfTranslates.closedTorusSimplex 2 := fun m ↦ by
    refine SumOfTranslates.mem_closedTorusSimplex_iff.mpr
      ⟨fun i ↦ if i = 0 then 1 / ((m : ℝ) + 3) else 1, ?_, fun i ↦ ?_⟩
    · rw [SumOfTranslates.mem_liftedCyclicSimplex_iff]
      refine ⟨fun i j hij ↦ ?_, fun _ ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · exact le_rfl
        · dsimp; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)
        · exact absurd hij (by decide)
        · exact le_rfl
      · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 3) := by positivity
        simp; linarith
    · fin_cases i <;> simp [yseq, AddCircle.coe_period]
  have hyseq_tendsto : Tendsto yseq atTop (𝓝 y₀) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · have h0 : y₀ 0 = ((0 : ℝ) : UnitAddCircle) := rfl
      rw [h0]
      have hfun : (fun m : ℕ ↦ 1 / ((m : ℝ) + 3)) =
          (fun r : ℝ ↦ r⁻¹) ∘ (fun m : ℕ ↦ (m : ℝ) + 3) := by
        ext m; simp [one_div]
      have htend_r : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 3)) atTop (𝓝 0) := by
        rw [hfun]
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [yseq, Function.comp_def] using
        (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp htend_r
    · simp [yseq, y₀]
  have hyseq_ge : ∀ m : ℕ, (-Real.log 2 : EReal) ≤ SumOfTranslates.torusArcMax K J (yseq m) 0 := by
    intro m
    let r : ℝ := 1 / ((m : ℝ) + 3)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 3 := by
      dsimp [r]; rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hnd : yseq m ∉ SumOfTranslates.torusDiag 2 := fun hd ↦ by
      have h0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hr_pos.le, by linarith⟩).mp (hd 0 1)
      linarith
    have hmem_arc : ((1 / 2 : ℝ) : UnitAddCircle) ∈ SumOfTranslates.torusArc (yseq m) 0 := by
      rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd 0,
        SumOfTranslates.torusClosedArc_def]
      have hy0' : yseq m 0 = (r : UnitAddCircle) := rfl
      have hy1' : yseq m 1 = ((1 : ℝ) : UnitAddCircle) := by simp [yseq, AddCircle.coe_period]
      have h1r : 1 - r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hcut_inv : SumOfTranslates.torusCutInv (yseq m 0) (yseq m 1) = 1 - r := by
        have hc : yseq m 1 = SumOfTranslates.torusCut (yseq m 0) (1 - r) := by
          rw [hy0', hy1', SumOfTranslates.torusCut_apply, ← QuotientAddGroup.mk_add]
          congr 1; ring
        rw [hc, SumOfTranslates.torusCutInv_torusCut h1r]
      rw [show (0 + 1 : Fin 2) = 1 from rfl, hcut_inv]
      refine ⟨1 / 2 - r, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hy0', SumOfTranslates.torusCut_apply, ← QuotientAddGroup.mk_add]
      congr 1; ring
    have heval : (-Real.log 2 : EReal) ≤
        SumOfTranslates.torusSumTranslates K J (yseq m) ((1 / 2 : ℝ) : UnitAddCircle) := by
      have hcoe_F := SumOfTranslates.torusSumTranslates_coe (fun j ↦ (hK j).2) hJ.1
        (fun i ↦ if i = 0 then r else 0) (1 / 2)
      have hproj : (fun i : Fin 2 ↦ ((if i = 0 then r else 0 : ℝ) : UnitAddCircle)) = yseq m := by
        ext i; fin_cases i <;> simp [yseq, r]
      rw [hproj] at hcoe_F
      rw [hcoe_F, SumOfTranslates.sumTranslates_apply, SumOfTranslates.pureSumTranslates_apply,
        Fin.sum_univ_two]
      have hsin1 : SumOfTranslates.logSinKernel (1 / 2 - 0) = 0 := by
        rw [sub_zero, SumOfTranslates.logSinKernel_of_mem_Ioo (by norm_num),
          show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.log_one,
          EReal.coe_zero]
      have hhalf_r : 1 / 2 - r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hsin0 : SumOfTranslates.logSinKernel (1 / 2 - r) =
          (Real.log (Real.sin (Real.pi * (1 / 2 - r))) : EReal) :=
        SumOfTranslates.logSinKernel_of_mem_Ioo hhalf_r
      have hsin_ge : 1 / 2 ≤ Real.sin (Real.pi * (1 / 2 - r)) := by
        rw [show Real.pi * (1 / 2 - r) = Real.pi / 2 - Real.pi * r by ring, Real.sin_pi_div_two_sub]
        have hcos_eq : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        rw [hcos_eq]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr_pos.le)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hr_le])
      rw [zero_add]
      dsimp [K]
      rw [hsin1, add_zero, hsin0, ← EReal.coe_neg, EReal.coe_le_coe_iff,
        show -Real.log 2 = Real.log (1 / 2 : ℝ) by rw [one_div, Real.log_inv]]
      exact Real.log_le_log (by norm_num) hsin_ge
    refine heval.trans ?_
    rw [SumOfTranslates.torusArcMax_def]
    exact le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusSumTranslates K J (yseq m) t)
      ((1 / 2 : ℝ) : UnitAddCircle) hmem_arc
  have hnot_usc : ¬ UpperSemicontinuousOn
      (fun y ↦ SumOfTranslates.torusArcMax K J y 0) (SumOfTranslates.closedTorusSimplex 2) := by
    intro husc
    have hlt0 : SumOfTranslates.torusArcMax K J y₀ 0 < ((-Real.log 2 : ℝ) : EReal) := by
      rw [hy₀_val]; exact EReal.bot_lt_coe _
    have hev := husc y₀ hy₀ ((-Real.log 2 : ℝ) : EReal) hlt0
    have hwithin : Tendsto yseq atTop (𝓝[SumOfTranslates.closedTorusSimplex 2] y₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hyseq_tendsto, Eventually.of_forall hyseq_mem⟩
    obtain ⟨m, hm⟩ := (hwithin.eventually hev).exists
    exact not_lt_of_ge (hyseq_ge m) hm
  exact ⟨hK, hKs, hJ, continuous_const, hnot_usc, fun hcont ↦ hnot_usc hcont.upperSemicontinuousOn⟩

/-! ### Erratum 2: Strict pointwise claim in `lem:gen-max-perturbation` -/

/-- Counterexample to the unamended strict pointwise inequality in `lem:gen-max-perturbation`:
for $n = 3$, $K = \log|\sin(\pi t)|$, $\nu = (1, 1, 1)$, $J \equiv 0$,
$\mathbf{w} = (0, 1/3, 2/3)$, $\mathcal{I} = \{0\}$, and $\mathcal{J} = \{1, 2\}$, any perturbation
$\mathbf{w}' \in \overline{L}$ within $1/6$ of $\mathbf{w}$ satisfying
$I_1^*(\mathbf{w}) \subseteq I_1^*(\mathbf{w}')$ and
$I_2^*(\mathbf{w}) \subseteq I_2^*(\mathbf{w}')$ forces $w'_2 = w_2$, so at
$t = w_2 \in I_1^*(\mathbf{w})$ one has $J(t) = 0 \ne -\infty$ yet
$F(\mathbf{w}', t) = F(\mathbf{w}, t) = -\infty$. -/
theorem lem_genMaxPerturbation_strict_counterexample :
    let Kν : Fin 3 → ℝ → EReal := fun _ ↦ SumOfTranslates.logSinKernel
    let J : ℝ → EReal := fun _ ↦ 0
    let w : Fin 3 → UnitAddCircle := fun i ↦ ((i.val / 3 : ℝ) : UnitAddCircle)
    SumOfTranslates.IsPeriodicKernel SumOfTranslates.logSinKernel ∧
    SumOfTranslates.IsStrictConcaveKernel SumOfTranslates.logSinKernel ∧
    SumOfTranslates.IsPeriodicFieldFun 3 J ∧
    w ∈ SumOfTranslates.openTorusSimplex 3 ∧
    (SumOfTranslates.torusArc w 0).Nontrivial ∧
    ∀ w' ∈ SumOfTranslates.closedTorusSimplex 3,
      (∀ l : Fin 3, dist (w' l) (w l) < 1 / 6) →
      SumOfTranslates.torusArc w 1 ⊆ SumOfTranslates.torusArc w' 1 →
      SumOfTranslates.torusArc w 2 ⊆ SumOfTranslates.torusArc w' 2 →
      w 2 ∈ SumOfTranslates.torusArc w 1 ∧
      J (SumOfTranslates.torusLift0 (w 2)) ≠ ⊥ ∧
      w' 2 = w 2 ∧
      SumOfTranslates.torusSumTranslates Kν J w' (w 2) =
        SumOfTranslates.torusSumTranslates Kν J w (w 2) ∧
      ¬ (SumOfTranslates.torusSumTranslates Kν J w (w 2) <
        SumOfTranslates.torusSumTranslates Kν J w' (w 2)) := by
  intro Kν J w
  have hw_open : w ∈ SumOfTranslates.openTorusSimplex 3 := by
    refine SumOfTranslates.mem_openTorusSimplex_iff.mpr
      ⟨fun i ↦ (i.val : ℝ) / 3, ?_, fun _ ↦ rfl⟩
    rw [SumOfTranslates.mem_openLiftedCyclicSimplex_iff]
    exact ⟨fun i j hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num),
      fun _ ↦ by norm_num⟩
  have hnorm_third : ‖((1 / 3 : ℝ) : UnitAddCircle)‖ = 1 / 3 :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by norm_num) |>.trans (by norm_num)
  have hdist_01 : dist (w 0) (w 1) = 1 / 3 := by
    rw [dist_eq_norm, show w 0 - w 1 = -((1 / 3 : ℝ) : UnitAddCircle) by simp [w],
      norm_neg, hnorm_third]
  have hdist_12 : dist (w 1) (w 2) = 1 / 3 := by
    rw [dist_comm, dist_eq_norm, show w 2 - w 1 = ((1 / 3 : ℝ) : UnitAddCircle) by
      simp only [w, Fin.val_two, Nat.cast_ofNat, Fin.val_one, Nat.cast_one,
        ← QuotientAddGroup.mk_sub]; norm_num, hnorm_third]
  have hdist_02 : dist (w 0) (w 2) = 1 / 3 := by
    rw [dist_eq_norm, show w 0 - w 2 = -((2 / 3 : ℝ) : UnitAddCircle) by simp [w],
      norm_neg]
    have h23 : ((2 / 3 : ℝ) : UnitAddCircle) = ((-1 / 3 : ℝ) : UnitAddCircle) := by
      have hdiff : (1 : ℝ) = -((-1 / 3 : ℝ)) + (2 / 3 : ℝ) := by norm_num
      rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by simpa using hdiff⟩
    rw [h23, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)]
    norm_num
  have hw_nd : w ∉ SumOfTranslates.torusDiag 3 := fun hd ↦ by
    have := hdist_01; rw [hd 0 1, dist_self] at this; norm_num at this
  have hnt0 : (SumOfTranslates.torusArc w 0).Nontrivial := by
    refine ⟨w 0, ?_, w 1, ?_, fun heq ↦ by
        have := hdist_01; rw [heq, dist_self] at this; norm_num at this⟩
    · rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hw_nd 0,
        SumOfTranslates.torusClosedArc_def]
      exact ⟨0, ⟨le_rfl, (SumOfTranslates.torusCutInv_mem_Ico (w 0) (w 1)).1⟩, by
        simp [SumOfTranslates.torusCut_apply]⟩
    · rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hw_nd 0,
        SumOfTranslates.torusClosedArc_def]
      exact ⟨SumOfTranslates.torusCutInv (w 0) (w 1),
        ⟨(SumOfTranslates.torusCutInv_mem_Ico (w 0) (w 1)).1, le_rfl⟩,
        SumOfTranslates.torusCut_torusCutInv _ _⟩
  refine ⟨SumOfTranslates.isPeriodicKernel_logSinKernel,
    SumOfTranslates.isStrictConcaveKernel_logSinKernel, isPeriodicFieldFun_zero 3,
    hw_open, hnt0, fun w' hw' hdist hsub1 hsub2 ↦ ?_⟩
  have hw2_arc1 : w 2 ∈ SumOfTranslates.torusArc w 1 := by
    rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hw_nd 1,
      SumOfTranslates.torusClosedArc_def]
    exact ⟨SumOfTranslates.torusCutInv (w 1) (w 2),
      ⟨(SumOfTranslates.torusCutInv_mem_Ico (w 1) (w 2)).1, le_rfl⟩,
      SumOfTranslates.torusCut_torusCutInv _ _⟩
  have hw2_arc2 : w 2 ∈ SumOfTranslates.torusArc w 2 := by
    rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hw_nd 2,
      SumOfTranslates.torusClosedArc_def]
    exact ⟨0, ⟨le_rfl, (SumOfTranslates.torusCutInv_mem_Ico (w 2) (w 0)).1⟩, by
      simp [SumOfTranslates.torusCut_apply]⟩
  have hw'_nd : w' ∉ SumOfTranslates.torusDiag 3 := fun hd ↦ by
    have htri : dist (w 0) (w 1) ≤ dist (w 0) (w' 0) + dist (w' 1) (w 1) := by
      simpa [hd 0 1] using dist_triangle (w 0) (w' 0) (w 1)
    rw [dist_comm (w 0) (w' 0)] at htri
    linarith [hdist_01, hdist 0, hdist 1]
  have hw'12_ne : w' 1 ≠ w' 2 := fun heq ↦ by
    have htri : dist (w 1) (w 2) ≤ dist (w 1) (w' 1) + dist (w' 2) (w 2) := by
      simpa [heq] using dist_triangle (w 1) (w' 1) (w 2)
    rw [dist_comm (w 1) (w' 1)] at htri
    linarith [hdist_12, hdist 1, hdist 2]
  have hw'20_ne : w' 2 ≠ w' 0 := fun heq ↦ by
    have htri : dist (w 0) (w 2) ≤ dist (w 0) (w' 0) + dist (w' 2) (w 2) := by
      simpa [heq] using dist_triangle (w 0) (w' 0) (w 2)
    rw [dist_comm (w 0) (w' 0)] at htri
    linarith [hdist_02, hdist 0, hdist 2]
  let δ : Fin 3 → ℝ := fun l ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (w' l - w l) : ℝ)
  have hδ_coe : ∀ l : Fin 3, (δ l : UnitAddCircle) = w' l - w l :=
    fun l ↦ AddCircle.coe_equivIco
  have hδ_abs : ∀ l : Fin 3, |δ l| < 1 / 6 := fun l ↦ by
    have hIco := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (w' l - w l)).coe_prop
    have hle_half : |δ l| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]; constructor <;> linarith [hIco.1, hIco.2]
    have heq_norm := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hle_half
    rw [hδ_coe l, ← dist_eq_norm] at heq_norm
    linarith [hdist l]
  let x' : Fin 3 → ℝ := fun l ↦ (l.val : ℝ) / 3 + δ l
  have hx'_coe : ∀ l : Fin 3, (x' l : UnitAddCircle) = w' l := fun l ↦ by
    calc (x' l : UnitAddCircle)
        = (((l.val : ℝ) / 3 + δ l : ℝ) : UnitAddCircle) := rfl
      _ = (((l.val : ℝ) / 3 : ℝ) : UnitAddCircle) + (δ l : UnitAddCircle) := by
          rw [QuotientAddGroup.mk_add]
      _ = w l + (w' l - w l) := by rw [hδ_coe l]
      _ = w' l := by abel
  have hx'_bounds : ∀ l : Fin 3, |x' l - (l.val : ℝ) / 3| < 1 / 6 := fun l ↦ by
    simpa [x'] using hδ_abs l
  have hx'_lifted : x' ∈ SumOfTranslates.liftedCyclicSimplex 3 := by
    rw [SumOfTranslates.mem_liftedCyclicSimplex_iff]
    refine ⟨fun i j hij ↦ ?_, fun _ ↦ ?_⟩
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hi := abs_lt.mp (hx'_bounds i); have hj := abs_lt.mp (hx'_bounds j)
        have hdiff : (j.val : ℝ) / 3 - (i.val : ℝ) / 3 ≥ 1 / 3 := by
          fin_cases i <;> fin_cases j <;> simp at hlt ⊢ <;> norm_num
        linarith
    · have h0 := abs_lt.mp (hx'_bounds 0); have h2 := abs_lt.mp (hx'_bounds 2)
      norm_num at h0 h2
      change x' 2 ≤ x' 0 + 1
      linarith
  have h0 := abs_lt.mp (hx'_bounds 0)
  have h1 := abs_lt.mp (hx'_bounds 1)
  have h2 := abs_lt.mp (hx'_bounds 2)
  norm_num at h0 h1 h2
  have harc1_eq : SumOfTranslates.torusArc w' 1 =
      ((↑) : ℝ → UnitAddCircle) '' Icc (x' 1) (x' 2) := by
    have hlt1 : SumOfTranslates.liftedArcEnd x' 1 - x' 1 < 1 := by
      refine lt_of_le_of_ne (SumOfTranslates.liftedArcEnd_sub_le_one_of_mem hx'_lifted 1) ?_
      intro heq1
      have hend_eq : SumOfTranslates.liftedArcEnd x' 1 = x' 1 + 1 := by linarith
      have hcoe := SumOfTranslates.coe_liftedArcEnd x' 1
      rw [hend_eq, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, hx'_coe 1,
        show (1 + 1 : Fin 3) = 2 from rfl, hx'_coe 2] at hcoe
      exact hw'12_ne hcoe
    have hend1_eq : SumOfTranslates.liftedArcEnd x' 1 = x' 2 := by
      have hle1 := SumOfTranslates.le_liftedArcEnd_of_mem hx'_lifted 1
      have hcoe := SumOfTranslates.coe_liftedArcEnd x' 1
      rw [show (1 + 1 : Fin 3) = 2 from rfl] at hcoe
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hle1, by linarith⟩
        ⟨by linarith, by linarith⟩).mp hcoe
    rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hw'_nd 1,
      show (1 + 1 : Fin 3) = 2 from rfl, ← hx'_coe 1, ← hx'_coe 2,
      ← show (SumOfTranslates.liftedArcEnd x' 1 : UnitAddCircle) = (x' 2 : UnitAddCircle) by
        rw [hend1_eq],
      ← SumOfTranslates.image_liftedArc_eq_torusClosedArc hx'_lifted 1 hlt1,
      SumOfTranslates.liftedArc_def, hend1_eq]
  have harc2_eq : SumOfTranslates.torusArc w' 2 =
      ((↑) : ℝ → UnitAddCircle) '' Icc (x' 2) (x' 0 + 1) := by
    have hlt2 : SumOfTranslates.liftedArcEnd x' 2 - x' 2 < 1 := by
      refine lt_of_le_of_ne (SumOfTranslates.liftedArcEnd_sub_le_one_of_mem hx'_lifted 2) ?_
      intro heq2
      have hend_eq : SumOfTranslates.liftedArcEnd x' 2 = x' 2 + 1 := by linarith
      have hcoe := SumOfTranslates.coe_liftedArcEnd x' 2
      rw [hend_eq, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, hx'_coe 2,
        show (2 + 1 : Fin 3) = 0 from rfl, hx'_coe 0] at hcoe
      exact hw'20_ne hcoe
    have hend2_eq : SumOfTranslates.liftedArcEnd x' 2 = x' 0 + 1 := by
      have hle2 := SumOfTranslates.le_liftedArcEnd_of_mem hx'_lifted 2
      have hcoe := SumOfTranslates.coe_liftedArcEnd x' 2
      rw [show (2 + 1 : Fin 3) = 0 from rfl] at hcoe
      have hcoe' : ((SumOfTranslates.liftedArcEnd x' 2 : ℝ) : UnitAddCircle) =
          ((x' 0 + 1 : ℝ) : UnitAddCircle) := by
        rw [hcoe, eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by simp⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hle2, by linarith⟩
        ⟨by linarith, by linarith⟩).mp hcoe'
    rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hw'_nd 2,
      show (2 + 1 : Fin 3) = 0 from rfl, ← hx'_coe 2, ← hx'_coe 0,
      ← show (SumOfTranslates.liftedArcEnd x' 2 : UnitAddCircle) = (x' 0 : UnitAddCircle) by
        rw [hend2_eq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by simp⟩,
      ← SumOfTranslates.image_liftedArc_eq_torusClosedArc hx'_lifted 2 hlt2,
      SumOfTranslates.liftedArc_def, hend2_eq]
  have hmem1 : w 2 ∈ SumOfTranslates.torusArc w' 1 := hsub1 hw2_arc1
  have hmem2 : w 2 ∈ SumOfTranslates.torusArc w' 2 := hsub2 hw2_arc2
  rw [harc1_eq] at hmem1; rw [harc2_eq] at hmem2
  obtain ⟨t₁, ht₁, ht₁_coe⟩ := hmem1
  obtain ⟨t₂, ht₂, ht₂_coe⟩ := hmem2
  have ht₁_eq : t₁ = 2 / 3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩ : t₁ ∈ Ico (1 / 6 : ℝ) (1 / 6 + 1))
    (by norm_num : (2 / 3 : ℝ) ∈ Ico (1 / 6 : ℝ) (1 / 6 + 1))).mp (ht₁_coe.trans rfl)
  have ht₂_eq : t₂ = 2 / 3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ : t₂ ∈ Ico (1 / 2 : ℝ) (1 / 2 + 1))
    (by norm_num : (2 / 3 : ℝ) ∈ Ico (1 / 2 : ℝ) (1 / 2 + 1))).mp (ht₂_coe.trans rfl)
  have hx'2_eq : x' 2 = 2 / 3 := by linarith [ht₁.2, ht₂.1]
  have hw'2_eq : w' 2 = w 2 := by
    rw [← hx'_coe 2, hx'2_eq]; rfl
  have hF_bot : ∀ u : Fin 3 → UnitAddCircle, u 2 = w 2 →
      SumOfTranslates.torusSumTranslates Kν J u (w 2) = ⊥ := fun u hu2 ↦ by
    rw [SumOfTranslates.torusSumTranslates_apply, SumOfTranslates.torusPureSumTranslates_apply,
      Fin.sum_univ_three]
    have h2bot : SumOfTranslates.torusFun (Kν 2) (w 2 - u 2) = ⊥ := by
      rw [hu2, sub_self, SumOfTranslates.torusFun_def,
        show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl,
        SumOfTranslates.torusLift0_coe_of_mem (by norm_num : (0 : ℝ) ∈ Ico 0 1)]
      exact SumOfTranslates.isSingularKernel_logSinKernel
    rw [h2bot, EReal.add_bot, EReal.add_bot]
  have hFw' : SumOfTranslates.torusSumTranslates Kν J w' (w 2) = ⊥ := hF_bot w' hw'2_eq
  have hFw : SumOfTranslates.torusSumTranslates Kν J w (w 2) = ⊥ := hF_bot w rfl
  refine ⟨hw2_arc1, by simp [J], hw'2_eq, by rw [hFw', hFw], by rw [hFw', hFw]; exact lt_irrefl _⟩

/-! ### Erratum 3: Missing singularity hypothesis in `thm:partial-homeo` -/

/-- The $1$-periodic strictly concave nonsingular kernel
$K(t) = \mathrm{fract}(t)(1 - \mathrm{fract}(t))$ (matching $t(1 - t)$ on $[0, 1]$ and $0$ at
integers). -/
@[expose] def quadKernel (t : ℝ) : EReal :=
  ((Int.fract t * (1 - Int.fract t) : ℝ) : EReal)

/-- Definitional formula for `quadKernel`. -/
@[simp, grind =]
theorem quadKernel_apply (t : ℝ) :
    quadKernel t = ((Int.fract t * (1 - Int.fract t) : ℝ) : EReal) := rfl

/-- `quadKernel` is $1$-periodic. -/
theorem quadKernel_periodic : Function.Periodic quadKernel 1 := fun t ↦ by
  simp [quadKernel_apply, Int.fract_add_one]

/-- `quadKernel` is bounded in $[0, 1/4]$ on $\mathbb{R}$. -/
theorem quadKernel_bounds (t : ℝ) :
    (0 : EReal) ≤ quadKernel t ∧ quadKernel t ≤ ((1 / 4 : ℝ) : EReal) := by
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  refine ⟨EReal.coe_nonneg.mpr (mul_nonneg h0 (sub_nonneg.mpr h1)),
    EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg (Int.fract t - 1 / 2)])⟩

/-- `quadKernel` is continuous on $\mathbb{R}$ and satisfies `IsPeriodicKernel`. -/
theorem isPeriodicKernel_quadKernel : SumOfTranslates.IsPeriodicKernel quadKernel := by
  have hfrac0 : ∀ y : ℝ, Int.fract y = 0 ↔ ∃ k : ℤ, (k : ℝ) = y := fun y ↦
    ⟨fun hy ↦ ⟨⌊y⌋, by linarith [Int.self_sub_floor y, show Int.fract y = y - ⌊y⌋ from rfl]⟩,
      fun ⟨k, hk⟩ ↦ by rw [← hk]; simp⟩
  have hcont_r : Continuous (fun t : ℝ ↦ Int.fract t * (1 - Int.fract t)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : Int.fract x = 0
    · obtain ⟨k, rfl⟩ := (hfrac0 x).mp hx
      have h0 : Int.fract (k : ℝ) * (1 - Int.fract (k : ℝ)) = 0 := by simp
      rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
      have htend_abs : Tendsto (fun y : ℝ ↦ |y - (k : ℝ)|) (𝓝 (k : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun y : ℝ ↦ |y - (k : ℝ)|) := by fun_prop
        simpa [sub_self] using hc.tendsto (k : ℝ)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) htend_abs
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg
        (mul_nonneg (Int.fract_nonneg y) (sub_nonneg.mpr (Int.fract_lt_one y).le))]
      by_cases hyk : (k : ℝ) ≤ y
      · have hle1 : Int.fract y ≤ |y - k| := by
          rcases lt_or_ge y (k + 1) with hlt | hge
          · have hf : Int.fract y = y - k := Int.fract_eq_iff.mpr
              ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
            rw [hf, abs_of_nonneg (sub_nonneg.mpr hyk)]
          · exact (Int.fract_lt_one y).le.trans
              (by rw [abs_of_nonneg (sub_nonneg.mpr hyk)]; linarith)
        exact (mul_le_of_le_one_right (Int.fract_nonneg y) (by linarith [Int.fract_nonneg y])).trans
          hle1
      · push Not at hyk
        have hle2 : 1 - Int.fract y ≤ |y - k| := by
          rcases le_or_gt (k - 1 : ℝ) y with hge | hlt
          · have hf : Int.fract y = y - (k - 1) := Int.fract_eq_iff.mpr
              ⟨by linarith, by linarith, ⟨k - 1, by push_cast; ring⟩⟩
            rw [hf, abs_of_neg (sub_neg.mpr hyk)]; linarith
          · have := Int.fract_nonneg y
            rw [abs_of_neg (sub_neg.mpr hyk)]; linarith
        exact (mul_le_of_le_one_left (sub_nonneg.mpr (Int.fract_lt_one y).le)
          (Int.fract_lt_one y).le).trans hle2
    · have hopen : (Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1)) ∈ 𝓝 x :=
        isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne (Int.floor_le x) fun heq ↦
          hx ((hfrac0 x).mpr ⟨⌊x⌋, heq⟩), Int.lt_floor_add_one x⟩
      have hcont_f : ContinuousAt Int.fract x := by
        refine ContinuousAt.congr (continuousAt_id.sub (continuousAt_const (y := (⌊x⌋ : ℝ)))) ?_
        filter_upwards [hopen] with y hy
        change y - (⌊x⌋ : ℝ) = Int.fract y
        exact (Int.fract_eq_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2],
          ⟨⌊x⌋, by ring⟩⟩).symm
      exact hcont_f.mul (continuousAt_const.sub hcont_f)
  have hcont_e : Continuous quadKernel := EReal.continuous_coe_iff.mpr hcont_r
  refine ⟨⟨fun t _ ↦ by rw [quadKernel_apply]; exact EReal.coe_ne_top _,
    fun t _ ↦ by rw [quadKernel_apply]; exact EReal.coe_ne_bot _,
    fun t _ ↦ by rw [quadKernel_apply]; exact EReal.coe_ne_bot _, ?_, ?_, hcont_e.continuousAt,
    hcont_e.continuousWithinAt, hcont_e.continuousWithinAt⟩, quadKernel_periodic⟩
  · refine ⟨convex_Ioo (-1) 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a * x + b * y ∈ Ioo (-1 : ℝ) 0 := by
      simpa [smul_eq_mul] using (convex_Ioo (-1) 0) hx hy ha hb hab
    have hfx : Int.fract x = x + 1 := Int.fract_eq_iff.mpr
      ⟨by linarith [hx.1], by linarith [hx.2], ⟨-1, by push_cast; ring⟩⟩
    have hfy : Int.fract y = y + 1 := Int.fract_eq_iff.mpr
      ⟨by linarith [hy.1], by linarith [hy.2], ⟨-1, by push_cast; ring⟩⟩
    have hfxy : Int.fract (a * x + b * y) = (a * x + b * y) + 1 := Int.fract_eq_iff.mpr
      ⟨by linarith [hxy.1], by linarith [hxy.2], ⟨-1, by push_cast; ring⟩⟩
    simp only [quadKernel_apply, EReal.toReal_coe, smul_eq_mul, hfx, hfy]
    rw [hfxy]
    have hid : (a * x + b * y + 1) * (1 - (a * x + b * y + 1)) -
        (a * ((x + 1) * (1 - (x + 1))) + b * ((y + 1) * (1 - (y + 1)))) =
        a * b * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a * x + b * y ∈ Ioo (0 : ℝ) 1 := by
      simpa [smul_eq_mul] using (convex_Ioo 0 1) hx hy ha hb hab
    have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩
    have hfy : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩
    have hfxy : Int.fract (a * x + b * y) = a * x + b * y :=
      Int.fract_eq_self.mpr ⟨hxy.1.le, hxy.2⟩
    simp only [quadKernel_apply, EReal.toReal_coe, smul_eq_mul, hfx, hfy]
    rw [hfxy]
    have hid : (a * x + b * y) * (1 - (a * x + b * y)) -
        (a * (x * (1 - x)) + b * (y * (1 - y))) = a * b * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- `quadKernel` is strictly concave on both $(-1, 0)$ and $(0, 1)$, though nonsingular
(`quadKernel 0 = 0`). -/
theorem isStrictConcaveKernel_quadKernel : SumOfTranslates.IsStrictConcaveKernel quadKernel := by
  refine ⟨⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩,
    ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩⟩
  · have hcomb : a * x + b * y ∈ Ioo (-1 : ℝ) 0 := by
      simpa [smul_eq_mul] using (convex_Ioo (-1) 0) hx hy ha.le hb.le hab
    have hfx : Int.fract x = x + 1 := Int.fract_eq_iff.mpr
      ⟨by linarith [hx.1], by linarith [hx.2], ⟨-1, by push_cast; ring⟩⟩
    have hfy : Int.fract y = y + 1 := Int.fract_eq_iff.mpr
      ⟨by linarith [hy.1], by linarith [hy.2], ⟨-1, by push_cast; ring⟩⟩
    have hfxy : Int.fract (a * x + b * y) = (a * x + b * y) + 1 := Int.fract_eq_iff.mpr
      ⟨by linarith [hcomb.1], by linarith [hcomb.2], ⟨-1, by push_cast; ring⟩⟩
    simp only [quadKernel_apply, EReal.toReal_coe, smul_eq_mul, hfx, hfy]
    rw [hfxy]
    have hid : (a * x + b * y + 1) * (1 - (a * x + b * y + 1)) -
        (a * ((x + 1) * (1 - (x + 1))) + b * ((y + 1) * (1 - (y + 1)))) =
        a * b * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    have hsq : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith
  · have hcomb : a * x + b * y ∈ Ioo (0 : ℝ) 1 := by
      simpa [smul_eq_mul] using (convex_Ioo 0 1) hx hy ha.le hb.le hab
    have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩
    have hfy : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩
    have hfxy : Int.fract (a * x + b * y) = a * x + b * y :=
      Int.fract_eq_self.mpr ⟨hcomb.1.le, hcomb.2⟩
    simp only [quadKernel_apply, EReal.toReal_coe, smul_eq_mul, hfx, hfy]
    rw [hfxy]
    have hid : (a * x + b * y) * (1 - (a * x + b * y)) -
        (a * (x * (1 - x)) + b * (y * (1 - y))) = a * b * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    have hsq : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith

/-- Counterexample to the unamended `thm:partial-homeo`: without the singularity hypothesis
`IsSingularKernel (K j)`, taking $n = 1$, $a = 0$, $K_0 = K_1 = \mathrm{quadKernel}$, and
$J \equiv 0$, every $y \in Y^*(0)$ satisfies $\lvert m_1^*(y) - m_0^*(y) \rvert \le 1/2$, so
the difference map cannot surject onto $\mathbb{R}^1$. -/
theorem thm_partialHomeo_nonsingular_counterexample :
    SumOfTranslates.IsPeriodicKernel quadKernel ∧
    SumOfTranslates.IsStrictConcaveKernel quadKernel ∧
    SumOfTranslates.IsPeriodicFieldFun 2 (fun _ : ℝ ↦ (0 : EReal)) ∧
    ¬ SumOfTranslates.IsSingularKernel quadKernel ∧
    ∀ y : Fin 2 → UnitAddCircle,
      |(SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y 1).toReal -
        (SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y 0).toReal| ≤
        1 / 2 := by
  refine ⟨isPeriodicKernel_quadKernel, isStrictConcaveKernel_quadKernel, isPeriodicFieldFun_zero 2,
    by simp [SumOfTranslates.isSingularKernel_iff, quadKernel_apply], fun y ↦ ?_⟩
  have harc_bounds : ∀ k : Fin 2,
      (0 : EReal) ≤ SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y k ∧
      SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y k ≤
        ((1 / 2 : ℝ) : EReal) := by
    intro k
    have hne : (SumOfTranslates.torusArc y k).Nonempty := by
      by_cases hd : y ∈ SumOfTranslates.torusDiag 2
      · rw [torusArc_two_diag y hd k]
        fin_cases k
        · simp
        · exact ⟨0, trivial⟩
      · rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hd,
          SumOfTranslates.torusClosedArc_def]
        exact ⟨y k, 0, ⟨le_rfl, (SumOfTranslates.torusCutInv_mem_Ico _ _).1⟩, by
          simp [SumOfTranslates.torusCut_apply]⟩
    have hpt : ∀ t : UnitAddCircle,
        (0 : EReal) ≤ SumOfTranslates.torusSumTranslates (fun _ : Fin 2 ↦ quadKernel)
          (fun _ ↦ 0) y t ∧
        SumOfTranslates.torusSumTranslates (fun _ : Fin 2 ↦ quadKernel)
          (fun _ ↦ 0) y t ≤ ((1 / 2 : ℝ) : EReal) := fun t ↦ by
      rw [SumOfTranslates.torusSumTranslates_apply, SumOfTranslates.torusPureSumTranslates_apply,
        SumOfTranslates.torusFun_def, zero_add, Fin.sum_univ_two]
      have hb0 := quadKernel_bounds (SumOfTranslates.torusLift0 (t - y 0))
      have hb1 := quadKernel_bounds (SumOfTranslates.torusLift0 (t - y 1))
      exact ⟨add_nonneg hb0.1 hb1.1,
        (add_le_add hb0.2 hb1.2).trans (by
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]; norm_num)⟩
    rw [SumOfTranslates.torusArcMax_def]
    obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨(hpt t₀).1.trans (le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusSumTranslates
      (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y t) t₀ ht₀), iSup₂_le fun t _ ↦ (hpt t).2⟩
  have hreal : ∀ k : Fin 2,
      (SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y k).toReal ∈
        Icc (0 : ℝ) (1 / 2) := fun k ↦ by
    have hb := harc_bounds k
    have hnb :
        SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y k ≠ ⊥ :=
      fun h ↦ by simp [h] at hb
    have hnt :
        SumOfTranslates.torusArcMax (fun _ : Fin 2 ↦ quadKernel) (fun _ ↦ 0) y k ≠ ⊤ :=
      fun h ↦ by simp [h] at hb
    refine ⟨EReal.toReal_nonneg hb.1, ?_⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hnt hnb]
    exact hb.2
  have h0 := hreal 0; have h1 := hreal 1
  rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-! ### Erratum 4: Section 7 (`ex:counterexample` and Section 7.2) -/

/-- Formal verification of both discrepancies in Section 7 of `arXiv:2309.06083v1`:
(a) `ex:counterexample` (L2130--2131) and Section 7.2 (L2425--2426) swap minimax ($M^*$,
$\widetilde{M}$) and maximin ($m^*$, $\widetilde{m}$): the true values satisfy
$M^*(\overline{L}) = -2\log 2 < -\log 2 = m^*(\overline{L})$ and
$\widetilde{M}^*(\overline{L}) = -2\log 2 < -\log 2 \le \widetilde{m}^*(\overline{L})$;
(b) for $\mathbf{y} = (7/12, 11/12)$, $f(\mathbf{y}, \cdot)$ is not strictly monotone increasing
on $(-1/12, 1/2]$ (L2408--2410), because $f(\mathbf{y}, 1/4) = -2\log 2 + \log 3 >
-2\log 2 = f(\mathbf{y}, 1/2)$. -/
theorem exCounterexample_and_section7_2_errata :
    (SumOfTranslates.torusMinimax exKernel exField = (-2 * Real.log 2 : EReal) ∧
      SumOfTranslates.torusMaximin exKernel exField = (-Real.log 2 : EReal) ∧
      SumOfTranslates.torusMinimax exKernel exField ≠ (-Real.log 2 : EReal) ∧
      SumOfTranslates.torusMaximin exKernel exField ≠ (-2 * Real.log 2 : EReal)) ∧
    (∀ {α : ℝ}, 4 * Real.pi < α →
      SumOfTranslates.torusMinimax exKernel (contExField α) = (-2 * Real.log 2 : EReal) ∧
      (-Real.log 2 : EReal) ≤ SumOfTranslates.torusMaximin exKernel (contExField α) ∧
      ¬ (SumOfTranslates.torusMaximin exKernel (contExField α) ≤ (-2 * Real.log 2 : EReal)) ∧
      ¬ ((-Real.log 2 : EReal) ≤ SumOfTranslates.torusMinimax exKernel (contExField α))) ∧
    ((1 / 4 : ℝ) ∈ Ioc (-1 / 12 : ℝ) (1 / 2) ∧
      (1 / 2 : ℝ) ∈ Ioc (-1 / 12 : ℝ) (1 / 2) ∧
      (1 / 4 : ℝ) < 1 / 2 ∧
      SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 4) =
        ((-2 * Real.log 2 + Real.log 3 : ℝ) : EReal) ∧
      SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 2) =
        (-2 * Real.log 2 : EReal) ∧
      SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 2) <
        SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 4) ∧
      ¬ StrictMonoOn (SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12])
        (Ioc (-1 / 12 : ℝ) (1 / 2))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hneq : (-2 * Real.log 2 : EReal) ≠ (-Real.log 2 : EReal) := by
    intro h
    rw [show (-2 * Real.log 2 : EReal) = ((-2 * Real.log 2 : ℝ) : EReal) by push_cast; rfl,
      show (-Real.log 2 : EReal) = ((-Real.log 2 : ℝ) : EReal) by push_cast; rfl,
      EReal.coe_eq_coe_iff] at h
    linarith
  have hpair : (![7 / 12, 11 / 12] : Fin 2 → ℝ) =
      ![(3 / 2 - 1 / 3) / 2, (3 / 2 + 1 / 3) / 2] := by
    ext i; fin_cases i <;> norm_num
  have hf14 : SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 4) =
      ((-2 * Real.log 2 + Real.log 3 : ℝ) : EReal) := by
    rw [hpair, sumTranslates_exField_eq_log_cos]
    have hcos : Real.cos (Real.pi * (1 / 3)) - Real.cos (Real.pi * (2 * (1 / 4) - 3 / 2)) =
        3 / 2 := by
      rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three,
        show Real.pi * (2 * (1 / 4 : ℝ) - 3 / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      norm_num
    rw [hcos, ite_eq_right (by norm_num), abs_of_pos (by norm_num),
      Real.log_div (by norm_num) (by norm_num), EReal.coe_eq_coe_iff]
    ring
  have hf12 : SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 2) =
      (-2 * Real.log 2 : EReal) := by
    rw [hpair, sumTranslates_exField_eq_log_cos]
    have hcos : Real.cos (Real.pi * (1 / 3)) - Real.cos (Real.pi * (2 * (1 / 2) - 3 / 2)) =
        1 / 2 := by
      rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three,
        show Real.pi * (2 * (1 / 2 : ℝ) - 3 / 2) = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two]
      norm_num
    rw [hcos, ite_eq_right (by norm_num), abs_of_pos (by norm_num), one_div, Real.log_inv,
      show (-Real.log 2 + -Real.log 2 : ℝ) = -2 * Real.log 2 by ring]
    push_cast; rfl
  have hlt_f : SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 2) <
      SumOfTranslates.pureSumTranslates exKernel ![7 / 12, 11 / 12] (1 / 4) := by
    rw [hf14, hf12]
    have hcoe : (-2 * Real.log 2 : EReal) = ((-2 * Real.log 2 : ℝ) : EReal) := by
      push_cast; rfl
    rw [hcoe, EReal.coe_lt_coe_iff]
    linarith
  refine ⟨⟨exCounterexample_torusMinimax, exCounterexample_torusMaximin,
      exCounterexample_torusMinimax ▸ hneq, exCounterexample_torusMaximin ▸ hneq.symm⟩,
    fun {α} hα ↦ ?_, ⟨by norm_num, by norm_num, by norm_num, hf14, hf12, hlt_f, fun hmono ↦ ?_⟩⟩
  · have hmin := contExField_torusMinimax hα
    have hmax := (contExField_maximin_witness hα).2.2.2.2
    have hlt_vals : (-2 * Real.log 2 : EReal) < (-Real.log 2 : EReal) := by
      rw [show (-2 * Real.log 2 : EReal) = ((-2 * Real.log 2 : ℝ) : EReal) by push_cast; rfl,
        show (-Real.log 2 : EReal) = ((-Real.log 2 : ℝ) : EReal) by push_cast; rfl,
        EReal.coe_lt_coe_iff]
      linarith
    refine ⟨hmin, hmax, fun hle ↦ not_lt_of_ge (hmax.trans hle) hlt_vals,
      fun hle ↦ not_lt_of_ge (hle.trans hmin.le) hlt_vals⟩
  · exact not_lt_of_gt (hmono (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1 / 2)) hlt_f

end Papers.arxiv_2309_06083
