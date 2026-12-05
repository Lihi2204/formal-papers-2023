/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Yingqi Liu, Yan Sun, Zihao Lin,
   Li Shen, Xueqian Wang, Dacheng Tao, "Towards More Suitable Personalization in Federated
   Learning via Decentralized Partial Model Training", arXiv:2305.15157 (v1),
   https://arxiv.org/abs/2305.15157v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import Papers.arxiv_2305_15157.Algorithm
public import Papers.arxiv_2305_15157.Assumptions
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring
import Mathlib.Topology.Metrizable.Basic

/-!
# Measurability, Causal Independence, Square Integrability, and Fubini Identities

Proves `samPerturb` measurability, `IsPartialSmooth` continuity/`MemLp`/integrability, `blockSigma`
causal independence wrappers, and generic conditional Fubini variance, inner-product orthogonality,
and `MemLp` composition lemmas used by `IterateMemLp.lean`, `NoiseVariance.lean`, the local drift
modules, and the descent modules.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section ContinuityAndGrowth

theorem stronglyMeasurable_samPerturb {α : Type*} {mα : MeasurableSpace α} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {f : α → U}
    (hf : StronglyMeasurable f) (ρ : ℝ) :
    StronglyMeasurable (fun ω ↦ samPerturb ρ (f ω)) := by
  have hscalar : Measurable (fun ω ↦ ρ / ‖f ω‖) :=
    measurable_const.div hf.norm.measurable
  simp_rw [samPerturb_def]
  exact hscalar.stronglyMeasurable.smul hf

theorem IsPartialSmooth.continuous_gradU {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (i : Fin m) :
    Continuous (fun p : U × V i ↦ gradU i p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let C : ℝ := Lu + Luv + 1
  have hC : 0 < C := by linarith [h.nonneg_Lu, h.nonneg_Luv]
  refine ⟨ε / C, div_pos hε hC, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 : ‖gradU i q.1 q.2 - gradU i p.1 q.2‖ ≤ Lu * ‖q.1 - p.1‖ :=
    (h.smoothU i q.2).lipschitz q.1 p.1
  have h2 : ‖gradU i p.1 q.2 - gradU i p.1 p.2‖ ≤ Luv * ‖q.2 - p.2‖ :=
    h.lipschitzUV i p.1 q.2 p.2
  have htri : dist (gradU i q.1 q.2) (gradU i p.1 p.2) ≤
      ‖gradU i q.1 q.2 - gradU i p.1 q.2‖ + ‖gradU i p.1 q.2 - gradU i p.1 p.2‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hq1 : ‖q.1 - p.1‖ < ε / C := by simpa [dist_eq_norm] using hq.1
  have hq2 : ‖q.2 - p.2‖ < ε / C := by simpa [dist_eq_norm] using hq.2
  have hb1 : Lu * ‖q.1 - p.1‖ ≤ Lu * (ε / C) :=
    mul_le_mul_of_nonneg_left hq1.le h.nonneg_Lu
  have hb2 : Luv * ‖q.2 - p.2‖ ≤ Luv * (ε / C) :=
    mul_le_mul_of_nonneg_left hq2.le h.nonneg_Luv
  have hsum : (Lu + Luv) * (ε / C) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hC]
    nlinarith [hε]
  linarith

theorem IsPartialSmooth.continuous_gradV {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (i : Fin m) :
    Continuous (fun p : U × V i ↦ gradV i p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let C : ℝ := Lv + Lvu + 1
  have hC : 0 < C := by linarith [h.nonneg_Lv, h.nonneg_Lvu]
  refine ⟨ε / C, div_pos hε hC, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 : ‖gradV i q.1 q.2 - gradV i q.1 p.2‖ ≤ Lv * ‖q.2 - p.2‖ :=
    (h.smoothV i q.1).lipschitz q.2 p.2
  have h2 : ‖gradV i q.1 p.2 - gradV i p.1 p.2‖ ≤ Lvu * ‖q.1 - p.1‖ :=
    h.lipschitzVU i q.1 p.1 p.2
  have htri : dist (gradV i q.1 q.2) (gradV i p.1 p.2) ≤
      ‖gradV i q.1 q.2 - gradV i q.1 p.2‖ + ‖gradV i q.1 p.2 - gradV i p.1 p.2‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hq1 : ‖q.1 - p.1‖ < ε / C := by simpa [dist_eq_norm] using hq.1
  have hq2 : ‖q.2 - p.2‖ < ε / C := by simpa [dist_eq_norm] using hq.2
  have hb1 : Lv * ‖q.2 - p.2‖ ≤ Lv * (ε / C) :=
    mul_le_mul_of_nonneg_left hq2.le h.nonneg_Lv
  have hb2 : Lvu * ‖q.1 - p.1‖ ≤ Lvu * (ε / C) :=
    mul_le_mul_of_nonneg_left hq1.le h.nonneg_Lvu
  have hsum : (Lv + Lvu) * (ε / C) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hC]
    nlinarith [hε]
  linarith

theorem IsPartialSmooth.continuous_obj {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (i : Fin m) :
    Continuous (fun p : U × V i ↦ F i p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u0, v0⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := Lu + Luv + Lv + ‖gradU i u0 v0‖ + ‖gradV i u0 v0‖ + 1
  have hC : 0 < C := by
    linarith [h.nonneg_Lu, h.nonneg_Luv, h.nonneg_Lv, norm_nonneg (gradU i u0 v0),
      norm_nonneg (gradV i u0 v0)]
  refine ⟨min 1 (ε / C), lt_min one_pos (div_pos hε hC), fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hxy
  have hx : ‖x - u0‖ < min 1 (ε / C) := by simpa [dist_eq_norm] using hxy.1
  have hy : ‖y - v0‖ < min 1 (ε / C) := by simpa [dist_eq_norm] using hxy.2
  have hstep1 : |F i x y - F i u0 y| ≤ ‖gradU i u0 y‖ * ‖x - u0‖ + Lu / 2 * ‖x - u0‖ ^ 2 := by
    have hs := (h.smoothU i y).abs_sub_sub_inner_le u0 x
    have hcs := abs_real_inner_le_norm (gradU i u0 y) (x - u0)
    have htri : |F i x y - F i u0 y| ≤
        |F i x y - F i u0 y - ⟪gradU i u0 y, x - u0⟫_ℝ| + |⟪gradU i u0 y, x - u0⟫_ℝ| := by
      simpa using abs_add_le (F i x y - F i u0 y - ⟪gradU i u0 y, x - u0⟫_ℝ)
        ⟪gradU i u0 y, x - u0⟫_ℝ
    linarith
  have hstep2 : |F i u0 y - F i u0 v0| ≤
      ‖gradV i u0 v0‖ * ‖y - v0‖ + Lv / 2 * ‖y - v0‖ ^ 2 := by
    have hs := (h.smoothV i u0).abs_sub_sub_inner_le v0 y
    have hcs := abs_real_inner_le_norm (gradV i u0 v0) (y - v0)
    have htri : |F i u0 y - F i u0 v0| ≤
        |F i u0 y - F i u0 v0 - ⟪gradV i u0 v0, y - v0⟫_ℝ| + |⟪gradV i u0 v0, y - v0⟫_ℝ| := by
      simpa using abs_add_le (F i u0 y - F i u0 v0 - ⟪gradV i u0 v0, y - v0⟫_ℝ)
        ⟪gradV i u0 v0, y - v0⟫_ℝ
    linarith
  have hgu : ‖gradU i u0 y‖ ≤ ‖gradU i u0 v0‖ + Luv * ‖y - v0‖ := by
    have := h.lipschitzUV i u0 y v0
    linarith [norm_le_insert' (gradU i u0 y) (gradU i u0 v0)]
  have htri : dist (F i x y) (F i u0 v0) ≤ |F i x y - F i u0 y| + |F i u0 y - F i u0 v0| := by
    rw [Real.dist_eq]
    simpa using abs_add_le (F i x y - F i u0 y) (F i u0 y - F i u0 v0)
  have hm := mul_le_mul_of_nonneg_right hgu (norm_nonneg (x - u0))
  have hx1 : ‖x - u0‖ ≤ 1 := (hx.trans_le (min_le_left _ _)).le
  have hy1 : ‖y - v0‖ ≤ 1 := (hy.trans_le (min_le_left _ _)).le
  have hxC : ‖x - u0‖ < ε / C := hx.trans_le (min_le_right _ _)
  have hyC : ‖y - v0‖ < ε / C := hy.trans_le (min_le_right _ _)
  have hxsq : ‖x - u0‖ ^ 2 ≤ ‖x - u0‖ := by nlinarith [norm_nonneg (x - u0)]
  have hysq : ‖y - v0‖ ^ 2 ≤ ‖y - v0‖ := by nlinarith [norm_nonneg (y - v0)]
  have hLuv_y : Luv * ‖y - v0‖ ≤ Luv := by nlinarith [h.nonneg_Luv]
  have hm1 : (‖gradU i u0 v0‖ + Luv * ‖y - v0‖) * ‖x - u0‖ ≤
      (‖gradU i u0 v0‖ + Luv) * (ε / C) :=
    mul_le_mul (by linarith) hxC.le (norm_nonneg _) (add_nonneg (norm_nonneg _) h.nonneg_Luv)
  have hm2 : Lu / 2 * ‖x - u0‖ ^ 2 ≤ Lu * (ε / C) := by
    nlinarith [h.nonneg_Lu]
  have hm3 : ‖gradV i u0 v0‖ * ‖y - v0‖ ≤ ‖gradV i u0 v0‖ * (ε / C) :=
    mul_le_mul_of_nonneg_left hyC.le (norm_nonneg _)
  have hm4 : Lv / 2 * ‖y - v0‖ ^ 2 ≤ Lv * (ε / C) := by
    nlinarith [h.nonneg_Lv]
  have hbound : (Lu + Luv + Lv + ‖gradU i u0 v0‖ + ‖gradV i u0 v0‖) * (ε / C) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hC]
    nlinarith [hε]
  linarith

theorem IsPartialSmooth.memLp_gradU {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (i : Fin m)
    {u : Ω → U} {v : Ω → V i} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ gradU i (u ω) (v ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradU i 0 0‖ + Lu * ‖u ω‖ + Luv * ‖v ω‖) 2 P :=
    ((memLp_const ‖gradU i 0 0‖).add (hu.norm.const_mul Lu)).add (hv.norm.const_mul Luv)
  have hpair : AEStronglyMeasurable (fun ω ↦ (u ω, v ω)) P :=
    hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable
  refine hbd.mono' ((h.continuous_gradU i).comp_aestronglyMeasurable hpair)
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖gradU i (u ω) (v ω) - gradU i 0 (v ω)‖ ≤ Lu * ‖u ω‖ := by
    simpa [sub_zero] using (h.smoothU i (v ω)).lipschitz (u ω) 0
  have h2 : ‖gradU i 0 (v ω) - gradU i 0 0‖ ≤ Luv * ‖v ω‖ := by
    simpa [sub_zero] using h.lipschitzUV i 0 (v ω) 0
  have htri : ‖gradU i (u ω) (v ω)‖ ≤
      ‖gradU i 0 0‖ + ‖gradU i (u ω) (v ω) - gradU i 0 (v ω)‖ +
        ‖gradU i 0 (v ω) - gradU i 0 0‖ := by
    calc ‖gradU i (u ω) (v ω)‖
        ≤ ‖gradU i 0 (v ω)‖ + ‖gradU i (u ω) (v ω) - gradU i 0 (v ω)‖ := norm_le_insert' _ _
      _ ≤ (‖gradU i 0 0‖ + ‖gradU i 0 (v ω) - gradU i 0 0‖) +
            ‖gradU i (u ω) (v ω) - gradU i 0 (v ω)‖ := by
          gcongr; exact norm_le_insert' _ _
      _ = _ := by ring
  linarith

theorem IsPartialSmooth.memLp_gradV {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (i : Fin m)
    {u : Ω → U} {v : Ω → V i} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ gradV i (u ω) (v ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradV i 0 0‖ + Lv * ‖v ω‖ + Lvu * ‖u ω‖) 2 P :=
    ((memLp_const ‖gradV i 0 0‖).add (hv.norm.const_mul Lv)).add (hu.norm.const_mul Lvu)
  have hpair : AEStronglyMeasurable (fun ω ↦ (u ω, v ω)) P :=
    hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable
  refine hbd.mono' ((h.continuous_gradV i).comp_aestronglyMeasurable hpair)
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖gradV i (u ω) (v ω) - gradV i (u ω) 0‖ ≤ Lv * ‖v ω‖ := by
    simpa [sub_zero] using (h.smoothV i (u ω)).lipschitz (v ω) 0
  have h2 : ‖gradV i (u ω) 0 - gradV i 0 0‖ ≤ Lvu * ‖u ω‖ := by
    simpa [sub_zero] using h.lipschitzVU i (u ω) 0 0
  have htri : ‖gradV i (u ω) (v ω)‖ ≤
      ‖gradV i 0 0‖ + ‖gradV i (u ω) (v ω) - gradV i (u ω) 0‖ +
        ‖gradV i (u ω) 0 - gradV i 0 0‖ := by
    calc ‖gradV i (u ω) (v ω)‖
        ≤ ‖gradV i (u ω) 0‖ + ‖gradV i (u ω) (v ω) - gradV i (u ω) 0‖ := norm_le_insert' _ _
      _ ≤ (‖gradV i 0 0‖ + ‖gradV i (u ω) 0 - gradV i 0 0‖) +
            ‖gradV i (u ω) (v ω) - gradV i (u ω) 0‖ := by
          gcongr; exact norm_le_insert' _ _
      _ = _ := by ring
  linarith

theorem IsPartialSmooth.integrable_avgObj {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    {u : Ω → U} {v : (i : Fin m) → Ω → V i} (hu : MemLp u 2 P) (hv : ∀ i, MemLp (v i) 2 P) :
    Integrable (fun ω ↦ avgObj F (u ω) (fun i ↦ v i ω)) P := by
  have hint_i : ∀ i : Fin m, Integrable (fun ω ↦ F i (u ω) (v i ω)) P := by
    intro i
    have hdom : Integrable (fun ω ↦
        |F i 0 0| + ‖gradU i 0 0‖ * ‖u ω‖ + ‖gradV i 0 0‖ * ‖v i ω‖ +
          ((Lu + Luv) / 2) * ‖u ω‖ ^ 2 + ((Lv + Luv) / 2) * ‖v i ω‖ ^ 2) P :=
      ((((integrable_const |F i 0 0|).add
        ((hu.integrable one_le_two).norm.const_mul ‖gradU i 0 0‖)).add
        (((hv i).integrable one_le_two).norm.const_mul ‖gradV i 0 0‖)).add
        ((hu.integrable_norm_pow (by norm_num)).const_mul ((Lu + Luv) / 2))).add
        (((hv i).integrable_norm_pow (by norm_num)).const_mul ((Lv + Luv) / 2))
    have hpair : AEStronglyMeasurable (fun ω ↦ (u ω, v i ω)) P :=
      hu.aestronglyMeasurable.prodMk (hv i).aestronglyMeasurable
    refine hdom.mono' ((h.continuous_obj i).comp_aestronglyMeasurable hpair)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |F i (u ω) (v i ω) - F i 0 (v i ω)| ≤
        ‖gradU i 0 (v i ω)‖ * ‖u ω‖ + Lu / 2 * ‖u ω‖ ^ 2 := by
      have hs := (h.smoothU i (v i ω)).abs_sub_sub_inner_le 0 (u ω)
      rw [sub_zero] at hs
      have hcs := abs_real_inner_le_norm (gradU i 0 (v i ω)) (u ω)
      have htri : |F i (u ω) (v i ω) - F i 0 (v i ω)| ≤
          |F i (u ω) (v i ω) - F i 0 (v i ω) - ⟪gradU i 0 (v i ω), u ω⟫_ℝ| +
            |⟪gradU i 0 (v i ω), u ω⟫_ℝ| := by
        simpa using abs_add_le (F i (u ω) (v i ω) - F i 0 (v i ω) - ⟪gradU i 0 (v i ω), u ω⟫_ℝ)
          ⟪gradU i 0 (v i ω), u ω⟫_ℝ
      linarith
    have h2 : |F i 0 (v i ω) - F i 0 0| ≤
        ‖gradV i 0 0‖ * ‖v i ω‖ + Lv / 2 * ‖v i ω‖ ^ 2 := by
      have hs := (h.smoothV i 0).abs_sub_sub_inner_le 0 (v i ω)
      rw [sub_zero] at hs
      have hcs := abs_real_inner_le_norm (gradV i 0 0) (v i ω)
      have htri : |F i 0 (v i ω) - F i 0 0| ≤
          |F i 0 (v i ω) - F i 0 0 - ⟪gradV i 0 0, v i ω⟫_ℝ| + |⟪gradV i 0 0, v i ω⟫_ℝ| := by
        simpa using abs_add_le (F i 0 (v i ω) - F i 0 0 - ⟪gradV i 0 0, v i ω⟫_ℝ)
          ⟪gradV i 0 0, v i ω⟫_ℝ
      linarith
    have hgu : ‖gradU i 0 (v i ω)‖ ≤ ‖gradU i 0 0‖ + Luv * ‖v i ω‖ := by
      have := h.lipschitzUV i 0 (v i ω) 0
      rw [sub_zero] at this
      linarith [norm_le_insert' (gradU i 0 (v i ω)) (gradU i 0 0)]
    have hmul : Luv * ‖v i ω‖ * ‖u ω‖ ≤ (Luv / 2) * ‖u ω‖ ^ 2 + (Luv / 2) * ‖v i ω‖ ^ 2 := by
      have hsq : 0 ≤ (‖u ω‖ - ‖v i ω‖) ^ 2 := sq_nonneg _
      nlinarith [h.nonneg_Luv]
    have htri1 : |F i (u ω) (v i ω)| ≤ |F i (u ω) (v i ω) - F i 0 (v i ω)| + |F i 0 (v i ω)| := by
      simpa using abs_add_le (F i (u ω) (v i ω) - F i 0 (v i ω)) (F i 0 (v i ω))
    have htri2 : |F i 0 (v i ω)| ≤ |F i 0 (v i ω) - F i 0 0| + |F i 0 0| := by
      simpa using abs_add_le (F i 0 (v i ω) - F i 0 0) (F i 0 0)
    have hmu := mul_le_mul_of_nonneg_right hgu (norm_nonneg (u ω))
    linarith
  have hsum : Integrable (fun ω ↦ ∑ i : Fin m, F i (u ω) (v i ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  simpa [avgObj_apply] using hsum.const_mul (m : ℝ)⁻¹

theorem IsPartialSmooth.continuous_avgGradU {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) :
    Continuous (fun p : U × ((i : Fin m) → V i) ↦ avgGradU gradU p.1 p.2) := by
  simp_rw [avgGradU_apply]
  refine continuous_const.smul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (h.continuous_gradU i).comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

theorem IsPartialSmooth.memLp_avgGradU {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i}
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    {u : Ω → U} {v : (i : Fin m) → Ω → V i} (hu : MemLp u 2 P) (hv : ∀ i, MemLp (v i) 2 P) :
    MemLp (fun ω ↦ avgGradU gradU (u ω) (fun i ↦ v i ω)) 2 P := by
  have hfn : (fun ω ↦ avgGradU gradU (u ω) (fun i ↦ v i ω)) =
      fun ω ↦ (m : ℝ)⁻¹ • (∑ i ∈ Finset.univ, fun ω' ↦ gradU i (u ω') (v i ω')) ω := by
    ext ω
    simp [avgGradU_apply]
  rw [hfn]
  exact (memLp_finsetSum' Finset.univ fun i _ ↦ h.memLp_gradU i hu (hv i)).const_smul (m : ℝ)⁻¹

theorem continuous_aestronglyMeasurable_map_prod {Ω U V E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [TopologicalSpace.PseudoMetrizableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {u : Ω → U} {v : Ω → V} {f : U × V → E}
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v) (hf : Continuous f) :
    AEStronglyMeasurable f (P.map (fun ω ↦ (u ω, v ω))) := by
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀⟩ := hne
    let su : Set U := closure (Set.range u)
    let sv : Set V := closure (Set.range v)
    have hsu_sep : TopologicalSpace.IsSeparable su := hu.isSeparable_range.closure
    have hsv_sep : TopologicalSpace.IsSeparable sv := hv.isSeparable_range.closure
    have : SecondCountableTopology su := hsu_sep.secondCountableTopology
    have : SecondCountableTopology sv := hsv_sep.secondCountableTopology
    have hsu_meas : MeasurableSet su := isClosed_closure.measurableSet
    have hsv_meas : MeasurableSet sv := isClosed_closure.measurableSet
    have hsu_open : OpensMeasurableSpace su :=
      ⟨MeasurableSpace.generateFrom_le fun _ hW ↦
        let ⟨_, hV, hEq⟩ := isOpen_induced_iff.mp hW
        hEq ▸ hV.measurableSet.preimage measurable_subtype_coe⟩
    have hsv_open : OpensMeasurableSpace sv :=
      ⟨MeasurableSpace.generateFrom_le fun _ hW ↦
        let ⟨_, hV, hEq⟩ := isOpen_induced_iff.mp hW
        hEq ▸ hV.measurableSet.preimage measurable_subtype_coe⟩
    have hprod_open : OpensMeasurableSpace (su × sv) := by
      refine ⟨MeasurableSpace.generateFrom_le fun W hW ↦ ?_⟩
      have hb := (TopologicalSpace.isBasis_countableBasis su).prod
        (TopologicalSpace.isBasis_countableBasis sv)
      have hb_cnt : (Set.image2 (· ×ˢ ·) (TopologicalSpace.countableBasis su)
          (TopologicalSpace.countableBasis sv)).Countable :=
        (TopologicalSpace.countable_countableBasis su).image2
          (TopologicalSpace.countable_countableBasis sv) _
      obtain ⟨U_set, hU_sub, hU_eq⟩ := hb.open_eq_sUnion hW
      rw [hU_eq]
      refine MeasurableSet.sUnion (hb_cnt.mono hU_sub) fun S hS ↦ ?_
      rcases hU_sub hS with ⟨A, hA, B, hB, rfl⟩
      have hA_open : IsOpen A := TopologicalSpace.isOpen_of_mem_countableBasis hA
      have hB_open : IsOpen B := TopologicalSpace.isOpen_of_mem_countableBasis hB
      exact hA_open.measurableSet.prod hB_open.measurableSet
    let u₀ : su := ⟨u ω₀, subset_closure (Set.mem_range_self ω₀)⟩
    let v₀ : sv := ⟨v ω₀, subset_closure (Set.mem_range_self ω₀)⟩
    let projU : U → su := by
      classical
      exact fun x ↦ if hx : x ∈ su then ⟨x, hx⟩ else u₀
    let projV : V → sv := by
      classical
      exact fun y ↦ if hy : y ∈ sv then ⟨y, hy⟩ else v₀
    have hprojU_meas : Measurable projU := by
      classical
      have hfun : (fun x ↦ (projU x : U)) = fun x ↦ if x ∈ su then x else u ω₀ := by
        ext x
        simp only [projU]
        split_ifs <;> rfl
      exact (by rw [hfun]; exact Measurable.ite hsu_meas measurable_id measurable_const :
        Measurable (fun x ↦ (projU x : U))).subtype_mk
    have hprojV_meas : Measurable projV := by
      classical
      have hfun : (fun y ↦ (projV y : V)) = fun y ↦ if y ∈ sv then y else v ω₀ := by
        ext y
        simp only [projV]
        split_ifs <;> rfl
      exact (by rw [hfun]; exact Measurable.ite hsv_meas measurable_id measurable_const :
        Measurable (fun y ↦ (projV y : V))).subtype_mk
    let fSub : su × sv → E := fun q ↦ f (q.1.1, q.2.1)
    have hfSub_cont : Continuous fSub :=
      hf.comp (continuous_subtype_val.prodMap continuous_subtype_val)
    have hfSub_sm : StronglyMeasurable fSub :=
      @Continuous.stronglyMeasurable _ _ _ _ hprod_open _ _ (by infer_instance) fSub hfSub_cont
    let g : U × V → E := fun p ↦ fSub (projU p.1, projV p.2)
    have hg_sm : StronglyMeasurable g :=
      hfSub_sm.comp_measurable ((hprojU_meas.comp measurable_fst).prodMk
        (hprojV_meas.comp measurable_snd))
    refine ⟨g, hg_sm, ?_⟩
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (t := (su ×ˢ sv)ᶜ) (fun p hp ↦ ?_) ?_
    · contrapose! hp
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod] at hp
      simp only [Set.mem_ofPred_eq, not_not, g, fSub, projU, projV, hp.1, hp.2, ↓reduceDIte]
    · have huv_meas : Measurable (fun ω ↦ (u ω, v ω)) := hu.measurable.prodMk hv.measurable
      rw [Measure.map_apply huv_meas (hsu_meas.prod hsv_meas).compl]
      have hempty : (fun ω ↦ (u ω, v ω)) ⁻¹' (su ×ˢ sv)ᶜ = ∅ := by
        ext ω
        simp [su, sv, subset_closure (Set.mem_range_self ω)]
      rw [hempty, measure_empty]
  · have : IsEmpty Ω := not_nonempty_iff.mp hne
    rw [Measure.eq_zero_of_isEmpty P, Measure.map_zero]
    exact aestronglyMeasurable_zero_measure f

end ContinuityAndGrowth

section BlockFubini

private noncomputable def realInnerSL (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y z ↦ inner_add_right x y z
          map_smul' := fun c y ↦ real_inner_smul_right x y c }
      map_add' := fun x y ↦ by ext z; exact inner_add_left x y z
      map_smul' := fun c x ↦ by ext z; exact real_inner_smul_left x z c }
    1 (fun x y ↦ by simpa using abs_real_inner_le_norm x y)

theorem indepFun_of_blockSigma {ι Ω : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : ∀ i, Ω → β i}
    (hξ_meas : ∀ i, Measurable (ξ i)) (hξ_indep : iIndepFun ξ P)
    {S T : Set ι} (hST : Disjoint S T) {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {X : Ω → γ} {Y : Ω → δ}
    (hX : Measurable[blockSigma ξ S] X) (hY : Measurable[blockSigma ξ T] Y) :
    IndepFun X Y P :=
  indepFun_of_measurable_blockSigma (hξ_indep.precomp Subtype.val_injective)
    (fun i _ ↦ hξ_meas i) hST hX hY

theorem stronglyMeasurable_of_blockSigma {ι Ω E : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [MeasurableSpace Ω] [TopologicalSpace E]
    {ξ : ∀ i, Ω → β i} (hξ_meas : ∀ i, Measurable (ξ i)) {S : Set ι} {X : Ω → E}
    (hX : StronglyMeasurable[blockSigma ξ S] X) : StronglyMeasurable X :=
  hX.mono (blockSigma_le S fun i _ ↦ hξ_meas i)

theorem measurable_of_blockSigma {ι Ω E : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [MeasurableSpace Ω] [MeasurableSpace E]
    {ξ : ∀ i, Ω → β i} (hξ_meas : ∀ i, Measurable (ξ i)) {S : Set ι} {X : Ω → E}
    (hX : Measurable[blockSigma ξ S] X) : Measurable X :=
  hX.mono (blockSigma_le S fun i _ ↦ hξ_meas i) le_rfl

theorem memLp_comp_of_indepFun {E Ω α Ωs' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ωs']
    {P : Measure Ω} [IsProbabilityMeasure P] {μ' : Measure Ωs'} [IsProbabilityMeasure μ']
    {G : α → Ωs' → E} {mean : α → E} {σ : ℝ}
    (hG_sm : StronglyMeasurable (fun p : α × Ωs' ↦ G p.1 p.2))
    (hG_mem : ∀ a, MemLp (G a) 2 μ') (hG_mean : ∀ a, ∫ s, G a s ∂μ' = mean a)
    (hG_var : ∀ a, ∫ s, ‖G a s - mean a‖ ^ 2 ∂μ' ≤ σ ^ 2)
    {A : Ω → α} {ξ' : Ω → Ωs'} (hA_meas : Measurable A)
    (hmean_aem : AEStronglyMeasurable mean (P.map A))
    (hξ'_meas : Measurable ξ') (hξ'_map : P.map ξ' = μ') (hIndep : IndepFun A ξ' P)
    (hmean_L2 : MemLp (fun ω ↦ mean (A ω)) 2 P) :
    MemLp (fun ω ↦ G (A ω) (ξ' ω)) 2 P := by
  have hprod_meas : Measurable (fun ω ↦ (A ω, ξ' ω)) := hA_meas.prodMk hξ'_meas
  have hmap_eq : P.map (fun ω ↦ (A ω, ξ' ω)) = (P.map A).prod μ' := by
    rw [← hξ'_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hA_meas.aemeasurable
      hξ'_meas.aemeasurable).1 hIndep
  have hG_comp_sm : StronglyMeasurable (fun ω ↦ G (A ω) (ξ' ω)) :=
    hG_sm.comp_measurable hprod_meas
  have hrhs_int_P : Integrable (fun ω ↦ ‖mean (A ω)‖ ^ 2 + σ ^ 2) P :=
    (hmean_L2.integrable_norm_pow (by norm_num)).add (integrable_const _)
  have hrhs_aem : AEStronglyMeasurable (fun a : α ↦ ‖mean a‖ ^ 2 + σ ^ 2) (P.map A) :=
    (hmean_aem.norm.pow 2).add aestronglyMeasurable_const
  have hrhs_int_map : Integrable (fun a : α ↦ ‖mean a‖ ^ 2 + σ ^ 2) (P.map A) :=
    (integrable_map_measure hrhs_aem hA_meas.aemeasurable).2 hrhs_int_P
  have hG_sq_sm : StronglyMeasurable (fun p : α × Ωs' ↦ ‖G p.1 p.2‖ ^ 2) := hG_sm.norm.pow 2
  have hG_sq_le_a : ∀ a : α, ∫ s, ‖G a s‖ ^ 2 ∂μ' ≤ ‖mean a‖ ^ 2 + σ ^ 2 := fun a ↦ by
    rw [Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance (hG_mem a), hG_mean a]
    exact add_le_add le_rfl (hG_var a)
  have hG_sq_prod_int : Integrable (fun p : α × Ωs' ↦ ‖G p.1 p.2‖ ^ 2) ((P.map A).prod μ') := by
    refine (integrable_prod_iff hG_sq_sm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun a ↦ (hG_mem a).integrable_norm_pow (by norm_num)
    · have hnorm_sm : StronglyMeasurable (fun a : α ↦ ∫ s, ‖‖G a s‖ ^ 2‖ ∂μ') :=
        hG_sq_sm.norm.integral_prod_right'
      refine hrhs_int_map.mono' hnorm_sm.aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ s, ‖‖G a s‖ ^ 2‖ ∂μ'
          = ∫ s, ‖G a s‖ ^ 2 ∂μ' := integral_congr_ae (Eventually.of_forall fun s ↦ by
              dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)])
        _ ≤ ‖mean a‖ ^ 2 + σ ^ 2 := hG_sq_le_a a
  have hG_sq_int_P : Integrable (fun ω ↦ ‖G (A ω) (ξ' ω)‖ ^ 2) P :=
    (integrable_map_measure hG_sq_sm.aestronglyMeasurable hprod_meas.aemeasurable).1
      (hmap_eq ▸ hG_sq_prod_int)
  exact (memLp_two_iff_integrable_sq_norm hG_comp_sm.aestronglyMeasurable).2 hG_sq_int_P

theorem integral_norm_sub_mean_sq_le_of_indepFun {E Ω α Ωs' : Type*}
    [NormedAddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ωs']
    {P : Measure Ω} [IsProbabilityMeasure P] {μ' : Measure Ωs'} [IsProbabilityMeasure μ']
    {G : α → Ωs' → E} {mean : α → E} {σ : ℝ}
    (hG_sm : StronglyMeasurable (fun p : α × Ωs' ↦ G p.1 p.2))
    (hG_var : ∀ a, ∫ s, ‖G a s - mean a‖ ^ 2 ∂μ' ≤ σ ^ 2)
    {A : Ω → α} {ξ' : Ω → Ωs'} (hA_meas : Measurable A)
    (hmean_aem : AEStronglyMeasurable mean (P.map A))
    (hξ'_meas : Measurable ξ') (hξ'_map : P.map ξ' = μ') (hIndep : IndepFun A ξ' P)
    (hG_comp_L2 : MemLp (fun ω ↦ G (A ω) (ξ' ω)) 2 P)
    (hmean_L2 : MemLp (fun ω ↦ mean (A ω)) 2 P) :
    ∫ ω, ‖G (A ω) (ξ' ω) - mean (A ω)‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have hprod_meas : Measurable (fun ω ↦ (A ω, ξ' ω)) := hA_meas.prodMk hξ'_meas
  have hmap_eq : P.map (fun ω ↦ (A ω, ξ' ω)) = (P.map A).prod μ' := by
    rw [← hξ'_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hA_meas.aemeasurable
      hξ'_meas.aemeasurable).1 hIndep
  have hmean_fst : AEStronglyMeasurable (fun p : α × Ωs' ↦ mean p.1) ((P.map A).prod μ') :=
    hmean_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hdiff_aem : AEStronglyMeasurable (fun p : α × Ωs' ↦ ‖G p.1 p.2 - mean p.1‖ ^ 2)
      ((P.map A).prod μ') :=
    ((hG_sm.aestronglyMeasurable.sub hmean_fst).norm.pow 2)
  have hdiff_aem_map : AEStronglyMeasurable (fun p : α × Ωs' ↦ ‖G p.1 p.2 - mean p.1‖ ^ 2)
      (P.map (fun ω ↦ (A ω, ξ' ω))) := hmap_eq ▸ hdiff_aem
  have hdiff_int_P : Integrable (fun ω ↦ ‖G (A ω) (ξ' ω) - mean (A ω)‖ ^ 2) P :=
    (hG_comp_L2.sub hmean_L2).integrable_norm_pow (by norm_num)
  have hdiff_prod_int :
      Integrable (fun p : α × Ωs' ↦ ‖G p.1 p.2 - mean p.1‖ ^ 2) ((P.map A).prod μ') := by
    rw [← hmap_eq]
    exact (integrable_map_measure hdiff_aem_map hprod_meas.aemeasurable).2 hdiff_int_P
  calc ∫ ω, ‖G (A ω) (ξ' ω) - mean (A ω)‖ ^ 2 ∂P
      = ∫ p : α × Ωs', ‖G p.1 p.2 - mean p.1‖ ^ 2 ∂(P.map (fun ω ↦ (A ω, ξ' ω))) := by
        rw [integral_map hprod_meas.aemeasurable hdiff_aem_map]
    _ = ∫ p : α × Ωs', ‖G p.1 p.2 - mean p.1‖ ^ 2 ∂((P.map A).prod μ') := by rw [hmap_eq]
    _ = ∫ a : α, (∫ s : Ωs', ‖G a s - mean a‖ ^ 2 ∂μ') ∂(P.map A) :=
        integral_prod _ hdiff_prod_int
    _ ≤ ∫ _a : α, σ ^ 2 ∂(P.map A) := by
        refine integral_mono ?_ (integrable_const _) (fun a ↦ hG_var a)
        exact hdiff_prod_int.integral_prod_left
    _ = σ ^ 2 := by simp

theorem integral_inner_sub_mean_eq_zero_of_indepFun {E Ω α Ωs' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ωs']
    {P : Measure Ω} [IsProbabilityMeasure P] {μ' : Measure Ωs'} [IsProbabilityMeasure μ']
    {G : α → Ωs' → E} {mean : α → E}
    (hG_sm : StronglyMeasurable (fun p : α × Ωs' ↦ G p.1 p.2))
    (hG_mem : ∀ a, MemLp (G a) 2 μ') (hG_mean : ∀ a, ∫ s, G a s ∂μ' = mean a)
    {Y : Ω → E} {A : Ω → α} {ξ' : Ω → Ωs'}
    (hA_meas : Measurable A) (hmean_aem : AEStronglyMeasurable mean (P.map A))
    (hξ'_meas : Measurable ξ') (hξ'_map : P.map ξ' = μ')
    (hIndep : IndepFun (fun ω ↦ (Y ω, A ω)) ξ' P)
    (hY_L2 : MemLp Y 2 P)
    (hG_comp_L2 : MemLp (fun ω ↦ G (A ω) (ξ' ω)) 2 P)
    (hmean_L2 : MemLp (fun ω ↦ mean (A ω)) 2 P) :
    ∫ ω, ⟪Y ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ ∂P = 0 := by
  have hY_aem : AEMeasurable Y P := hY_L2.aestronglyMeasurable.aemeasurable
  let Y' : Ω → E := hY_aem.mk Y
  have hYY' : Y =ᵐ[P] Y' := hY_aem.ae_eq_mk
  have hY'_meas : Measurable Y' := hY_aem.measurable_mk
  have hY'_L2 : MemLp Y' 2 P := hY_L2.ae_eq hYY'
  have hIndep' : IndepFun (fun ω ↦ (Y' ω, A ω)) ξ' P :=
    hIndep.congr (hYY'.mono fun ω hω ↦ Prod.ext hω rfl) EventuallyEq.rfl
  have hint_eq :
      ∫ ω, ⟪Y ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ ∂P =
        ∫ ω, ⟪Y' ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ ∂P :=
    integral_congr_ae (hYY'.mono fun ω hω ↦ by simp [hω])
  rw [hint_eq]
  have hYA_meas : Measurable (fun ω ↦ (Y' ω, A ω)) := hY'_meas.prodMk hA_meas
  have hprod_meas : Measurable (fun ω ↦ ((Y' ω, A ω), ξ' ω)) := hYA_meas.prodMk hξ'_meas
  have hmap_eq : P.map (fun ω ↦ ((Y' ω, A ω), ξ' ω)) = (P.map (fun ω ↦ (Y' ω, A ω))).prod μ' := by
    rw [← hξ'_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hYA_meas.aemeasurable
      hξ'_meas.aemeasurable).1 hIndep'
  have hf_aem : AEStronglyMeasurable
      (fun p : (E × α) × Ωs' ↦ ⟪p.1.1, G p.1.2 p.2 - mean p.1.2⟫_ℝ)
      ((P.map (fun ω ↦ (Y' ω, A ω))).prod μ') := by
    have hY_id : AEStronglyMeasurable (id : E → E) (P.map Y') :=
      hY'_L2.aestronglyMeasurable.aestronglyMeasurable_id_map
    have hfst_YA : AEStronglyMeasurable (Prod.fst : E × α → E)
        (P.map (fun ω ↦ (Y' ω, A ω))) := by
      have hmapY : Measure.map Prod.fst (P.map (fun ω ↦ (Y' ω, A ω))) = P.map Y' :=
        Measure.map_map measurable_fst hYA_meas
      have h1 : AEStronglyMeasurable (id : E → E)
          (Measure.map Prod.fst (P.map (fun ω ↦ (Y' ω, A ω)))) := hmapY ▸ hY_id
      exact h1.comp_measurable measurable_fst
    have hsnd_YA : AEStronglyMeasurable (fun q : E × α ↦ mean q.2)
        (P.map (fun ω ↦ (Y' ω, A ω))) := by
      have hmapA : Measure.map Prod.snd (P.map (fun ω ↦ (Y' ω, A ω))) = P.map A :=
        Measure.map_map measurable_snd hYA_meas
      have h1 : AEStronglyMeasurable mean
          (Measure.map Prod.snd (P.map (fun ω ↦ (Y' ω, A ω)))) := hmapA ▸ hmean_aem
      exact h1.comp_measurable measurable_snd
    have h1 : AEStronglyMeasurable (fun p : (E × α) × Ωs' ↦ p.1.1)
        ((P.map (fun ω ↦ (Y' ω, A ω))).prod μ') :=
      hfst_YA.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm1 : AEStronglyMeasurable (fun p : (E × α) × Ωs' ↦ mean p.1.2)
        ((P.map (fun ω ↦ (Y' ω, A ω))).prod μ') :=
      hsnd_YA.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hG1 : StronglyMeasurable (fun p : (E × α) × Ωs' ↦ G p.1.2 p.2) :=
      hG_sm.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.inner (hG1.aestronglyMeasurable.sub hm1)
  have hf_aem_map : AEStronglyMeasurable
      (fun p : (E × α) × Ωs' ↦ ⟪p.1.1, G p.1.2 p.2 - mean p.1.2⟫_ℝ)
      (P.map (fun ω ↦ ((Y' ω, A ω), ξ' ω))) := hmap_eq ▸ hf_aem
  have hint_P : Integrable (fun ω ↦ ⟪Y' ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 hY'_L2 (hG_comp_L2.sub hmean_L2))
  have hint_prod : Integrable (fun p : (E × α) × Ωs' ↦ ⟪p.1.1, G p.1.2 p.2 - mean p.1.2⟫_ℝ)
      ((P.map (fun ω ↦ (Y' ω, A ω))).prod μ') := by
    rw [← hmap_eq]
    exact (integrable_map_measure hf_aem_map hprod_meas.aemeasurable).2 hint_P
  calc ∫ ω, ⟪Y' ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ ∂P
      = ∫ p : (E × α) × Ωs', ⟪p.1.1, G p.1.2 p.2 - mean p.1.2⟫_ℝ
          ∂(P.map (fun ω ↦ ((Y' ω, A ω), ξ' ω))) := by
        rw [integral_map hprod_meas.aemeasurable hf_aem_map]
    _ = ∫ p : (E × α) × Ωs', ⟪p.1.1, G p.1.2 p.2 - mean p.1.2⟫_ℝ
          ∂((P.map (fun ω ↦ (Y' ω, A ω))).prod μ') := by rw [hmap_eq]
    _ = ∫ q : E × α, (∫ s : Ωs', ⟪q.1, G q.2 s - mean q.2⟫_ℝ ∂μ')
          ∂(P.map (fun ω ↦ (Y' ω, A ω))) :=
        integral_prod _ hint_prod
    _ = ∫ _q : E × α, (0 : ℝ) ∂(P.map (fun ω ↦ (Y' ω, A ω))) := by
        refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        have hint_q : Integrable (fun s : Ωs' ↦ G q.2 s - mean q.2) μ' :=
          ((hG_mem q.2).integrable one_le_two).sub (integrable_const _)
        dsimp only
        rw [integral_inner (𝕜 := ℝ) hint_q q.1,
          integral_sub ((hG_mem q.2).integrable one_le_two) (integrable_const _),
          hG_mean q.2, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
    _ = 0 := integral_zero _ _

theorem integral_inner_eq_inner_mean_of_indepFun {E Ω α Ωs' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ωs']
    {P : Measure Ω} [IsProbabilityMeasure P] {μ' : Measure Ωs'} [IsProbabilityMeasure μ']
    {G : α → Ωs' → E} {mean : α → E}
    (hG_sm : StronglyMeasurable (fun p : α × Ωs' ↦ G p.1 p.2))
    (hG_mem : ∀ a, MemLp (G a) 2 μ') (hG_mean : ∀ a, ∫ s, G a s ∂μ' = mean a)
    {Y : Ω → E} {A : Ω → α} {ξ' : Ω → Ωs'}
    (hA_meas : Measurable A) (hmean_aem : AEStronglyMeasurable mean (P.map A))
    (hξ'_meas : Measurable ξ') (hξ'_map : P.map ξ' = μ')
    (hIndep : IndepFun (fun ω ↦ (Y ω, A ω)) ξ' P)
    (hY_L2 : MemLp Y 2 P)
    (hG_comp_L2 : MemLp (fun ω ↦ G (A ω) (ξ' ω)) 2 P)
    (hmean_L2 : MemLp (fun ω ↦ mean (A ω)) 2 P) :
    ∫ ω, ⟪Y ω, G (A ω) (ξ' ω)⟫_ℝ ∂P = ∫ ω, ⟪Y ω, mean (A ω)⟫_ℝ ∂P := by
  have h1 : Integrable (fun ω ↦ ⟪Y ω, G (A ω) (ξ' ω)⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 hY_L2 hG_comp_L2)
  have h2 : Integrable (fun ω ↦ ⟪Y ω, mean (A ω)⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 hY_L2 hmean_L2)
  have hzero := integral_inner_sub_mean_eq_zero_of_indepFun hG_sm hG_mem hG_mean
    hA_meas hmean_aem hξ'_meas hξ'_map hIndep hY_L2 hG_comp_L2 hmean_L2
  have hsub :
      (fun ω ↦ ⟪Y ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ) =
        fun ω ↦ ⟪Y ω, G (A ω) (ξ' ω)⟫_ℝ - ⟪Y ω, mean (A ω)⟫_ℝ :=
    funext fun ω ↦ inner_sub_right _ _ _
  rw [hsub, integral_sub h1 h2] at hzero
  linarith

theorem integral_norm_sub_step_sq_eq_of_indepFun {E Ω α Ωs' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ωs']
    {P : Measure Ω} [IsProbabilityMeasure P] {μ' : Measure Ωs'} [IsProbabilityMeasure μ']
    {G : α → Ωs' → E} {mean : α → E}
    (hG_sm : StronglyMeasurable (fun p : α × Ωs' ↦ G p.1 p.2))
    (hG_mem : ∀ a, MemLp (G a) 2 μ') (hG_mean : ∀ a, ∫ s, G a s ∂μ' = mean a)
    {Z : Ω → E} {A : Ω → α} {ξ' : Ω → Ωs'}
    (hA_meas : Measurable A) (hmean_aem : AEStronglyMeasurable mean (P.map A))
    (hξ'_meas : Measurable ξ') (hξ'_map : P.map ξ' = μ')
    (hIndep : IndepFun (fun ω ↦ (Z ω, A ω)) ξ' P)
    (hZ_L2 : MemLp Z 2 P)
    (hG_comp_L2 : MemLp (fun ω ↦ G (A ω) (ξ' ω)) 2 P)
    (hmean_L2 : MemLp (fun ω ↦ mean (A ω)) 2 P) (η : ℝ) :
    ∫ ω, ‖Z ω - η • G (A ω) (ξ' ω)‖ ^ 2 ∂P =
      ∫ ω, ‖Z ω - η • mean (A ω)‖ ^ 2 ∂P +
        η ^ 2 * ∫ ω, ‖G (A ω) (ξ' ω) - mean (A ω)‖ ^ 2 ∂P := by
  have hY_L2 : MemLp (fun ω ↦ Z ω - η • mean (A ω)) 2 P := hZ_L2.sub (hmean_L2.const_smul η)
  have hIndepA : IndepFun A ξ' P := by
    change IndepFun (Prod.snd ∘ (fun ω ↦ (Z ω, A ω))) (id ∘ ξ') P
    exact hIndep.comp measurable_snd measurable_id
  have hmean_ae_mk : (fun ω ↦ mean (A ω)) =ᵐ[P] fun ω ↦ hmean_aem.aemeasurable.mk mean (A ω) :=
    ae_of_ae_map hA_meas.aemeasurable hmean_aem.aemeasurable.ae_eq_mk
  have hIndepM_mk : IndepFun (fun ω ↦ (hmean_aem.aemeasurable.mk mean (A ω), A ω)) ξ' P :=
    hIndepA.comp (hmean_aem.aemeasurable.measurable_mk.prodMk measurable_id) measurable_id
  have hIndepM : IndepFun (fun ω ↦ (mean (A ω), A ω)) ξ' P :=
    hIndepM_mk.congr (hmean_ae_mk.mono fun ω hω ↦ Prod.ext hω.symm rfl) EventuallyEq.rfl
  have hcrossZ : ∫ ω, ⟪Z ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ ∂P = 0 :=
    integral_inner_sub_mean_eq_zero_of_indepFun hG_sm hG_mem hG_mean
      hA_meas hmean_aem hξ'_meas hξ'_map hIndep hZ_L2 hG_comp_L2 hmean_L2
  have hcrossM : ∫ ω, ⟪mean (A ω), G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ ∂P = 0 :=
    integral_inner_sub_mean_eq_zero_of_indepFun hG_sm hG_mem hG_mean
      hA_meas hmean_aem hξ'_meas hξ'_map hIndepM hmean_L2 hG_comp_L2 hmean_L2
  have hexpand :
      (fun ω ↦ ‖Z ω - η • G (A ω) (ξ' ω)‖ ^ 2) =
        fun ω ↦ ‖Z ω - η • mean (A ω)‖ ^ 2 -
          2 * η * ⟪Z ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ +
          2 * η ^ 2 * ⟪mean (A ω), G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ +
          η ^ 2 * ‖G (A ω) (ξ' ω) - mean (A ω)‖ ^ 2 := by
    ext ω
    have hsplit : Z ω - η • G (A ω) (ξ' ω) =
        (Z ω - η • mean (A ω)) - η • (G (A ω) (ξ' ω) - mean (A ω)) := by
      simp [smul_sub]
    rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, inner_sub_left, real_inner_smul_left]
    ring
  have hint1 : Integrable (fun ω ↦ ‖Z ω - η • mean (A ω)‖ ^ 2) P :=
    hY_L2.integrable_norm_pow (by norm_num)
  have hint2a : Integrable (fun ω ↦ 2 * η * ⟪Z ω, G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ) P :=
    (memLp_one_iff_integrable.mp
      ((realInnerSL E).memLp_of_bilin 1 hZ_L2 (hG_comp_L2.sub hmean_L2))).const_mul (2 * η)
  have hint2b : Integrable (fun ω ↦ 2 * η ^ 2 * ⟪mean (A ω), G (A ω) (ξ' ω) - mean (A ω)⟫_ℝ) P :=
    (memLp_one_iff_integrable.mp
      ((realInnerSL E).memLp_of_bilin 1 hmean_L2 (hG_comp_L2.sub hmean_L2))).const_mul (2 * η ^ 2)
  have hint3 : Integrable (fun ω ↦ η ^ 2 * ‖G (A ω) (ξ' ω) - mean (A ω)‖ ^ 2) P :=
    ((hG_comp_L2.sub hmean_L2).integrable_norm_pow (by norm_num)).const_mul (η ^ 2)
  have hi1 := integral_add ((hint1.sub hint2a).add hint2b) hint3
  have hi2 := integral_add (hint1.sub hint2a) hint2b
  have hi3 := integral_sub hint1 hint2a
  dsimp only [Pi.add_apply, Pi.sub_apply] at hi1 hi2 hi3
  rw [hexpand, hi1, hi2, hi3, integral_const_mul, integral_const_mul, integral_const_mul,
    hcrossZ, hcrossM, mul_zero, mul_zero, sub_zero, add_zero]

theorem integral_norm_sum_sq_eq_sum_of_pairwise_inner_zero {ι E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {X : ι → Ω → E}
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, ⟪X i ω, X j ω⟫_ℝ ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
  have hexp :
      (fun ω ↦ ‖∑ i ∈ s, X i ω‖ ^ 2) =
        fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, ⟪X i ω, X j ω⟫_ℝ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) P := fun i hi j hj ↦
    memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 (hX i hi) (hX j hj))
  have hint_i : ∀ i ∈ s, Integrable (fun ω ↦ ∑ j ∈ s, ⟪X i ω, X j ω⟫_ℝ) P := fun i hi ↦
    integrable_finsetSum s fun j hj ↦ hint i hi j hj
  rw [hexp, integral_finsetSum s fun i hi ↦ hint_i i hi]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s fun j hj ↦ hint i hi j hj]
  refine (Finset.sum_eq_single i (fun j hj hne ↦ horth i hi j hj hne.symm)
    (fun hnot ↦ absurd hi hnot)).trans ?_
  simp_rw [real_inner_self_eq_norm_sq]

end BlockFubini

end Papers.arxiv_2305_15157
