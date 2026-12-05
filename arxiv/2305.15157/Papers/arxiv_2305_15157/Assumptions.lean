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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Setup and Assumptions 1–3

Formalizes the partially personalized decentralized objective,
Assumptions 1–3, the relative cross-sensitivity parameter `χ`, and the per-sample
smoothness condition needed for DFedSalt SAM updates.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section ObjectivesAndAssumptions

/-- Global partially personalized objective `F(u, V) = (1/m) ∑ᵢ Fᵢ(u, vᵢ)` from equation (2). -/
def avgObj {m : ℕ} {U : Type*} {V : Fin m → Type*} (F : (i : Fin m) → U → V i → ℝ)
    (u : U) (v : (i : Fin m) → V i) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, F i u (v i)

theorem avgObj_def {m : ℕ} {U : Type*} {V : Fin m → Type*} (F : (i : Fin m) → U → V i → ℝ)
    (u : U) (v : (i : Fin m) → V i) :
    avgObj F u v = (m : ℝ)⁻¹ * ∑ i : Fin m, F i u (v i) := by
  rfl

@[simp]
theorem avgObj_apply {m : ℕ} {U : Type*} {V : Fin m → Type*} (F : (i : Fin m) → U → V i → ℝ)
    (u : U) (v : (i : Fin m) → V i) :
    avgObj F u v = (m : ℝ)⁻¹ * ∑ i : Fin m, F i u (v i) := by
  rfl

/-- Average shared-parameter gradient `∇_u F(u, V) = (1/m) ∑ᵢ ∇_u Fᵢ(u, vᵢ)`. -/
def avgGradU {m : ℕ} {U : Type*} [AddCommMonoid U] [SMul ℝ U] {V : Fin m → Type*}
    (gradU : (i : Fin m) → U → V i → U) (u : U) (v : (i : Fin m) → V i) : U :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, gradU i u (v i)

theorem avgGradU_def {m : ℕ} {U : Type*} [AddCommMonoid U] [SMul ℝ U] {V : Fin m → Type*}
    (gradU : (i : Fin m) → U → V i → U) (u : U) (v : (i : Fin m) → V i) :
    avgGradU gradU u v = (m : ℝ)⁻¹ • ∑ i : Fin m, gradU i u (v i) := by
  rfl

@[simp]
theorem avgGradU_apply {m : ℕ} {U : Type*} [AddCommMonoid U] [SMul ℝ U] {V : Fin m → Type*}
    (gradU : (i : Fin m) → U → V i → U) (u : U) (v : (i : Fin m) → V i) :
    avgGradU gradU u v = (m : ℝ)⁻¹ • ∑ i : Fin m, gradU i u (v i) := by
  rfl

/-- Relative cross-sensitivity `χ = max(L_{uv}, L_{vu}) / √(L_u L_v)` from Assumption 1. -/
def crossSensitivity (Lu Lv Luv Lvu : ℝ) : ℝ :=
  max Luv Lvu / Real.sqrt (Lu * Lv)

theorem crossSensitivity_def (Lu Lv Luv Lvu : ℝ) :
    crossSensitivity Lu Lv Luv Lvu = max Luv Lvu / Real.sqrt (Lu * Lv) := by
  rfl

theorem crossSensitivity_nonneg {Lu Lv Luv Lvu : ℝ} (hLuv : 0 ≤ Luv) :
    0 ≤ crossSensitivity Lu Lv Luv Lvu :=
  div_nonneg (le_max_of_le_left hLuv) (Real.sqrt_nonneg _)

theorem Lvu_sq_div_Lu_sq_le_crossSensitivity {Lu Lv Luv Lvu : ℝ}
    (hLu : 0 < Lu) (hLv : 0 < Lv) (hLvu : 0 ≤ Lvu) :
    Lvu ^ 2 / Lu ^ 2 ≤ (crossSensitivity Lu Lv Luv Lvu) ^ 2 * Lv / Lu := by
  have hmax : Lvu ≤ max Luv Lvu := le_max_right _ _
  have hsq : Lvu ^ 2 ≤ (max Luv Lvu) ^ 2 := pow_le_pow_left₀ hLvu hmax 2
  have hmul : 0 < Lu * Lv := mul_pos hLu hLv
  have hsqrt_sq : (Real.sqrt (Lu * Lv)) ^ 2 = Lu * Lv := Real.sq_sqrt hmul.le
  rw [crossSensitivity_def, div_pow, hsqrt_sq]
  have hrhs : (max Luv Lvu) ^ 2 / (Lu * Lv) * Lv / Lu = (max Luv Lvu) ^ 2 / Lu ^ 2 := by
    field_simp [hLu.ne', hLv.ne']
  rw [hrhs]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg Lu)

theorem Lvu_sq_div_Lv_le_crossSensitivity {Lu Lv Luv Lvu : ℝ}
    (hLu : 0 < Lu) (hLv : 0 < Lv) (hLvu : 0 ≤ Lvu) :
    Lvu ^ 2 / Lv ≤ (crossSensitivity Lu Lv Luv Lvu) ^ 2 * Lu := by
  have hmax : Lvu ≤ max Luv Lvu := le_max_right _ _
  have hsq : Lvu ^ 2 ≤ (max Luv Lvu) ^ 2 := pow_le_pow_left₀ hLvu hmax 2
  have hmul : 0 < Lu * Lv := mul_pos hLu hLv
  have hsqrt_sq : (Real.sqrt (Lu * Lv)) ^ 2 = Lu * Lv := Real.sq_sqrt hmul.le
  rw [crossSensitivity_def, div_pow, hsqrt_sq]
  have hrhs : (max Luv Lvu) ^ 2 / (Lu * Lv) * Lu = (max Luv Lvu) ^ 2 / Lv := by
    field_simp [hLu.ne', hLv.ne']
  rw [hrhs]
  exact div_le_div_of_nonneg_right hsq hLv.le

/-- **Assumption 1**: Each client loss `Fᵢ(u, vᵢ)` has `L_u`- and
`L_v`-Lipschitz partial gradients and `L_{uv}`-, `L_{vu}`-cross-Lipschitz gradients. -/
def IsPartialSmooth {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (Lu Lv Luv Lvu : ℝ) (F : (i : Fin m) → U → V i → ℝ)
    (gradU : (i : Fin m) → U → V i → U) (gradV : (i : Fin m) → U → V i → V i) : Prop :=
  0 ≤ Lu ∧ 0 ≤ Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu ∧
    (∀ i : Fin m, ∀ v : V i,
      TauCeti.HasLipschitzGrad Lu (fun u ↦ F i u v) (fun u ↦ gradU i u v)) ∧
    (∀ i : Fin m, ∀ u : U, TauCeti.HasLipschitzGrad Lv (F i u) (gradV i u)) ∧
    (∀ (i : Fin m) (u : U) (v₁ v₂ : V i),
      ‖gradU i u v₁ - gradU i u v₂‖ ≤ Luv * ‖v₁ - v₂‖) ∧
    (∀ (i : Fin m) (u₁ u₂ : U) (v : V i),
      ‖gradV i u₁ v - gradV i u₂ v‖ ≤ Lvu * ‖u₁ - u₂‖)

theorem isPartialSmooth_def {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (Lu Lv Luv Lvu : ℝ) (F : (i : Fin m) → U → V i → ℝ)
    (gradU : (i : Fin m) → U → V i → U) (gradV : (i : Fin m) → U → V i → V i) :
    IsPartialSmooth Lu Lv Luv Lvu F gradU gradV =
      (0 ≤ Lu ∧ 0 ≤ Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu ∧
        (∀ i : Fin m, ∀ v : V i,
          TauCeti.HasLipschitzGrad Lu (fun u ↦ F i u v) (fun u ↦ gradU i u v)) ∧
        (∀ i : Fin m, ∀ u : U, TauCeti.HasLipschitzGrad Lv (F i u) (gradV i u)) ∧
        (∀ (i : Fin m) (u : U) (v₁ v₂ : V i),
          ‖gradU i u v₁ - gradU i u v₂‖ ≤ Luv * ‖v₁ - v₂‖) ∧
        (∀ (i : Fin m) (u₁ u₂ : U) (v : V i),
          ‖gradV i u₁ v - gradV i u₂ v‖ ≤ Lvu * ‖u₁ - u₂‖)) := by
  rfl

@[simp]
theorem isPartialSmooth_iff {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {Lu Lv Luv Lvu : ℝ} {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i} :
    IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ↔
      0 ≤ Lu ∧ 0 ≤ Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu ∧
        (∀ i : Fin m, ∀ v : V i,
          TauCeti.HasLipschitzGrad Lu (fun u ↦ F i u v) (fun u ↦ gradU i u v)) ∧
        (∀ i : Fin m, ∀ u : U, TauCeti.HasLipschitzGrad Lv (F i u) (gradV i u)) ∧
        (∀ (i : Fin m) (u : U) (v₁ v₂ : V i),
          ‖gradU i u v₁ - gradU i u v₂‖ ≤ Luv * ‖v₁ - v₂‖) ∧
        (∀ (i : Fin m) (u₁ u₂ : U) (v : V i),
          ‖gradV i u₁ v - gradV i u₂ v‖ ≤ Lvu * ‖u₁ - u₂‖) :=
  Iff.rfl

namespace IsPartialSmooth

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Lu Lv Luv Lvu : ℝ} {F : (i : Fin m) → U → V i → ℝ}
  {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}

theorem nonneg_Lu (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) : 0 ≤ Lu := h.1
theorem nonneg_Lv (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) : 0 ≤ Lv := h.2.1
theorem nonneg_Luv (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) : 0 ≤ Luv := h.2.2.1
theorem nonneg_Lvu (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) : 0 ≤ Lvu := h.2.2.2.1

theorem smoothU (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (i : Fin m) (v : V i) :
    TauCeti.HasLipschitzGrad Lu (fun u ↦ F i u v) (fun u ↦ gradU i u v) :=
  h.2.2.2.2.1 i v

theorem smoothV (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (i : Fin m) (u : U) :
    TauCeti.HasLipschitzGrad Lv (F i u) (gradV i u) :=
  h.2.2.2.2.2.1 i u

theorem lipschitzUV (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (i : Fin m) (u : U) (v₁ v₂ : V i) :
    ‖gradU i u v₁ - gradU i u v₂‖ ≤ Luv * ‖v₁ - v₂‖ :=
  h.2.2.2.2.2.2.1 i u v₁ v₂

theorem lipschitzVU (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (i : Fin m) (u₁ u₂ : U) (v : V i) :
    ‖gradV i u₁ v - gradV i u₂ v‖ ≤ Lvu * ‖u₁ - u₂‖ :=
  h.2.2.2.2.2.2.2 i u₁ u₂ v

theorem hasLipschitzGrad_avgObj [NeZero m]
    (h : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) (v : (i : Fin m) → V i) :
    TauCeti.HasLipschitzGrad Lu (fun u ↦ avgObj F u v) (fun u ↦ avgGradU gradU u v) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨h.nonneg_Lu, ?_, ?_⟩
  · intro u
    have hsum : HasFDerivAt (fun x : U ↦ ∑ i : Fin m, F i x (v i))
        (∑ i : Fin m, innerSL ℝ (gradU i u (v i))) u :=
      HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (h.smoothU i (v i)).hasFDerivAt u
    have hsmul : HasFDerivAt (fun x : U ↦ avgObj F x v)
        ((m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (gradU i u (v i))) u := by
      simpa [avgObj_apply, smul_eq_mul] using hsum.fun_const_smul ((m : ℝ)⁻¹)
    have hlin : (m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (gradU i u (v i)) =
        innerSL ℝ (avgGradU gradU u v) := by
      ext y
      simp [smul_apply, avgGradU_apply]
    rwa [hlin] at hsmul
  · intro u₁ u₂
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    rw [avgGradU_apply, avgGradU_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (gradU i u₁ (v i) - gradU i u₂ (v i))‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradU i u₁ (v i) - gradU i u₂ (v i)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, Lu * ‖u₁ - u₂‖ := by
          gcongr with i
          exact (h.smoothU i (v i)).lipschitz u₁ u₂
      _ = Lu * ‖u₁ - u₂‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hm_pos.ne', one_mul]

end IsPartialSmooth

/-- **Assumption 2**: Unbiasedness and bounded variance for
stochastic partial gradients `stocGradU`, `stocGradV` under client sample distributions `μᵢ`. -/
def IsBoundedStocGradVar {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)]
    (σu σv : ℝ)
    (gradU : (i : Fin m) → U → V i → U) (gradV : (i : Fin m) → U → V i → V i)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (μ : (i : Fin m) → Measure (Ωs i)) : Prop :=
  0 ≤ σu ∧ 0 ≤ σv ∧
    (∀ i u v, MemLp (stocGradU i u v) 2 (μ i)) ∧
    (∀ i u v, MemLp (stocGradV i u v) 2 (μ i)) ∧
    (∀ i u v, ∫ ξ, stocGradU i u v ξ ∂(μ i) = gradU i u v) ∧
    (∀ i u v, ∫ ξ, stocGradV i u v ξ ∂(μ i) = gradV i u v) ∧
    (∀ i u v, ∫ ξ, ‖stocGradU i u v ξ - gradU i u v‖ ^ 2 ∂(μ i) ≤ σu ^ 2) ∧
    (∀ i u v, ∫ ξ, ‖stocGradV i u v ξ - gradV i u v‖ ^ 2 ∂(μ i) ≤ σv ^ 2)

theorem isBoundedStocGradVar_def {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)]
    (σu σv : ℝ) (gradU : (i : Fin m) → U → V i → U) (gradV : (i : Fin m) → U → V i → V i)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (μ : (i : Fin m) → Measure (Ωs i)) :
    IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ =
      (0 ≤ σu ∧ 0 ≤ σv ∧
        (∀ i u v, MemLp (stocGradU i u v) 2 (μ i)) ∧
        (∀ i u v, MemLp (stocGradV i u v) 2 (μ i)) ∧
        (∀ i u v, ∫ ξ, stocGradU i u v ξ ∂(μ i) = gradU i u v) ∧
        (∀ i u v, ∫ ξ, stocGradV i u v ξ ∂(μ i) = gradV i u v) ∧
        (∀ i u v, ∫ ξ, ‖stocGradU i u v ξ - gradU i u v‖ ^ 2 ∂(μ i) ≤ σu ^ 2) ∧
        (∀ i u v, ∫ ξ, ‖stocGradV i u v ξ - gradV i u v‖ ^ 2 ∂(μ i) ≤ σv ^ 2)) := by
  rfl

@[simp]
theorem isBoundedStocGradVar_iff {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)]
    {σu σv : ℝ} {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {μ : (i : Fin m) → Measure (Ωs i)} :
    IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ↔
      0 ≤ σu ∧ 0 ≤ σv ∧
        (∀ i u v, MemLp (stocGradU i u v) 2 (μ i)) ∧
        (∀ i u v, MemLp (stocGradV i u v) 2 (μ i)) ∧
        (∀ i u v, ∫ ξ, stocGradU i u v ξ ∂(μ i) = gradU i u v) ∧
        (∀ i u v, ∫ ξ, stocGradV i u v ξ ∂(μ i) = gradV i u v) ∧
        (∀ i u v, ∫ ξ, ‖stocGradU i u v ξ - gradU i u v‖ ^ 2 ∂(μ i) ≤ σu ^ 2) ∧
        (∀ i u v, ∫ ξ, ‖stocGradV i u v ξ - gradV i u v‖ ^ 2 ∂(μ i) ≤ σv ^ 2) :=
  Iff.rfl

namespace IsBoundedStocGradVar

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)]
  {σu σv : ℝ} {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
  {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
  {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
  {μ : (i : Fin m) → Measure (Ωs i)}

theorem nonneg_u (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ) :
    0 ≤ σu := h.1
theorem nonneg_v (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ) :
    0 ≤ σv := h.2.1
theorem memLp_u (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (i : Fin m) (u : U) (v : V i) : MemLp (stocGradU i u v) 2 (μ i) := h.2.2.1 i u v
theorem memLp_v (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (i : Fin m) (u : U) (v : V i) : MemLp (stocGradV i u v) 2 (μ i) := h.2.2.2.1 i u v
theorem unbiased_u (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (i : Fin m) (u : U) (v : V i) : ∫ ξ, stocGradU i u v ξ ∂(μ i) = gradU i u v :=
  h.2.2.2.2.1 i u v
theorem unbiased_v (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (i : Fin m) (u : U) (v : V i) : ∫ ξ, stocGradV i u v ξ ∂(μ i) = gradV i u v :=
  h.2.2.2.2.2.1 i u v
theorem var_u (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (i : Fin m) (u : U) (v : V i) :
    ∫ ξ, ‖stocGradU i u v ξ - gradU i u v‖ ^ 2 ∂(μ i) ≤ σu ^ 2 :=
  h.2.2.2.2.2.2.1 i u v
theorem var_v (h : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (i : Fin m) (u : U) (v : V i) :
    ∫ ξ, ‖stocGradV i u v ξ - gradV i u v‖ ^ 2 ∂(μ i) ≤ σv ^ 2 :=
  h.2.2.2.2.2.2.2 i u v

end IsBoundedStocGradVar

/-- **Assumption 3**: Partial gradient diversity
`(1/m) ∑ᵢ ‖∇_u Fᵢ(uᵢ, vᵢ) - ∇_u F(uᵢ, V)‖² ≤ δ²` across all `u : Fin m → U` and `V`. -/
def IsPartialGradDiversity {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} (δ : ℝ) (gradU : (i : Fin m) → U → V i → U) : Prop :=
  0 ≤ δ ∧ ∀ (u : Fin m → U) (v : (i : Fin m) → V i),
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradU i (u i) (v i) - avgGradU gradU (u i) v‖ ^ 2 ≤ δ ^ 2

theorem isPartialGradDiversity_def {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} (δ : ℝ) (gradU : (i : Fin m) → U → V i → U) :
    IsPartialGradDiversity δ gradU =
      (0 ≤ δ ∧ ∀ (u : Fin m → U) (v : (i : Fin m) → V i),
        (m : ℝ)⁻¹ * ∑ i : Fin m,
          ‖gradU i (u i) (v i) - avgGradU gradU (u i) v‖ ^ 2 ≤ δ ^ 2) := by
  rfl

@[simp]
theorem isPartialGradDiversity_iff {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} {δ : ℝ} {gradU : (i : Fin m) → U → V i → U} :
    IsPartialGradDiversity δ gradU ↔
      0 ≤ δ ∧ ∀ (u : Fin m → U) (v : (i : Fin m) → V i),
        (m : ℝ)⁻¹ * ∑ i : Fin m,
          ‖gradU i (u i) (v i) - avgGradU gradU (u i) v‖ ^ 2 ≤ δ ^ 2 :=
  Iff.rfl

theorem IsPartialGradDiversity.nonneg {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} {δ : ℝ} {gradU : (i : Fin m) → U → V i → U}
    (h : IsPartialGradDiversity δ gradU) : 0 ≤ δ := h.1

theorem IsPartialGradDiversity.bound {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} {δ : ℝ} {gradU : (i : Fin m) → U → V i → U}
    (h : IsPartialGradDiversity δ gradU) (u : Fin m → U) (v : (i : Fin m) → V i) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradU i (u i) (v i) - avgGradU gradU (u i) v‖ ^ 2 ≤ δ ^ 2 :=
  h.2 u v

theorem IsPartialGradDiversity.bound_const {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [Module ℝ U] {V : Fin m → Type*} {δ : ℝ} {gradU : (i : Fin m) → U → V i → U}
    (h : IsPartialGradDiversity δ gradU) (u : U) (v : (i : Fin m) → V i) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradU i u (v i) - avgGradU gradU u v‖ ^ 2 ≤ δ ^ 2 :=
  h.2 (fun _ ↦ u) v

/-- Implicit per-sample `L_u`-smoothness of stochastic gradients `∇_u Fᵢ(·, vᵢ; ξᵢ)`, needed for
the DFedSalt SAM gradient-perturbation bound (`09_appendix.tex:258, 580`). -/
def IsPerSampleUSmooth {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*}
    (Lu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U) : Prop :=
  0 ≤ Lu ∧ ∀ (i : Fin m) (u₁ u₂ : U) (v : V i) (ξ : Ωs i),
    ‖stocGradU i u₁ v ξ - stocGradU i u₂ v ξ‖ ≤ Lu * ‖u₁ - u₂‖

theorem isPerSampleUSmooth_def {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*}
    (Lu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U) :
    IsPerSampleUSmooth Lu stocGradU =
      (0 ≤ Lu ∧ ∀ (i : Fin m) (u₁ u₂ : U) (v : V i) (ξ : Ωs i),
        ‖stocGradU i u₁ v ξ - stocGradU i u₂ v ξ‖ ≤ Lu * ‖u₁ - u₂‖) := by
  rfl

@[simp]
theorem isPerSampleUSmooth_iff {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*}
    {Lu : ℝ} {stocGradU : (i : Fin m) → U → V i → Ωs i → U} :
    IsPerSampleUSmooth Lu stocGradU ↔
      0 ≤ Lu ∧ ∀ (i : Fin m) (u₁ u₂ : U) (v : V i) (ξ : Ωs i),
        ‖stocGradU i u₁ v ξ - stocGradU i u₂ v ξ‖ ≤ Lu * ‖u₁ - u₂‖ :=
  Iff.rfl

end ObjectivesAndAssumptions

end Papers.arxiv_2305_15157
