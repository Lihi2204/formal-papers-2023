/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import Papers.arxiv_2308_03981.Defs

import PaperLib.NumberTheory.Height.PolyEval
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.NumberTheory.Height.NumberField

/-!
# Section 3: Generalized Weights and Boundary Northcott Numbers (`arxiv-2308.03981`)

This module formalizes Section 3 (`Weights`) of Masao Okazaki and Kaoru Sano,
*Northcott numbers for generalized weighted Weil heights* (`arXiv:2308.03981`,
DOI `10.4064/aa230919-9-7`), establishing the Bogomolov-to-Northcott boundary transition under
asymptotically dominating weights, the exact characterization of sets admitting a weight with
positive finite Northcott number, and the consequence for arbitrary infinite algebraic extensions
of `ℚ`.

## Main declarations

* `hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_bogomolov`: general boundary
  transition without eventual monotonicity assumptions on the positive weight functions `w, u`.
* `hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_isWeight`: weight specialization
  (`IsWeight w`, `IsWeight u`) of the Bogomolov-to-Northcott boundary proposition.
* `isWeight_gammaWeight`,
  `hasNorthcottSetProperty_gammaWeightedHeight_diff_rootsOfUnity_of_bogomolov`: specialization to
  the power weights `w_γ(d) = d ^ γ` (`γ₁ < γ₂`).
* `exists_weight_northcottNumber_pos_lt_top_iff`: characterization of subsets
  `S ⊆ AlgebraicClosure ℚ` with `(S ∩ μ).Finite` admitting a weight `w` with
  `0 < Nor(S, h^w) < ⊤` as precisely those with infinite degree set `deg '' S`.
* `infinite_deg_image_of_not_finiteDimensional`,
  `exists_weight_northcottNumber_diff_rootsOfUnity_pos_lt_top`: every infinite algebraic extension
  `L ⊆ AlgebraicClosure ℚ` has unbounded algebraic degree on `L \ μ`, hence admits a weight `w`
  with `0 < Nor(L \ μ, h^w) < ⊤`.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`), Section 3
  (`\label{Weight section}`):
  * Proposition (`\label{Boundary}`):
    `hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_isWeight`.
  * First remark following `\label{Boundary}` (generalization of the `γ`-weighted case):
    `isWeight_gammaWeight`,
    `hasNorthcottSetProperty_gammaWeightedHeight_diff_rootsOfUnity_of_bogomolov`.
  * Second remark following `\label{Boundary}` (monotonicity omitted):
    `hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_bogomolov`.
  * Theorem (`\label{Existence of Boundary}`):
    `exists_weight_northcottNumber_pos_lt_top_iff`.
  * Corollary (`\label{Infinite Boundary}`):
    `exists_weight_northcottNumber_diff_rootsOfUnity_pos_lt_top`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_03981

open Filter Height IntermediateField Module NumberField
open scoped Topology

/-! ### Auxiliary degree, Northcott-minimum, and weight helpers -/

private lemma mem_boundedDegreeSet_bot_iff {a : AlgebraicClosure ℚ} {N : ℕ} :
    a ∈ Height.boundedDegreeSet (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) N ↔ deg a ≤ N := by
  rw [Height.mem_boundedDegreeSet, deg_eq_projDeg_pair_one, Height.projDeg_pair_one]

private lemma exists_isMinOn_of_hasNorthcottSetProperty {α : Type*} {T : Set α} {𝔥 : α → ℝ}
    (hne : T.Nonempty) (hN : HasNorthcottSetProperty T 𝔥) :
    ∃ a ∈ T, ∀ b ∈ T, 𝔥 a ≤ 𝔥 b := by
  obtain ⟨x₀, hx₀⟩ := hne
  let F : Set α := {b ∈ T | 𝔥 b ≤ 𝔥 x₀}
  have hF_fin : F.Finite := hN.finite_le (𝔥 x₀)
  have hF_ne : F.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  obtain ⟨a, haF, hamin⟩ := Set.exists_min_image F 𝔥 hF_fin hF_ne
  refine ⟨a, haF.1, fun b hb ↦ ?_⟩
  rcases le_or_gt (𝔥 b) (𝔥 x₀) with hle | hgt
  · exact hamin b ⟨hb, hle⟩
  · exact (hamin x₀ ⟨hx₀, le_rfl⟩).trans hgt.le

private lemma absLogHeight₁_pos_of_not_mem_rootsOfUnityZeroSet {a : AlgebraicClosure ℚ}
    (ha : a ∉ rootsOfUnityZeroSet) :
    0 < NumberField.absLogHeight₁ a := by
  have hne : NumberField.absLogHeight₁ a ≠ 0 := by
    rwa [ne_eq, absLogHeight₁_eq_zero_iff_mem_rootsOfUnityZeroSet]
  have hnonneg : 0 ≤ NumberField.absLogHeight₁ a := by
    simpa [weightedHeight_const_one] using weightedHeight_nonneg (fun _ _ ↦ zero_lt_one) a
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma gammaWeightedHeight_eq_weightedHeight (γ : ℝ) :
    gammaWeightedHeight γ = weightedHeight (gammaWeight γ) := by
  funext a
  rw [gammaWeightedHeight_def, weightedHeight_def, gammaWeight_def]

private lemma northcottNumber_eq_one_of_infinite_range_eq_one {α : Type*}
    {S : Set α} {𝔥 : α → ℝ} {x : ℕ → α}
    (hrange : (Set.range x).Infinite) (hxS : ∀ k, x k ∈ S) (hxeq : ∀ k, 𝔥 (x k) = 1)
    (hle : ∀ b ∈ S, 1 ≤ 𝔥 b) :
    Height.northcottNumber S 𝔥 = 1 := by
  have hle_one : Height.northcottNumber S 𝔥 ≤ 1 := by
    have htend : Tendsto (𝔥 ∘ x) atTop (𝓝 1) := by
      have hconst : 𝔥 ∘ x = fun _ ↦ (1 : ℝ) := funext hxeq
      rw [hconst]
      exact tendsto_const_nhds
    simpa [ENNReal.ofReal_one] using
      Height.northcottNumber_le_ofReal_of_tendsto_of_infinite_range
        zero_le_one hrange hxS htend
  have hone_le : (1 : ENNReal) ≤ Height.northcottNumber S 𝔥 := by
    rw [← ENNReal.ofReal_one, Height.ofReal_le_northcottNumber_iff]
    intro C _ hC1
    have hemp : Height.heightBall S 𝔥 C = ∅ := by
      ext b
      simp only [Height.mem_heightBall, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun hbS ↦ hC1.le.trans (hle b hbS)
    simp [hemp]
  exact le_antisymm hle_one hone_le

/-! ### Bogomolov-to-Northcott boundary transition -/

/-- If `w, u : ℕ → ℝ` are positive on `ℤ_{≥ 1}` with `u(d) / w(d) → +∞` as `d → ∞`, and a set
`S ⊆ AlgebraicClosure ℚ` has the `h^w`-Bogomolov property, then `S \ μ` has the `h^u`-Northcott
property. Neither `w` nor `u` is required to be eventually monotone. -/
theorem hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_bogomolov
    {w u : ℕ → ℝ} (hw : ∀ d, 1 ≤ d → 0 < w d) (hu : ∀ d, 1 ≤ d → 0 < u d)
    (hlim : Tendsto (fun d ↦ u d / w d) atTop atTop)
    {S : Set (AlgebraicClosure ℚ)} (hB : HasBogomolovSetProperty S (weightedHeight w)) :
    HasNorthcottSetProperty (S \ rootsOfUnitySet) (weightedHeight u) := by
  have hdiff0 : HasNorthcottSetProperty (S \ rootsOfUnityZeroSet) (weightedHeight u) := by
    rw [Height.hasNorthcottSetProperty_iff_forall_pos_finite]
    intro C hC
    obtain ⟨D, hD, hgap⟩ :=
      (Height.hasBogomolovSetProperty_iff_exists_pos_le
        (fun a _ ↦ weightedHeight_nonneg hw a)).mp hB
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hlim (C / D)
    let M₁ : ℕ := max M 1
    have hIcc_ne : (Finset.Icc 1 M₁).Nonempty :=
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right M 1⟩⟩
    obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Icc 1 M₁) u hIcc_ne
    have hm_pos : 0 < u m := hu m (Finset.mem_Icc.mp hm_mem).1
    have hNorth :
        HasNorthcottSetProperty
          (Height.boundedDegreeSet (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) M₁)
          NumberField.absLogHeight₁ :=
      hasNorthcottSetProperty_boundedDegreeSet_qbar Height.hasNorthcottSetProperty_bot M₁
    refine (hNorth.finite_heightBall (C / u m)).subset fun a ha ↦ ?_
    obtain ⟨⟨haS, ha0⟩, hau⟩ := Height.mem_heightBall.mp ha
    have hh_pos : 0 < NumberField.absLogHeight₁ a :=
      absLogHeight₁_pos_of_not_mem_rootsOfUnityZeroSet ha0
    have hw_ne : weightedHeight w a ≠ 0 := by
      rwa [ne_eq, weightedHeight_eq_zero_iff hw]
    have hw_ge : D ≤ weightedHeight w a := hgap a haS hw_ne
    have hw_pos : 0 < weightedHeight w a := hD.trans_le hw_ge
    have hratio_eq : u (deg a) / w (deg a) = weightedHeight u a / weightedHeight w a := by
      rw [weightedHeight_def, weightedHeight_def, mul_div_mul_right _ _ hh_pos.ne']
    have hratio_lt : u (deg a) / w (deg a) < C / D := by
      rw [hratio_eq]
      exact (div_lt_div_of_pos_right hau hw_pos).trans_le
        (div_le_div_of_nonneg_left hC.le hD hw_ge)
    have hdeg_le : deg a ≤ M₁ := by
      have hdeg_lt : deg a < M := by
        by_contra hge
        have hge' : M ≤ deg a := Nat.le_of_not_lt hge
        exact not_le_of_gt hratio_lt (hM (deg a) hge')
      exact hdeg_lt.le.trans (le_max_left M 1)
    have hum_le : u m ≤ u (deg a) :=
      hm_min (deg a) (Finset.mem_Icc.mpr ⟨one_le_deg a, hdeg_le⟩)
    have hht_lt : NumberField.absLogHeight₁ a < C / u m := by
      rw [lt_div_iff₀' hm_pos]
      calc u m * NumberField.absLogHeight₁ a
          ≤ u (deg a) * NumberField.absLogHeight₁ a :=
            mul_le_mul_of_nonneg_right hum_le hh_pos.le
        _ = weightedHeight u a := (weightedHeight_def u a).symm
        _ < C := hau
    exact Height.mem_heightBall.mpr ⟨mem_boundedDegreeSet_bot_iff.mpr hdeg_le, hht_lt⟩
  have hsub : S \ rootsOfUnitySet ⊆ (S \ rootsOfUnityZeroSet) ∪ {0} := by
    intro a ⟨haS, haμ⟩
    by_cases h0 : a = 0
    · exact .inr (Set.mem_singleton_iff.mpr h0)
    · refine .inl ⟨haS, ?_⟩
      rw [mem_rootsOfUnityZeroSet]
      rintro (rfl | hfin)
      · exact h0 rfl
      · exact haμ (mem_rootsOfUnitySet.mpr hfin)
  exact (hdiff0.union (HasNorthcottSetProperty.of_finite (Set.finite_singleton 0) _)).mono hsub

/-- If `w` and `u` are weights with `u(d) / w(d) → +∞` as `d → ∞`, and a set
`S ⊆ AlgebraicClosure ℚ` has the `h^w`-Bogomolov property, then `S \ μ` has the `h^u`-Northcott
property. -/
theorem hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_isWeight
    {w u : ℕ → ℝ} (hw : IsWeight w) (hu : IsWeight u)
    (hlim : Tendsto (fun d ↦ u d / w d) atTop atTop)
    {S : Set (AlgebraicClosure ℚ)} (hB : HasBogomolovSetProperty S (weightedHeight w)) :
    HasNorthcottSetProperty (S \ rootsOfUnitySet) (weightedHeight u) :=
  hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_bogomolov
    (fun _ hd ↦ hw.pos hd) (fun _ hd ↦ hu.pos hd) hlim hB

/-- Every power weight `d ↦ d ^ γ` (`γ : ℝ`) is a weight in the sense of `IsWeight`. -/
theorem isWeight_gammaWeight (γ : ℝ) : IsWeight (gammaWeight γ) := by
  have hpos : ∀ d, 1 ≤ d → 0 < gammaWeight γ d := by
    intro d hd
    rw [gammaWeight_def]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) γ
  rcases le_total 0 γ with hγ | hγ
  · refine IsWeight.of_nonDecreasing hpos ?_
    rw [isNonDecreasingOnPos_def]
    intro d₁ d₂ _ hle
    rw [gammaWeight_def, gammaWeight_def]
    exact Real.rpow_le_rpow (Nat.cast_nonneg d₁) (Nat.cast_le.mpr hle) hγ
  · refine IsWeight.of_nonIncreasing hpos ?_
    rw [isNonIncreasingOnPos_def]
    intro d₁ d₂ hd₁ hle
    rw [gammaWeight_def, gammaWeight_def]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hd₁) (Nat.cast_le.mpr hle) hγ

/-- Specialization of the boundary proposition to `γ`-weighted Weil heights: if `γ₁ < γ₂` and
`S ⊆ AlgebraicClosure ℚ` has the `h_{γ₁}`-Bogomolov property, then `S \ μ` has the
`h_{γ₂}`-Northcott property. -/
theorem hasNorthcottSetProperty_gammaWeightedHeight_diff_rootsOfUnity_of_bogomolov
    {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) {S : Set (AlgebraicClosure ℚ)}
    (hB : HasBogomolovSetProperty S (gammaWeightedHeight γ₁)) :
    HasNorthcottSetProperty (S \ rootsOfUnitySet) (gammaWeightedHeight γ₂) := by
  rw [gammaWeightedHeight_eq_weightedHeight] at hB ⊢
  refine hasNorthcottSetProperty_weightedHeight_diff_rootsOfUnity_of_isWeight
    (isWeight_gammaWeight γ₁) (isWeight_gammaWeight γ₂) ?_ hB
  have hev : (fun d : ℕ ↦ (d : ℝ) ^ (γ₂ - γ₁)) =ᶠ[atTop]
      (fun d : ℕ ↦ gammaWeight γ₂ d / gammaWeight γ₁ d) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    rw [gammaWeight_def, gammaWeight_def, Real.rpow_sub (Nat.cast_pos.mpr hd)]
  exact ((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop).congr' hev

/-! ### Existence of a boundary weight -/

/-- Case (1) of the existence theorem: if `S'` is disjoint from `μ₀`, has infinite degree image,
and satisfies the `h`-Northcott property, then there is a non-increasing weight `w` with
`Nor(S', h^w) = 1`. -/
private lemma exists_weight_northcottNumber_eq_one_of_top
    {S' : Set (AlgebraicClosure ℚ)}
    (hpos : ∀ a ∈ S', 0 < NumberField.absLogHeight₁ a)
    (hdeg_inf : (deg '' S').Infinite)
    (hN : HasNorthcottSetProperty S' NumberField.absLogHeight₁) :
    ∃ w : ℕ → ℝ, IsWeight w ∧ Height.northcottNumber S' (weightedHeight w) = 1 := by
  have hex : ∀ d : ℕ, ∃ a ∈ S', d ≤ deg a ∧
      ∀ b ∈ S', d ≤ deg b → NumberField.absLogHeight₁ a ≤ NumberField.absLogHeight₁ b := by
    intro d
    let T : Set (AlgebraicClosure ℚ) := {a ∈ S' | d ≤ deg a}
    have hT_ne : T.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hsub : deg '' S' ⊆ Set.Iio d := by
        rintro _ ⟨a, haS, rfl⟩
        by_contra hge
        have hge' : d ≤ deg a := Nat.le_of_not_lt hge
        have haT : a ∈ T := ⟨haS, hge'⟩
        rw [h] at haT
        exact haT
      exact hdeg_inf ((Set.finite_lt_nat d).subset hsub)
    obtain ⟨a, ⟨haS, hadeg⟩, hamin⟩ :=
      exists_isMinOn_of_hasNorthcottSetProperty hT_ne (hN.mono fun _ hx ↦ hx.1)
    exact ⟨a, haS, hadeg, fun b hb hbd ↦ hamin b ⟨hb, hbd⟩⟩
  choose a haS hadeg hamin using hex
  have ha_pos : ∀ d, 0 < NumberField.absLogHeight₁ (a d) := fun d ↦ hpos (a d) (haS d)
  have ha_mono : Monotone fun d ↦ NumberField.absLogHeight₁ (a d) := fun d₁ d₂ hd ↦
    hamin d₁ (a d₂) (haS d₂) (hd.trans (hadeg d₂))
  let w : ℕ → ℝ := fun d ↦ 1 / NumberField.absLogHeight₁ (a d)
  have hw : IsWeight w := by
    refine IsWeight.of_nonIncreasing (fun d _ ↦ one_div_pos.mpr (ha_pos d)) ?_
    rw [isNonIncreasingOnPos_def]
    intro d₁ d₂ _ hle
    exact one_div_le_one_div_of_le (ha_pos d₁) (ha_mono hle)
  have hfixed : ∀ d, NumberField.absLogHeight₁ (a (deg (a d))) =
      NumberField.absLogHeight₁ (a d) := fun d ↦
    le_antisymm (hamin (deg (a d)) (a d) (haS d) le_rfl) (ha_mono (hadeg d))
  have hval_one : ∀ d, weightedHeight w (a d) = 1 := by
    intro d
    rw [weightedHeight_def]
    dsimp only [w]
    rw [hfixed d, one_div_mul_cancel (ha_pos d).ne']
  have hrange_inf : (Set.range a).Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := (hfin.image deg).bddAbove
    have hle : deg (a (M + 1)) ≤ M := hM ⟨a (M + 1), ⟨M + 1, rfl⟩, rfl⟩
    exact absurd (hadeg (M + 1)) (Nat.not_le_of_gt (Nat.lt_succ_of_le hle))
  refine ⟨w, hw, northcottNumber_eq_one_of_infinite_range_eq_one hrange_inf haS hval_one ?_⟩
  intro b hbS
  rw [weightedHeight_def]
  dsimp only [w]
  rw [one_div_mul_eq_div, one_le_div (ha_pos (deg b))]
  exact hamin (deg b) b hbS le_rfl

/-- Case (3) of the existence theorem: if `S'` is disjoint from `μ₀`, has infinite degree image,
and satisfies `Nor(S', h) = 0`, then there is an eventually non-decreasing weight `w` with
`Nor(S', h^w) = 1`. -/
private lemma exists_weight_northcottNumber_eq_one_of_zero
    {S' : Set (AlgebraicClosure ℚ)}
    (hpos : ∀ a ∈ S', 0 < NumberField.absLogHeight₁ a)
    (hdeg_inf : (deg '' S').Infinite)
    (hzero : Height.northcottNumber S' NumberField.absLogHeight₁ = 0) :
    ∃ w : ℕ → ℝ, IsWeight w ∧ Height.northcottNumber S' (weightedHeight w) = 1 := by
  let d₀ : ℕ := sInf (deg '' S')
  obtain ⟨a₀, ha₀S, ha₀deg⟩ : ∃ a₀ ∈ S', deg a₀ = d₀ := Nat.sInf_mem hdeg_inf.nonempty
  have hd₀_pos : 1 ≤ d₀ := ha₀deg ▸ one_le_deg a₀
  have hd₀_le : ∀ b ∈ S', d₀ ≤ deg b := fun b hbS ↦ Nat.sInf_le ⟨b, hbS, rfl⟩
  have hex : ∀ d : ℕ, ∃ a ∈ S', deg a ≤ max d d₀ ∧
      ∀ b ∈ S', deg b ≤ max d d₀ →
        NumberField.absLogHeight₁ a ≤ NumberField.absLogHeight₁ b := by
    intro d
    let U : Set (AlgebraicClosure ℚ) := {b ∈ S' | deg b ≤ max d d₀}
    have hU_ne : U.Nonempty := ⟨a₀, ha₀S, ha₀deg.le.trans (le_max_right d d₀)⟩
    have hU_sub :
        U ⊆ Height.boundedDegreeSet (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (max d d₀) :=
      fun _ hb ↦ mem_boundedDegreeSet_bot_iff.mpr hb.2
    have hU_N : HasNorthcottSetProperty U NumberField.absLogHeight₁ :=
      (hasNorthcottSetProperty_boundedDegreeSet_qbar Height.hasNorthcottSetProperty_bot
        (max d d₀)).mono hU_sub
    obtain ⟨a, ⟨haS, hadeg⟩, hamin⟩ := exists_isMinOn_of_hasNorthcottSetProperty hU_ne hU_N
    exact ⟨a, haS, hadeg, fun b hb hbd ↦ hamin b ⟨hb, hbd⟩⟩
  choose a haS hadeg hamin using hex
  have ha_pos : ∀ d, 0 < NumberField.absLogHeight₁ (a d) := fun d ↦ hpos (a d) (haS d)
  have ha_anti : ∀ d₁ d₂, d₀ ≤ d₁ → d₁ ≤ d₂ →
      NumberField.absLogHeight₁ (a d₂) ≤ NumberField.absLogHeight₁ (a d₁) := by
    intro d₁ d₂ hd₁ hle
    have hdeg1 : deg (a d₁) ≤ max d₂ d₀ := by
      have h1 : deg (a d₁) ≤ d₁ := by simpa [max_eq_left hd₁] using hadeg d₁
      exact h1.trans (hle.trans (le_max_left d₂ d₀))
    exact hamin d₂ (a d₁) (haS d₁) hdeg1
  let w : ℕ → ℝ := fun d ↦ if d < d₀ then 1 else 1 / NumberField.absLogHeight₁ (a d)
  have hw : IsWeight w := by
    rw [isWeight_def]
    refine ⟨fun d _ ↦ ?_, .inl ?_⟩
    · dsimp [w]
      split_ifs
      · exact zero_lt_one
      · exact one_div_pos.mpr (ha_pos d)
    · rw [isEventuallyNonDecreasing_def]
      refine ⟨d₀, hd₀_pos, fun d₁ d₂ hd₁ hle ↦ ?_⟩
      have h1 : ¬ d₁ < d₀ := not_lt.mpr hd₁
      have h2 : ¬ d₂ < d₀ := not_lt.mpr (hd₁.trans hle)
      simp only [w, h1, h2, ↓reduceIte]
      exact one_div_le_one_div_of_le (ha_pos d₂) (ha_anti d₁ d₂ hd₁ hle)
  have hfixed : ∀ d, d₀ ≤ d →
      NumberField.absLogHeight₁ (a (deg (a d))) = NumberField.absLogHeight₁ (a d) := by
    intro d hd
    have hdeg_ge : d₀ ≤ deg (a d) := hd₀_le (a d) (haS d)
    have hdeg_le : deg (a d) ≤ d := by simpa [max_eq_left hd] using hadeg d
    exact le_antisymm
      (hamin (deg (a d)) (a d) (haS d) (le_max_left _ _))
      (ha_anti (deg (a d)) d hdeg_ge hdeg_le)
  have hval_one : ∀ d, d₀ ≤ d → weightedHeight w (a d) = 1 := by
    intro d hd
    have hnotlt : ¬ deg (a d) < d₀ := not_lt.mpr (hd₀_le (a d) (haS d))
    rw [weightedHeight_def]
    simp only [w, hnotlt, ↓reduceIte, hfixed d hd, one_div_mul_cancel (ha_pos d).ne']
  have hrange_inf : (Set.range fun k : ℕ ↦ a (d₀ + k)).Infinite := by
    intro hfin
    let R : Set (AlgebraicClosure ℚ) := Set.range fun k : ℕ ↦ a (d₀ + k)
    have hR_ne : R.Nonempty := ⟨a d₀, 0, by simp⟩
    obtain ⟨x, ⟨k₀, rfl⟩, hx_min⟩ := Set.exists_min_image R NumberField.absLogHeight₁ hfin hR_ne
    have hε : 0 < NumberField.absLogHeight₁ (a (d₀ + k₀)) := ha_pos (d₀ + k₀)
    have hball_inf : (Height.heightBall S' NumberField.absLogHeight₁
        (NumberField.absLogHeight₁ (a (d₀ + k₀)))).Infinite := by
      have hle0 : Height.northcottNumber S' NumberField.absLogHeight₁ ≤ ENNReal.ofReal 0 := by
        rw [hzero, ENNReal.ofReal_zero]
      exact (Height.northcottNumber_le_ofReal_iff le_rfl).mp hle0 _ hε
    obtain ⟨b, hb⟩ := hball_inf.nonempty
    obtain ⟨hbS, hb_lt⟩ := Height.mem_heightBall.mp hb
    have hdb_ge : d₀ ≤ deg b := hd₀_le b hbS
    have hab_le : NumberField.absLogHeight₁ (a (deg b)) ≤ NumberField.absLogHeight₁ b :=
      hamin (deg b) b hbS (le_max_left _ _)
    have hmemR : a (deg b) ∈ R := ⟨deg b - d₀, by dsimp only; rw [Nat.add_sub_of_le hdb_ge]⟩
    exact not_lt_of_ge (hx_min (a (deg b)) hmemR) (hab_le.trans_lt hb_lt)
  refine ⟨w, hw, northcottNumber_eq_one_of_infinite_range_eq_one hrange_inf
    (fun k ↦ haS (d₀ + k)) (fun k ↦ hval_one (d₀ + k) (Nat.le_add_right d₀ k)) ?_⟩
  intro b hbS
  have hnotlt : ¬ deg b < d₀ := not_lt.mpr (hd₀_le b hbS)
  rw [weightedHeight_def]
  simp only [w, hnotlt, ↓reduceIte, one_div_mul_eq_div]
  rw [one_le_div (ha_pos (deg b))]
  exact hamin (deg b) b hbS (le_max_left _ _)

/-- Let `S ⊆ AlgebraicClosure ℚ` satisfy `(S ∩ μ).Finite`. Then there exists a weight `w` such
that `0 < Nor(S, h^w) < ⊤` if and only if the set of algebraic degrees `deg '' S` is infinite. -/
theorem exists_weight_northcottNumber_pos_lt_top_iff
    {S : Set (AlgebraicClosure ℚ)} (hμ : (S ∩ rootsOfUnitySet).Finite) :
    (∃ w : ℕ → ℝ, IsWeight w ∧
        0 < Height.northcottNumber S (weightedHeight w) ∧
        Height.northcottNumber S (weightedHeight w) < ⊤) ↔
      (deg '' S).Infinite := by
  let F : Set (AlgebraicClosure ℚ) := S ∩ rootsOfUnityZeroSet
  let S' : Set (AlgebraicClosure ℚ) := S \ rootsOfUnityZeroSet
  have hF_fin : F.Finite := by
    refine (hμ.insert 0).subset fun a ⟨haS, ha0⟩ ↦ ?_
    rw [mem_rootsOfUnityZeroSet] at ha0
    rcases ha0 with rfl | hfin
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 ⟨haS, mem_rootsOfUnitySet.mpr hfin⟩
  have hS'_eq : S \ F = S' := by
    ext a
    simp only [F, S', Set.mem_sdiff, Set.mem_inter_iff, not_and]
    tauto
  have hNor_eq : ∀ w : ℕ → ℝ,
      Height.northcottNumber S' (weightedHeight w) =
        Height.northcottNumber S (weightedHeight w) := fun w ↦ by
    rw [← hS'_eq, Height.northcottNumber_diff_finite hF_fin]
  have hdeg_iff : (deg '' S').Infinite ↔ (deg '' S).Infinite := by
    have hunion : S = S' ∪ F := by
      ext a
      simp only [S', F, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hunion, Set.image_union, Set.infinite_union]
    exact ⟨.inl, fun h ↦ h.resolve_right (hF_fin.image deg).not_infinite⟩
  have hS'_pos : ∀ a ∈ S', 0 < NumberField.absLogHeight₁ a :=
    fun a ha ↦ absLogHeight₁_pos_of_not_mem_rootsOfUnityZeroSet ha.2
  rw [← hdeg_iff]
  constructor
  · rintro ⟨w, hw, _, hlt_top⟩
    rw [← hNor_eq w] at hlt_top
    intro hdeg_fin
    obtain ⟨M, hM⟩ := hdeg_fin.bddAbove
    have hsub :
        S' ⊆ Height.boundedDegreeSet (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) M :=
      fun a haS' ↦ mem_boundedDegreeSet_bot_iff.mpr (hM ⟨a, haS', rfl⟩)
    have hN : HasNorthcottSetProperty S' (weightedHeight w) :=
      (hasNorthcottSetProperty_weightedHeight_boundedDegree_of_finiteDimensional
        (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) M (fun _ hd ↦ hw.pos hd)).mono hsub
    exact hlt_top.ne (Height.hasNorthcottSetProperty_iff.mp hN)
  · intro hdeg_inf
    rcases eq_or_ne (Height.northcottNumber S' NumberField.absLogHeight₁) ⊤ with htop | hne_top
    · obtain ⟨w, hw, hw1⟩ :=
        exists_weight_northcottNumber_eq_one_of_top hS'_pos hdeg_inf
          (Height.hasNorthcottSetProperty_iff.mpr htop)
      refine ⟨w, hw, ?_, ?_⟩
      · rw [← hNor_eq w, hw1]; exact zero_lt_one
      · rw [← hNor_eq w, hw1]; exact ENNReal.one_lt_top
    · rcases eq_or_ne (Height.northcottNumber S' NumberField.absLogHeight₁) 0 with hzero | hne_zero
      · obtain ⟨w, hw, hw1⟩ :=
          exists_weight_northcottNumber_eq_one_of_zero hS'_pos hdeg_inf hzero
        refine ⟨w, hw, ?_, ?_⟩
        · rw [← hNor_eq w, hw1]; exact zero_lt_one
        · rw [← hNor_eq w, hw1]; exact ENNReal.one_lt_top
      · refine ⟨fun _ ↦ 1, isWeight_const_one, ?_, ?_⟩
        · rw [← hNor_eq (fun _ ↦ 1),
            Height.northcottNumber_congr (fun a _ ↦ weightedHeight_const_one a)]
          exact pos_iff_ne_zero.mpr hne_zero
        · rw [← hNor_eq (fun _ ↦ 1),
            Height.northcottNumber_congr (fun a _ ↦ weightedHeight_const_one a)]
          exact lt_top_iff_ne_top.mpr hne_top

/-! ### Infinite algebraic extensions of `ℚ` -/

private lemma exists_mem_deg_eq_finrank (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ K] :
    ∃ a ∈ K, deg a = Module.finrank ℚ K := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  refine ⟨(α : AlgebraicClosure ℚ), α.2, ?_⟩
  have heq :
      IntermediateField.adjoin ℚ ({(α : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ)) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact α.2
    · intro x hx
      have hmem : (⟨x, hx⟩ : K) ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by
        rw [hα]
        trivial
      refine IntermediateField.adjoin_induction (F := ℚ) (s := ({α} : Set K))
        (motive := fun y _ ↦ (y : AlgebraicClosure ℚ) ∈
          IntermediateField.adjoin ℚ ({(α : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ)))
        ?_ ?_ ?_ ?_ ?_ hmem
      · intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact IntermediateField.mem_adjoin_simple_self ℚ (y : AlgebraicClosure ℚ)
      · intro q
        exact IntermediateField.algebraMap_mem _ q
      · intro y z _ _ hy hz
        exact add_mem hy hz
      · intro y _ hy
        exact inv_mem hy
      · intro y z _ _ hy hz
        exact mul_mem hy hz
  rw [deg_def, heq]

private lemma exists_finiteDimensional_le_finrank_ge
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (hL : ¬ FiniteDimensional ℚ L) :
    ∀ n : ℕ, ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      K ≤ L ∧ FiniteDimensional ℚ K ∧ n ≤ Module.finrank ℚ K := by
  intro n
  induction n with
  | zero =>
    exact ⟨⊥, bot_le, inferInstance, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨K, hKL, hfinK, hnK⟩ := ih
    have hne : K ≠ L := fun h ↦ hL (h ▸ hfinK)
    have hnotle : ¬ L ≤ K := (lt_of_le_of_ne hKL hne).not_ge
    have hex : ∃ x, x ∈ L ∧ x ∉ K := by
      by_contra h
      push Not at h
      exact hnotle fun x hx ↦ h x hx
    obtain ⟨x, hxL, hxK⟩ := hex
    let F : IntermediateField K (AlgebraicClosure ℚ) :=
      IntermediateField.adjoin K ({x} : Set (AlgebraicClosure ℚ))
    have hfinKF : FiniteDimensional K F :=
      IntermediateField.adjoin.finiteDimensional (isIntegral_qbar x).tower_top
    have hfinQF : FiniteDimensional ℚ F := Module.Finite.trans K F
    let K' : IntermediateField ℚ (AlgebraicClosure ℚ) := F.restrictScalars ℚ
    have hfinQK' : FiniteDimensional ℚ K' := hfinQF
    have hKK' : K ≤ K' := fun y hy ↦ IntermediateField.algebraMap_mem F ⟨y, hy⟩
    have hxK' : x ∈ K' := IntermediateField.mem_adjoin_simple_self K x
    have hK'L : K' ≤ L := by
      have hFL : F ≤ IntermediateField.extendScalars hKL := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact hxL
      intro y hy
      exact hFL hy
    have hlt_sub : K.toSubmodule < K'.toSubmodule := by
      refine lt_of_le_of_ne hKK' fun heq ↦ ?_
      have hx_sub : x ∈ K'.toSubmodule := hxK'
      rw [← heq] at hx_sub
      exact hxK hx_sub
    have hlt_rank : Module.finrank ℚ K < Module.finrank ℚ K' :=
      Submodule.finrank_lt_finrank_of_lt hlt_sub
    exact ⟨K', hK'L, hfinQK', Nat.succ_le_of_lt (hnK.trans_lt hlt_rank)⟩

/-- Every infinite algebraic extension `L ⊆ AlgebraicClosure ℚ` has an infinite set of algebraic
degrees `deg '' L`. -/
theorem infinite_deg_image_of_not_finiteDimensional
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (hL : ¬ FiniteDimensional ℚ L) :
    (deg '' (L : Set (AlgebraicClosure ℚ))).Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨K, hKL, hfinK, hrank⟩ := exists_finiteDimensional_le_finrank_ge L hL (M + 1)
  obtain ⟨a, haK, hadeg⟩ := exists_mem_deg_eq_finrank K
  have hle : deg a ≤ M := hM ⟨a, hKL haK, rfl⟩
  omega

private lemma add_three_not_mem_rootsOfUnitySet {a : AlgebraicClosure ℚ}
    (ha : a ∈ rootsOfUnitySet) :
    a + ((3 : ℚ) : AlgebraicClosure ℚ) ∉ rootsOfUnitySet := by
  intro ha3
  have hha : NumberField.absLogHeight₁ a = 0 :=
    absLogHeight₁_eq_zero_iff_mem_rootsOfUnityZeroSet.mpr
      (rootsOfUnitySet_subset_rootsOfUnityZeroSet ha)
  have hha3 : NumberField.absLogHeight₁ (a + ((3 : ℚ) : AlgebraicClosure ℚ)) = 0 :=
    absLogHeight₁_eq_zero_iff_mem_rootsOfUnityZeroSet.mpr
      (rootsOfUnitySet_subset_rootsOfUnityZeroSet ha3)
  have h3_eq : ((3 : ℕ) : AlgebraicClosure ℚ) =
      (a + ((3 : ℚ) : AlgebraicClosure ℚ)) + (-a) := by
    push_cast
    ring
  have h3_ht : NumberField.absLogHeight₁ ((3 : ℕ) : AlgebraicClosure ℚ) = Real.log 3 := by
    simpa using NumberField.absLogHeight₁_natCast (F := AlgebraicClosure ℚ) 3
  have hle : Real.log 3 ≤ Real.log 2 := by
    have hadd := NumberField.absLogHeight₁_add_le_of_isAlgebraic
      (a + ((3 : ℚ) : AlgebraicClosure ℚ)) (-a)
    rw [← h3_eq, h3_ht, hha3, NumberField.absLogHeight₁_neg, hha, add_zero, add_zero] at hadd
    exact hadd
  exact not_lt_of_ge hle (Real.log_lt_log (by norm_num) (by norm_num))

/-- For any infinite algebraic extension `L ⊆ AlgebraicClosure ℚ`, there exists a weight `w` such
that `Nor(L \ μ, h^w)` is a positive finite real number. -/
theorem exists_weight_northcottNumber_diff_rootsOfUnity_pos_lt_top
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (hL : ¬ FiniteDimensional ℚ L) :
    ∃ w : ℕ → ℝ, IsWeight w ∧
      0 < Height.northcottNumber ((L : Set (AlgebraicClosure ℚ)) \ rootsOfUnitySet)
        (weightedHeight w) ∧
      Height.northcottNumber ((L : Set (AlgebraicClosure ℚ)) \ rootsOfUnitySet)
        (weightedHeight w) < ⊤ := by
  have hμ : (((L : Set (AlgebraicClosure ℚ)) \ rootsOfUnitySet) ∩ rootsOfUnitySet).Finite := by
    simp
  rw [exists_weight_northcottNumber_pos_lt_top_iff hμ]
  have hsub : deg '' (L : Set (AlgebraicClosure ℚ)) ⊆
      deg '' ((L : Set (AlgebraicClosure ℚ)) \ rootsOfUnitySet) := by
    rintro _ ⟨a, haL, rfl⟩
    by_cases haμ : a ∈ rootsOfUnitySet
    · refine ⟨a + ((3 : ℚ) : AlgebraicClosure ℚ),
        ⟨add_mem haL (IntermediateField.algebraMap_mem L 3),
          add_three_not_mem_rootsOfUnitySet haμ⟩,
        deg_add_ratCast a 3⟩
    · exact ⟨a, ⟨haL, haμ⟩, rfl⟩
  exact (infinite_deg_image_of_not_finiteDimensional L hL).mono hsub

end Papers.arxiv_2308_03981
