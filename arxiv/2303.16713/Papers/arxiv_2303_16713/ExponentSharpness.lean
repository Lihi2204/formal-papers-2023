module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Michał Gaczkowski,
   Przemysław Górka, "Maximal operator in H\"older spaces", arXiv:2303.16713 (v1),
   https://arxiv.org/abs/2303.16713. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.VariableExponent
public import PaperLib.Analysis.MetricMeasure.AnnularDecay

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharpness of the Annular Decay Exponent Bound for the Maximal Operator on Variable Hölder Spaces

This module constructs a compact metric Borel measure space `(Set.Icc (0 : ℝ) 3, μ)` satisfying
Buckley's `(1 / 2)`-annular decay property together with a bounded Lipschitz function
`f : TauCeti.VariableHolderSpace (fun _ ↦ 1) ℝ` whose centered Hardy–Littlewood maximal function
`MeasureTheory.realMaximalFunction μ f` has a one-sided square-root cusp at `1 ∈ [0, 3]` and
therefore fails to belong to `TauCeti.MemVarHolder (fun _ ↦ 3 / 4)`.

## Main declarations

- `Papers.arxiv_2303_16713.exists_hasAnnularDecay_not_memVarHolder_realMaximalFunction`: explicit
  witness on `Set.Icc (0 : ℝ) 3` with `δ = 1 / 2`, `α = fun _ ↦ 1`, and `β = fun _ ↦ 3 / 4`
  satisfying open positivity, bounded finiteness, `HasAnnularDecay μ δ`, `0 < α x ≤ 1`,
  `0 ≤ β x ≤ 1`, and `(⨆ x, ENNReal.ofReal (β x / α x)) < 1`, for which `realMaximalFunction μ f`
  exits `TauCeti.MemVarHolder β` and no operator represents `realMaximalFunction μ` from
  `TauCeti.VariableHolderSpace α ℝ` into `TauCeti.VariableHolderSpace β ℝ`.
- `Papers.arxiv_2303_16713.not_forall_exists_continuous_maximal_of_alpha_le_one`: negated
  universal disproof showing that `α : X → (0, 1]` cannot replace `α : X → (0, δ]` in continuity
  theorems for the centered Hardy–Littlewood maximal operator between variable-exponent Hölder
  spaces.

## Source correspondence

- `HLMaximalFunctionJFA.tex` (`arXiv:2303.16713v1`), Section 4,
  lines 415–444 (un-repaired continuity claim for `M : C^{0,α(·)}(X) → C^{0,β(·)}(X)` under
  `α : X → (0, 1]`).

## Formalization notes

In Section 4 (lines 415–421) of `HLMaximalFunctionJFA.tex` (`arXiv:2303.16713v1`), the continuity
theorem assumes `α : X → (0, 1]` instead of `α : X → (0, δ]`, and lines 423 and 429 invoke
Section 3 (`\label{t1}`) which requires `α(x) ≤ δ`. When `δ < β(x) < α(x) ≤ 1` (concretely
`δ = 1 / 2`, `β = 3 / 4`, `α = 1`), the centered maximal operator does not map
`C_b^{0,α(·)}(X)` into `C_b^{0,β(·)}(X)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_16713

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Private auxiliary lemmas: square-root inequalities and pushforward measure calculus -/

section CounterexampleConstruction

private lemma hasAnnularDecayWith_add {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ₁ μ₂ : Measure Y} {δ K₁ K₂ : ℝ} (h₁ : HasAnnularDecayWith μ₁ δ K₁)
    (h₂ : HasAnnularDecayWith μ₂ δ K₂) :
    HasAnnularDecayWith (μ₁ + μ₂) δ (max K₁ K₂) := by
  rw [hasAnnularDecayWith_iff]
  refine ⟨h₁.one_le.trans (le_max_left K₁ K₂), fun x {r ε} hr hε0 hε1 ↦ ?_⟩
  have hε_nonneg : 0 ≤ ε ^ δ := Real.rpow_nonneg hε0.le δ
  have hc₁ : ENNReal.ofReal (K₁ * ε ^ δ) ≤ ENNReal.ofReal (max K₁ K₂ * ε ^ δ) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hε_nonneg)
  have hc₂ : ENNReal.ofReal (K₂ * ε ^ δ) ≤ ENNReal.ofReal (max K₁ K₂ * ε ^ δ) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hε_nonneg)
  rw [add_apply, add_apply, left_distrib]
  exact add_le_add
    ((h₁.measure_ball_diff_le x hr hε0 hε1).trans (mul_le_mul_of_nonneg_right hc₁ zero_le))
    ((h₂.measure_ball_diff_le x hr hε0 hε1).trans (mul_le_mul_of_nonneg_right hc₂ zero_le))

private lemma sqrt_eq_of_sq {c q : ℝ} (hc : 0 ≤ c) (hq : c ^ 2 = q) : Real.sqrt q = c := by
  rw [← hq, Real.sqrt_sq hc]

private lemma sqrt_sub_sqrt_le_sqrt_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.sqrt v - Real.sqrt u ≤ Real.sqrt (v - u) := by
  have hle : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt (hu.trans huv), Real.sqrt_nonneg u]

private lemma mul_two_sqrt_sub_sqrt_le_sub {u v d : ℝ} (hd : 0 ≤ d) (hdu : d ≤ u) (huv : u ≤ v) :
    (Real.sqrt v - Real.sqrt u) * (2 * Real.sqrt d) ≤ v - u := by
  have hu : 0 ≤ u := hd.trans hdu
  have hdu_sq : Real.sqrt d ≤ Real.sqrt u := Real.sqrt_le_sqrt hdu
  have hdv_sq : Real.sqrt d ≤ Real.sqrt v := Real.sqrt_le_sqrt (hdu.trans huv)
  have hdiff : 0 ≤ Real.sqrt v - Real.sqrt u := sub_nonneg.mpr (Real.sqrt_le_sqrt huv)
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt (hu.trans huv)]

private lemma sub_le_sqrt_sub_sqrt_mul_two {u v M : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvM : v ≤ M) :
    v - u ≤ (Real.sqrt v - Real.sqrt u) * (2 * Real.sqrt M) := by
  have hvM_sq : Real.sqrt v ≤ Real.sqrt M := Real.sqrt_le_sqrt hvM
  have huM_sq : Real.sqrt u ≤ Real.sqrt M := Real.sqrt_le_sqrt (huv.trans hvM)
  have hdiff : 0 ≤ Real.sqrt v - Real.sqrt u := sub_nonneg.mpr (Real.sqrt_le_sqrt huv)
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt (hu.trans huv)]

private noncomputable def ψInv (t : ℝ) : ℝ :=
  if 2 ≤ t then Real.sqrt (t - 2) else -Real.sqrt (2 - t)

private lemma ψInv_zero : ψInv 0 = -Real.sqrt 2 := by
  have h : ¬ (2 : ℝ) ≤ 0 := by norm_num
  simp [ψInv, h]

private lemma ψInv_three : ψInv 3 = 1 := by
  have h : (2 : ℝ) ≤ 3 := by norm_num
  simp only [ψInv, h, ↓reduceIte, show (3 : ℝ) - 2 = 1 by norm_num, Real.sqrt_one]

private lemma two_add_ψInv_mul_abs (t : ℝ) : 2 + ψInv t * |ψInv t| = t := by
  dsimp [ψInv]
  split_ifs with ht
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt (by linarith)]
    ring
  · push Not at ht
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, ← sq, Real.sq_sqrt (by linarith)]
    ring

private lemma strictMono_two_add_mul_abs : StrictMono (fun s : ℝ ↦ 2 + s * |s|) := by
  intro a b hab
  dsimp only
  rcases lt_or_ge a 0 with ha | ha
  · rcases lt_or_ge b 0 with hb | hb
    · rw [abs_of_neg ha, abs_of_neg hb]
      nlinarith
    · rw [abs_of_neg ha, abs_of_nonneg hb]
      nlinarith [mul_nonneg hb hb, mul_pos_of_neg_of_neg ha ha]
  · have hb : 0 < b := ha.trans_lt hab
    rw [abs_of_nonneg ha, abs_of_pos hb]
    nlinarith

private lemma ψInv_two_add_mul_abs (s : ℝ) : ψInv (2 + s * |s|) = s :=
  strictMono_two_add_mul_abs.injective (two_add_ψInv_mul_abs (2 + s * |s|))

private lemma strictMono_ψInv : StrictMono ψInv := by
  intro a b hab
  by_contra! hle
  have hmono := strictMono_two_add_mul_abs.monotone hle
  rw [two_add_ψInv_mul_abs, two_add_ψInv_mul_abs] at hmono
  linarith

private lemma ψInv_sub_le_two_mul_sqrt {u v : ℝ} (huv : u ≤ v) :
    ψInv v - ψInv u ≤ 2 * Real.sqrt (v - u) := by
  have hnonneg : 0 ≤ Real.sqrt (v - u) := Real.sqrt_nonneg _
  dsimp [ψInv]
  split_ifs with hv hu hu
  · have h := sqrt_sub_sqrt_le_sqrt_sub (by linarith) (by linarith : u - 2 ≤ v - 2)
    have heq : v - 2 - (u - 2) = v - u := by ring
    rw [heq] at h; linarith
  · push Not at hu
    have h1 : Real.sqrt (v - 2) ≤ Real.sqrt (v - u) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (2 - u) ≤ Real.sqrt (v - u) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · linarith
  · push Not at hv hu
    have h := sqrt_sub_sqrt_le_sqrt_sub (by linarith) (by linarith : 2 - v ≤ 2 - u)
    have heq : 2 - u - (2 - v) = v - u := by ring
    rw [heq] at h; linarith

private lemma ψInv_sub_mul_two_sqrt_le {u v d : ℝ} (hd : 0 ≤ d) (huv : u ≤ v)
    (haway : 2 + d ≤ u ∨ v ≤ 2 - d) :
    (ψInv v - ψInv u) * (2 * Real.sqrt d) ≤ v - u := by
  rcases haway with hu | hv
  · have hu2 : 2 ≤ u := by linarith
    have hv2 : 2 ≤ v := by linarith
    simp only [ψInv, hu2, hv2, ↓reduceIte]
    have h := mul_two_sqrt_sub_sqrt_le_sub hd (by linarith : d ≤ u - 2)
      (by linarith : u - 2 ≤ v - 2)
    linarith
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · simp [sub_nonneg.mpr huv]
    · have hv2 : ¬ (2 ≤ v) := by linarith
      have hu2 : ¬ (2 ≤ u) := by linarith
      simp only [ψInv, hu2, hv2, ↓reduceIte]
      have h := mul_two_sqrt_sub_sqrt_le_sub hd (by linarith : d ≤ 2 - v)
        (by linarith : 2 - v ≤ 2 - u)
      linarith

private lemma sub_le_ψInv_sub_mul_two_sqrt {u v M : ℝ} (huv : u ≤ v)
    (hu : |u - 2| ≤ M) (hv : |v - 2| ≤ M) :
    v - u ≤ (ψInv v - ψInv u) * (2 * Real.sqrt M) := by
  dsimp [ψInv]
  split_ifs with hv2 hu2 hu2
  · have hvM : v - 2 ≤ M := (abs_le.mp hv).2
    have h := sub_le_sqrt_sub_sqrt_mul_two (by linarith) (by linarith : u - 2 ≤ v - 2) hvM
    linarith
  · push Not at hu2
    have hvM : v - 2 ≤ M := (abs_le.mp hv).2
    have huM : 2 - u ≤ M := by linarith [(abs_le.mp hu).1]
    have h1 : Real.sqrt (v - 2) ≤ Real.sqrt M := Real.sqrt_le_sqrt hvM
    have h2 : Real.sqrt (2 - u) ≤ Real.sqrt M := Real.sqrt_le_sqrt huM
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ v - 2), Real.sq_sqrt (by linarith : 0 ≤ 2 - u),
      Real.sqrt_nonneg (v - 2), Real.sqrt_nonneg (2 - u), Real.sqrt_nonneg M]
  · linarith
  · push Not at hv2 hu2
    have huM : 2 - u ≤ M := by linarith [(abs_le.mp hu).1]
    have h := sub_le_sqrt_sub_sqrt_mul_two (by linarith) (by linarith : 2 - v ≤ 2 - u) huM
    linarith

/-! ### Pushforward measures `ν₁`, `ν₂₃`, and `counterexampleMeasure` on `Set.Icc (0 : ℝ) 3` -/

private abbrev Icc03 : Type := Set.Icc (0 : ℝ) 3

private def clampVal (t : ℝ) : ℝ := max 0 (min 3 t)

private def clampIcc03 (t : ℝ) : Icc03 :=
  ⟨clampVal t, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private lemma clampVal_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) : clampVal t = t := by
  rw [clampVal, min_eq_right ht3, max_eq_right ht0]

private lemma clampVal_nonneg (t : ℝ) : 0 ≤ clampVal t := le_max_left _ _

private lemma clampVal_le_three (t : ℝ) : clampVal t ≤ 3 :=
  max_le (by norm_num) (min_le_left _ _)

private def φ₁ (s : ℝ) : Icc03 := clampIcc03 (s ^ 2)

private def ψ (s : ℝ) : Icc03 := clampIcc03 (2 + s * |s|)

private lemma continuous_clampIcc03 : Continuous clampIcc03 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma continuous_φ₁ : Continuous φ₁ :=
  continuous_clampIcc03.comp (continuous_pow 2)

private lemma continuous_ψ : Continuous ψ :=
  continuous_clampIcc03.comp (continuous_const.add (continuous_id.mul continuous_abs))

private noncomputable def ν₁ : Measure Icc03 :=
  ((volume : Measure ℝ).restrict (Set.Icc 0 (Real.sqrt 3))).map φ₁

private noncomputable def ν₂₃ : Measure Icc03 :=
  ((volume : Measure ℝ).restrict (Set.Icc (-Real.sqrt 2) 1)).map ψ

private noncomputable def counterexampleMeasure : Measure Icc03 := ν₁ + ν₂₃

private instance instIsFiniteMeasureNu1 : IsFiniteMeasure ν₁ := by
  refine ⟨?_⟩
  rw [ν₁, Measure.map_apply continuous_φ₁.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private instance instIsFiniteMeasureNu23 : IsFiniteMeasure ν₂₃ := by
  refine ⟨?_⟩
  rw [ν₂₃, Measure.map_apply continuous_ψ.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private instance instIsFiniteMeasureCounterexample : IsFiniteMeasure counterexampleMeasure := by
  rw [counterexampleMeasure]; infer_instance

private lemma counterexampleMeasure_real_apply (s : Set Icc03) :
    counterexampleMeasure.real s = ν₁.real s + ν₂₃.real s := by
  rw [counterexampleMeasure, measureReal_def, add_apply,
    ENNReal.toReal_add (measure_ne_top ν₁ s) (measure_ne_top ν₂₃ s),
    ← measureReal_def, ← measureReal_def]

private lemma φ₁_coe_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Real.sqrt 3)) :
    (φ₁ s : ℝ) = s ^ 2 := by
  have hs2_le : s ^ 2 ≤ 3 := by
    nlinarith [hs.1, hs.2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact clampVal_of_mem (sq_nonneg s) hs2_le

private lemma ψ_coe_of_mem {s : ℝ} (hs : s ∈ Set.Icc (-Real.sqrt 2) 1) :
    (ψ s : ℝ) = 2 + s * |s| := by
  have hlow : (0 : ℝ) = 2 + (-Real.sqrt 2) * |-Real.sqrt 2| := by
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2), neg_mul, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hhigh : 2 + (1 : ℝ) * |(1 : ℝ)| = 3 := by norm_num
  have hge : 0 ≤ 2 + s * |s| := hlow.trans_le (strictMono_two_add_mul_abs.monotone hs.1)
  have hle : 2 + s * |s| ≤ 3 := (strictMono_two_add_mul_abs.monotone hs.2).trans_eq hhigh
  exact clampVal_of_mem hge hle

private lemma counterexampleMeasure_singleton (z : Icc03) :
    counterexampleMeasure {z} = 0 := by
  have hm : MeasurableSet ({z} : Set Icc03) := measurableSet_singleton z
  have h1 : ν₁ {z} = 0 := by
    rw [ν₁, Measure.map_apply continuous_φ₁.measurable hm, Measure.restrict_apply
      (continuous_φ₁.measurable hm)]
    have hsub : φ₁ ⁻¹' {z} ∩ Set.Icc 0 (Real.sqrt 3) ⊆ {Real.sqrt (z : ℝ)} := by
      rintro s ⟨hsz, hsI⟩
      rw [mem_preimage, mem_singleton_iff] at hsz
      have hsq : s ^ 2 = (z : ℝ) := by rw [← φ₁_coe_of_mem hsI, hsz]
      rw [mem_singleton_iff, ← hsq, Real.sqrt_sq hsI.1]
    exact measure_mono_null hsub Real.volume_singleton
  have h2 : ν₂₃ {z} = 0 := by
    rw [ν₂₃, Measure.map_apply continuous_ψ.measurable hm, Measure.restrict_apply
      (continuous_ψ.measurable hm)]
    have hsub : ψ ⁻¹' {z} ∩ Set.Icc (-Real.sqrt 2) 1 ⊆ {ψInv (z : ℝ)} := by
      rintro s ⟨hsz, hsI⟩
      rw [mem_preimage, mem_singleton_iff] at hsz
      have heq : 2 + s * |s| = (z : ℝ) := by rw [← ψ_coe_of_mem hsI, hsz]
      rw [mem_singleton_iff, ← heq, ψInv_two_add_mul_abs]
    exact measure_mono_null hsub Real.volume_singleton
  simp [counterexampleMeasure, h1, h2]

private def openSlice (l u : ℝ) : Set Icc03 :=
  {y : Icc03 | l < (y : ℝ) ∧ (y : ℝ) < u}

private lemma isOpen_openSlice (l u : ℝ) : IsOpen (openSlice l u) :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

private lemma clampVal_lt_of_nonempty_openSlice {l u : ℝ} (hne : (openSlice l u).Nonempty) :
    clampVal l < clampVal u ∧ clampVal l = max 0 l ∧ clampVal u = min 3 u := by
  rcases hne with ⟨y, hly, hyu⟩
  have hy0 : 0 ≤ (y : ℝ) := y.2.1
  have hy3 : (y : ℝ) ≤ 3 := y.2.2
  have hl3 : l < 3 := hly.trans_le hy3
  have hu0 : 0 < u := hy0.trans_lt hyu
  have hcl : clampVal l = max 0 l := by rw [clampVal, min_eq_right hl3.le]
  have hcu : clampVal u = min 3 u := by
    rw [clampVal, max_eq_right (le_min (by norm_num) hu0.le)]
  refine ⟨?_, hcl, hcu⟩
  rw [hcl, hcu]
  exact max_lt (lt_min (by norm_num) hu0) (lt_min hl3 (hly.trans hyu))

private lemma ν₁_openSlice (l u : ℝ) :
    ν₁ (openSlice l u) = ENNReal.ofReal (Real.sqrt (clampVal u) - Real.sqrt (clampVal l)) := by
  by_cases hne : (openSlice l u).Nonempty
  · obtain ⟨hlt, hcl, hcu⟩ := clampVal_lt_of_nonempty_openSlice hne
    set a := clampVal l
    set b := clampVal u
    have ha0 : 0 ≤ a := clampVal_nonneg l
    have hb3 : b ≤ 3 := clampVal_le_three u
    have hm : MeasurableSet (openSlice l u) := (isOpen_openSlice l u).measurableSet
    rw [ν₁, Measure.map_apply continuous_φ₁.measurable hm,
      Measure.restrict_apply (continuous_φ₁.measurable hm)]
    have hsub1 : Set.Ioo (Real.sqrt a) (Real.sqrt b) ⊆
        φ₁ ⁻¹' openSlice l u ∩ Set.Icc 0 (Real.sqrt 3) := by
      rintro s ⟨hsa, hsb⟩
      have hs0 : 0 ≤ s := (Real.sqrt_nonneg a).trans hsa.le
      have hs3 : s ≤ Real.sqrt 3 := hsb.le.trans (Real.sqrt_le_sqrt hb3)
      have hsI : s ∈ Set.Icc 0 (Real.sqrt 3) := ⟨hs0, hs3⟩
      refine ⟨?_, hsI⟩
      rw [mem_preimage, openSlice, Set.mem_ofPred_eq, φ₁_coe_of_mem hsI]
      have has2 : a < s ^ 2 := by nlinarith [Real.sq_sqrt ha0, Real.sqrt_nonneg a]
      have hs2b : s ^ 2 < b := by nlinarith [Real.sq_sqrt (ha0.trans hlt.le), Real.sqrt_nonneg b]
      exact ⟨(le_max_right 0 l).trans_lt (hcl ▸ has2), (hcu ▸ hs2b).trans_le (min_le_right 3 u)⟩
    have hsub2 : φ₁ ⁻¹' openSlice l u ∩ Set.Icc 0 (Real.sqrt 3) ⊆
        Set.Icc (Real.sqrt a) (Real.sqrt b) := by
      rintro s ⟨hsO, hsI⟩
      rw [mem_preimage, openSlice, Set.mem_ofPred_eq, φ₁_coe_of_mem hsI] at hsO
      have has2 : a ≤ s ^ 2 := by rw [hcl]; exact max_le (sq_nonneg s) hsO.1.le
      have hs2_le3 : s ^ 2 ≤ 3 := by
        nlinarith [hsI.1, hsI.2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hs2b : s ^ 2 ≤ b := by rw [hcu]; exact le_min hs2_le3 hsO.2.le
      exact ⟨(Real.sqrt_le_sqrt has2).trans_eq (Real.sqrt_sq hsI.1),
        (Real.sqrt_sq hsI.1).symm.trans_le (Real.sqrt_le_sqrt hs2b)⟩
    exact le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
    have hle : clampVal u ≤ clampVal l := by
      by_contra! hlt
      set m : ℝ := (clampVal l + clampVal u) / 2 with hm_def
      have hm0 : 0 ≤ m := by linarith [clampVal_nonneg l, clampVal_nonneg u]
      have hm3 : m ≤ 3 := by linarith [clampVal_le_three l, clampVal_le_three u]
      have hl3 : l < 3 := by
        by_contra! h3l
        have hcl3 : clampVal l = 3 := by rw [clampVal, min_eq_left h3l]; norm_num
        linarith [clampVal_le_three u]
      have hu0 : 0 < u := by
        by_contra! hu0
        have hcu0 : clampVal u = 0 := by rw [clampVal, min_eq_right (by linarith), max_eq_left hu0]
        linarith [clampVal_nonneg l]
      have hcl : clampVal l = max 0 l := by rw [clampVal, min_eq_right hl3.le]
      have hcu : clampVal u = min 3 u := by
        rw [clampVal, max_eq_right (le_min (by norm_num) hu0.le)]
      apply hne
      refine ⟨⟨m, hm0, hm3⟩, ?_, ?_⟩
      · change l < m
        exact (le_max_right 0 l).trans_lt (by linarith)
      · change m < u
        exact (by linarith : m < clampVal u).trans_le (hcu ▸ min_le_right 3 u)
    symm
    exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (Real.sqrt_le_sqrt hle))

private lemma ν₂₃_openSlice (l u : ℝ) :
    ν₂₃ (openSlice l u) = ENNReal.ofReal (ψInv (clampVal u) - ψInv (clampVal l)) := by
  by_cases hne : (openSlice l u).Nonempty
  · obtain ⟨hlt, hcl, hcu⟩ := clampVal_lt_of_nonempty_openSlice hne
    set a := clampVal l
    set b := clampVal u
    have ha0 : 0 ≤ a := clampVal_nonneg l
    have hb3 : b ≤ 3 := clampVal_le_three u
    have hm : MeasurableSet (openSlice l u) := (isOpen_openSlice l u).measurableSet
    rw [ν₂₃, Measure.map_apply continuous_ψ.measurable hm,
      Measure.restrict_apply (continuous_ψ.measurable hm)]
    have hsub1 : Set.Ioo (ψInv a) (ψInv b) ⊆
        ψ ⁻¹' openSlice l u ∩ Set.Icc (-Real.sqrt 2) 1 := by
      rintro s ⟨hsa, hsb⟩
      have hsI : s ∈ Set.Icc (-Real.sqrt 2) 1 :=
        ⟨(ψInv_zero ▸ strictMono_ψInv.monotone ha0).trans hsa.le,
          hsb.le.trans (ψInv_three ▸ strictMono_ψInv.monotone hb3)⟩
      refine ⟨?_, hsI⟩
      rw [mem_preimage, openSlice, Set.mem_ofPred_eq, ψ_coe_of_mem hsI]
      have has : a < 2 + s * |s| := by
        simpa [two_add_ψInv_mul_abs] using strictMono_two_add_mul_abs hsa
      have hsb' : 2 + s * |s| < b := by
        simpa [two_add_ψInv_mul_abs] using strictMono_two_add_mul_abs hsb
      exact ⟨(le_max_right 0 l).trans_lt (hcl ▸ has), (hcu ▸ hsb').trans_le (min_le_right 3 u)⟩
    have hsub2 : ψ ⁻¹' openSlice l u ∩ Set.Icc (-Real.sqrt 2) 1 ⊆
        Set.Icc (ψInv a) (ψInv b) := by
      rintro s ⟨hsO, hsI⟩
      have hgs_eq : (ψ s : ℝ) = 2 + s * |s| := ψ_coe_of_mem hsI
      have hgs0 : 0 ≤ 2 + s * |s| := hgs_eq ▸ (ψ s).2.1
      have hgs3 : 2 + s * |s| ≤ 3 := hgs_eq ▸ (ψ s).2.2
      rw [mem_preimage, openSlice, Set.mem_ofPred_eq, hgs_eq] at hsO
      have has : a ≤ 2 + s * |s| := by rw [hcl]; exact max_le hgs0 hsO.1.le
      have hsb : 2 + s * |s| ≤ b := by rw [hcu]; exact le_min hgs3 hsO.2.le
      exact ⟨(strictMono_ψInv.monotone has).trans_eq (ψInv_two_add_mul_abs s),
        (ψInv_two_add_mul_abs s).symm.trans_le (strictMono_ψInv.monotone hsb)⟩
    exact le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
  · have hν1 : ν₁ (openSlice l u) = 0 := by
      rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
    rw [ν₁_openSlice, ENNReal.ofReal_eq_zero, sub_nonpos] at hν1
    have hle : clampVal u ≤ clampVal l := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hν1
      rwa [← sq, ← sq, Real.sq_sqrt (clampVal_nonneg u), Real.sq_sqrt (clampVal_nonneg l)] at hsq
    rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
    symm
    exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (strictMono_ψInv.monotone hle))

private lemma ball_eq_openSlice (x : Icc03) (r : ℝ) :
    Metric.ball x r = openSlice ((x : ℝ) - r) ((x : ℝ) + r) := by
  ext y
  simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, openSlice, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩,
    fun ⟨h1, h2⟩ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma ball_span_pos (x : Icc03) {r : ℝ} (hr : 0 < r) :
    max 0 ((x : ℝ) - r) < min 3 ((x : ℝ) + r) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx3 : (x : ℝ) ≤ 3 := x.2.2
  exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))

private lemma ν₁_real_ball (x : Icc03) {r : ℝ} (hr : 0 < r) :
    ν₁.real (Metric.ball x r) =
      Real.sqrt (min 3 ((x : ℝ) + r)) - Real.sqrt (max 0 ((x : ℝ) - r)) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx3 : (x : ℝ) ≤ 3 := x.2.2
  have hcl : clampVal ((x : ℝ) - r) = max 0 ((x : ℝ) - r) := by
    rw [clampVal, min_eq_right (by linarith)]
  have hcu : clampVal ((x : ℝ) + r) = min 3 ((x : ℝ) + r) := by
    rw [clampVal, max_eq_right (le_min (by norm_num) (by linarith))]
  have hle : Real.sqrt (max 0 ((x : ℝ) - r)) ≤ Real.sqrt (min 3 ((x : ℝ) + r)) :=
    Real.sqrt_le_sqrt (ball_span_pos x hr).le
  rw [measureReal_def, ball_eq_openSlice, ν₁_openSlice, hcl, hcu,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

private lemma ν₂₃_real_ball (x : Icc03) {r : ℝ} (hr : 0 < r) :
    ν₂₃.real (Metric.ball x r) =
      ψInv (min 3 ((x : ℝ) + r)) - ψInv (max 0 ((x : ℝ) - r)) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx3 : (x : ℝ) ≤ 3 := x.2.2
  have hcl : clampVal ((x : ℝ) - r) = max 0 ((x : ℝ) - r) := by
    rw [clampVal, min_eq_right (by linarith)]
  have hcu : clampVal ((x : ℝ) + r) = min 3 ((x : ℝ) + r) := by
    rw [clampVal, max_eq_right (le_min (by norm_num) (by linarith))]
  have hle : ψInv (max 0 ((x : ℝ) - r)) ≤ ψInv (min 3 ((x : ℝ) + r)) :=
    strictMono_ψInv.monotone (ball_span_pos x hr).le
  rw [measureReal_def, ball_eq_openSlice, ν₂₃_openSlice, hcl, hcu,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

private instance instIsOpenPosMeasureCounterexample :
    counterexampleMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hspan := ball_span_pos x hr
  have hsq_lt : Real.sqrt (max 0 ((x : ℝ) - r)) < Real.sqrt (min 3 ((x : ℝ) + r)) :=
    Real.sqrt_lt_sqrt (le_max_left _ _) hspan
  have hpos_real : 0 < ν₁.real (Metric.ball x r) := by rw [ν₁_real_ball x hr]; linarith
  have hpos_ν₁ : 0 < ν₁ (Metric.ball x r) := by
    by_contra! hle
    have hzero : ν₁ (Metric.ball x r) = 0 := nonpos_iff_eq_zero.mp hle
    simp [measureReal_def, hzero] at hpos_real
  exact ((hpos_ν₁.trans_le (Measure.le_add_right le_rfl _)).trans_le (measure_mono hball)).ne'

/-! ### Proof of `HasAnnularDecay counterexampleMeasure (1 / 2)` -/

private lemma quarter_radius_le_span (x : Icc03) {r : ℝ} (hr0 : 0 < r) (hr6 : r ≤ 6) :
    r / 4 ≤ min 3 ((x : ℝ) + r) - max 0 ((x : ℝ) - r) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx3 : (x : ℝ) ≤ 3 := x.2.2
  rcases le_or_gt (x : ℝ) (3 / 2) with hx | hx
  · have ha : max 0 ((x : ℝ) - r) ≤ (x : ℝ) := max_le hx0 (by linarith)
    have hb : (x : ℝ) + r / 4 ≤ min 3 ((x : ℝ) + r) := le_min (by linarith) (by linarith)
    linarith
  · have ha : max 0 ((x : ℝ) - r) ≤ (x : ℝ) - r / 4 := max_le (by linarith) (by linarith)
    have hb : (x : ℝ) ≤ min 3 ((x : ℝ) + r) := le_min hx3 (by linarith)
    linarith

private lemma inner_left_sub_le (x : Icc03) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    max 0 ((x : ℝ) - r * (1 - ε)) - max 0 ((x : ℝ) - r) ≤ r * ε := by
  have hrε : 0 < r * ε := mul_pos hr hε
  have hle : max 0 ((x : ℝ) - r * (1 - ε)) ≤ max 0 ((x : ℝ) - r) + r * ε := by
    refine max_le (by linarith [le_max_left 0 ((x : ℝ) - r)]) ?_
    linarith [le_max_right 0 ((x : ℝ) - r)]
  linarith

private lemma outer_right_sub_le (x : Icc03) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    min 3 ((x : ℝ) + r) - min 3 ((x : ℝ) + r * (1 - ε)) ≤ r * ε := by
  have hrε : 0 < r * ε := mul_pos hr hε
  have hle : min 3 ((x : ℝ) + r) - r * ε ≤ min 3 ((x : ℝ) + r * (1 - ε)) := by
    refine le_min (by linarith [min_le_left 3 ((x : ℝ) + r)]) ?_
    linarith [min_le_right 3 ((x : ℝ) + r)]
  linarith

private lemma ball_inner_eq_univ_of_six_le (x : Icc03) {r ε : ℝ} (hε : ε < 1 / 2) (hr : 6 ≤ r) :
    Metric.ball x (r * (1 - ε)) = Set.univ := by
  have hr1 : 3 < r * (1 - ε) := by nlinarith
  ext y
  simp only [mem_univ, iff_true, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [y.2.1, x.2.2], by linarith [y.2.2, x.2.1]⟩

private lemma sqrt_four_mul (t : ℝ) : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    sqrt_eq_of_sq (c := 2) (q := 4) (by norm_num) (by norm_num)]

private lemma hasAnnularDecayWith_of_small (κ : Measure Icc03) [IsFiniteMeasure κ]
    (hsmall : ∀ (x : Icc03) {r ε : ℝ}, 0 < r → r < 6 → 0 < ε → ε < 1 / 2 →
      κ.real (Metric.ball x r \ Metric.ball x (r * (1 - ε))) ≤
        64 * Real.sqrt ε * κ.real (Metric.ball x r)) :
    HasAnnularDecayWith κ (1 / 2) 64 := by
  rw [hasAnnularDecayWith_iff_measureReal]
  refine ⟨by norm_num, fun x {r ε} hr hε0 hε1 ↦ ?_⟩
  rw [← Real.sqrt_eq_rpow]
  rcases le_or_gt (1 / 2) ε with hε_half | hε_half
  · have hsq : 1 / 2 ≤ Real.sqrt ε := by
      rw [← sqrt_eq_of_sq (c := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsub : κ.real (Metric.ball x r \ Metric.ball x (r * (1 - ε))) ≤
        κ.real (Metric.ball x r) := measureReal_mono sdiff_subset (measure_ne_top _ _)
    exact hsub.trans ((one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg))
  · rcases le_or_gt 6 r with hr6 | hr6
    · rw [ball_inner_eq_univ_of_six_le x hε_half hr6, sdiff_univ, measureReal_empty]; positivity
    · exact hsmall x hr hr6 hε0 hε_half

private lemma hasAnnularDecayWith_ν₁ : HasAnnularDecayWith ν₁ (1 / 2) 64 := by
  refine hasAnnularDecayWith_of_small ν₁ fun x {r ε} hr hr6 hε0 hε_half ↦ ?_
  have hε1 : ε < 1 := by linarith
  set r₁ := r * (1 - ε)
  have hr₁ : 0 < r₁ := mul_pos hr (by linarith)
  have hr₁_le : r₁ ≤ r := mul_le_of_le_one_right hr.le (by linarith)
  rw [measureReal_sdiff (ball_subset_ball hr₁_le) measurableSet_ball,
    ν₁_real_ball x hr, ν₁_real_ball x hr₁]
  set a := max 0 ((x : ℝ) - r); set b := min 3 ((x : ℝ) + r)
  set a₁ := max 0 ((x : ℝ) - r₁); set b₁ := min 3 ((x : ℝ) + r₁)
  have ha0 : 0 ≤ a := le_max_left _ _
  have haa₁ : a ≤ a₁ := max_le_max le_rfl (by linarith)
  have ha₁b₁ : a₁ ≤ b₁ := (ball_span_pos x hr₁).le
  have hb₁b : b₁ ≤ b := min_le_min le_rfl (by linarith)
  have hspan : r / 4 ≤ b - a := quarter_radius_le_span x hr hr6.le
  have ha_diff : a₁ - a ≤ r * ε := inner_left_sub_le x hr hε0
  have hb_diff : b - b₁ ≤ r * ε := outer_right_sub_le x hr hε0
  have hdiff_ab : 0 ≤ Real.sqrt b - Real.sqrt a :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (haa₁.trans (ha₁b₁.trans hb₁b)))
  rcases le_or_gt (x : ℝ) (2 * r) with hxr | hxr
  · have hb4r : b ≤ 4 * r := (min_le_right 3 ((x : ℝ) + r)).trans (by linarith)
    have hden := sub_le_sqrt_sub_sqrt_mul_two ha0 (haa₁.trans (ha₁b₁.trans hb₁b)) hb4r
    rw [sqrt_four_mul] at hden
    have hsqr_le : Real.sqrt r ≤ 16 * (Real.sqrt b - Real.sqrt a) := by
      have hr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      nlinarith [Real.sq_sqrt hr.le]
    have hnum1 : Real.sqrt b - Real.sqrt b₁ ≤ Real.sqrt r * Real.sqrt ε :=
      (sqrt_sub_sqrt_le_sqrt_sub (ha0.trans (haa₁.trans ha₁b₁)) hb₁b).trans
        ((Real.sqrt_le_sqrt hb_diff).trans_eq (Real.sqrt_mul hr.le ε))
    have hnum2 : Real.sqrt a₁ - Real.sqrt a ≤ Real.sqrt r * Real.sqrt ε :=
      (sqrt_sub_sqrt_le_sqrt_sub ha0 haa₁).trans
        ((Real.sqrt_le_sqrt ha_diff).trans_eq (Real.sqrt_mul hr.le ε))
    have hmul := mul_le_mul_of_nonneg_right hsqr_le (Real.sqrt_nonneg ε)
    nlinarith [Real.sqrt_nonneg ε]
  · have ha_eq : a = (x : ℝ) - r := max_eq_right (by linarith)
    have ha_gt_r : r < a := by linarith
    have hb4a : b ≤ 4 * a := (min_le_right 3 ((x : ℝ) + r)).trans (by linarith)
    have hden := sub_le_sqrt_sub_sqrt_mul_two ha0 (haa₁.trans (ha₁b₁.trans hb₁b)) hb4a
    rw [sqrt_four_mul] at hden
    have hnum1 := mul_two_sqrt_sub_sqrt_le_sub ha0 (haa₁.trans ha₁b₁) hb₁b
    have hnum2 := mul_two_sqrt_sub_sqrt_le_sub ha0 le_rfl haa₁
    have hε_le_sq : ε ≤ Real.sqrt ε := by
      have hsq1 : Real.sqrt ε ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hε1.le
      nlinarith [Real.sq_sqrt hε0.le, Real.sqrt_nonneg ε]
    have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr (hr.trans ha_gt_r)
    nlinarith [Real.sqrt_nonneg ε]

private lemma hasAnnularDecayWith_ν₂₃ : HasAnnularDecayWith ν₂₃ (1 / 2) 64 := by
  refine hasAnnularDecayWith_of_small ν₂₃ fun x {r ε} hr hr6 hε0 hε_half ↦ ?_
  have hε1 : ε < 1 := by linarith
  set r₁ := r * (1 - ε)
  have hr₁ : 0 < r₁ := mul_pos hr (by linarith)
  have hr₁_le : r₁ ≤ r := mul_le_of_le_one_right hr.le (by linarith)
  rw [measureReal_sdiff (ball_subset_ball hr₁_le) measurableSet_ball,
    ν₂₃_real_ball x hr, ν₂₃_real_ball x hr₁]
  set a := max 0 ((x : ℝ) - r); set b := min 3 ((x : ℝ) + r)
  set a₁ := max 0 ((x : ℝ) - r₁); set b₁ := min 3 ((x : ℝ) + r₁)
  have haa₁ : a ≤ a₁ := max_le_max le_rfl (by linarith)
  have ha₁b₁ : a₁ ≤ b₁ := (ball_span_pos x hr₁).le
  have hb₁b : b₁ ≤ b := min_le_min le_rfl (by linarith)
  have hab_le : a ≤ b := haa₁.trans (ha₁b₁.trans hb₁b)
  have hspan : r / 4 ≤ b - a := quarter_radius_le_span x hr hr6.le
  have ha_diff : a₁ - a ≤ r * ε := inner_left_sub_le x hr hε0
  have hb_diff : b - b₁ ≤ r * ε := outer_right_sub_le x hr hε0
  have hdiff_ab : 0 ≤ ψInv b - ψInv a := sub_nonneg.mpr (strictMono_ψInv.monotone hab_le)
  rcases le_or_gt |(x : ℝ) - 2| (2 * r) with hxr | hxr
  · have ha_dist : |a - 2| ≤ 4 * r := abs_le.mpr
      ⟨by linarith [(abs_le.mp hxr).1, le_max_right 0 ((x : ℝ) - r)],
       by linarith [(abs_le.mp hxr).2, hab_le.trans (min_le_right 3 ((x : ℝ) + r))]⟩
    have hb_dist : |b - 2| ≤ 4 * r := abs_le.mpr
      ⟨by linarith [(abs_le.mp hxr).1, (le_max_right 0 ((x : ℝ) - r)).trans hab_le],
       by linarith [(abs_le.mp hxr).2, min_le_right 3 ((x : ℝ) + r)]⟩
    have hden := sub_le_ψInv_sub_mul_two_sqrt hab_le ha_dist hb_dist
    rw [sqrt_four_mul] at hden
    have hsqr_le : Real.sqrt r ≤ 16 * (ψInv b - ψInv a) := by
      have hr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      nlinarith [Real.sq_sqrt hr.le]
    have hnum1 : ψInv b - ψInv b₁ ≤ 2 * (Real.sqrt r * Real.sqrt ε) := by
      refine (ψInv_sub_le_two_mul_sqrt hb₁b).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      exact (Real.sqrt_le_sqrt hb_diff).trans_eq (Real.sqrt_mul hr.le ε)
    have hnum2 : ψInv a₁ - ψInv a ≤ 2 * (Real.sqrt r * Real.sqrt ε) := by
      refine (ψInv_sub_le_two_mul_sqrt haa₁).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      exact (Real.sqrt_le_sqrt ha_diff).trans_eq (Real.sqrt_mul hr.le ε)
    have hmul := mul_le_mul_of_nonneg_right hsqr_le (Real.sqrt_nonneg ε)
    nlinarith [Real.sqrt_nonneg ε]
  · set d := |(x : ℝ) - 2| - r with hd_def
    have hd_gt_r : r < d := by linarith
    have hd0 : 0 ≤ d := (hr.trans hd_gt_r).le
    have haway_ab : (2 + d ≤ a ∧ |a - 2| ≤ 4 * d ∧ |b - 2| ≤ 4 * d) ∨
        (b ≤ 2 - d ∧ |a - 2| ≤ 4 * d ∧ |b - 2| ≤ 4 * d) := by
      rcases le_or_gt 2 (x : ℝ) with hx2 | hx2
      · have hd_eq : d = (x : ℝ) - 2 - r := by rw [hd_def, abs_of_nonneg (by linarith)]
        have ha_eq : a = (x : ℝ) - r := max_eq_right (by linarith)
        refine Or.inl ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨?_, ?_⟩⟩
        · linarith
        · linarith [min_le_right 3 ((x : ℝ) + r)]
      · have hd_eq : d = 2 - (x : ℝ) - r := by rw [hd_def, abs_of_neg (by linarith)]; ring
        have hb_eq : b = (x : ℝ) + r := min_eq_right (by linarith)
        refine Or.inr ⟨by linarith, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · linarith [le_max_right 0 ((x : ℝ) - r)]
        · linarith
    have ha_dist : |a - 2| ≤ 4 * d := haway_ab.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
    have hb_dist : |b - 2| ≤ 4 * d := haway_ab.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2)
    have haway1 : 2 + d ≤ b₁ ∨ b ≤ 2 - d := haway_ab.elim
      (fun h ↦ Or.inl (h.1.trans (haa₁.trans ha₁b₁))) (fun h ↦ Or.inr h.1)
    have haway2 : 2 + d ≤ a ∨ a₁ ≤ 2 - d := haway_ab.elim
      (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr ((ha₁b₁.trans hb₁b).trans h.1))
    have hden := sub_le_ψInv_sub_mul_two_sqrt hab_le ha_dist hb_dist
    rw [sqrt_four_mul] at hden
    have hnum1 := ψInv_sub_mul_two_sqrt_le hd0 hb₁b haway1
    have hnum2 := ψInv_sub_mul_two_sqrt_le hd0 haa₁ haway2
    have hε_le_sq : ε ≤ Real.sqrt ε := by
      have hsq1 : Real.sqrt ε ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hε1.le
      nlinarith [Real.sq_sqrt hε0.le, Real.sqrt_nonneg ε]
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (hr.trans hd_gt_r)
    nlinarith [Real.sqrt_nonneg ε]

private lemma hasAnnularDecay_counterexampleMeasure :
    HasAnnularDecay counterexampleMeasure (1 / 2) :=
  (hasAnnularDecayWith_add hasAnnularDecayWith_ν₁ hasAnnularDecayWith_ν₂₃).hasAnnularDecay

/-! ### Lipschitz test function and sharp failure of `(3 / 4)`-Hölder regularity -/

private def testFun (x : Icc03) : ℝ := max 0 (1 - 4 * (x : ℝ))

private lemma testFun_nonneg (x : Icc03) : 0 ≤ testFun x := le_max_left _ _

private lemma testFun_le_one (x : Icc03) : testFun x ≤ 1 :=
  max_le zero_le_one (by linarith [x.2.1])

private lemma testFun_eq_zero_of_ge {x : Icc03} (hx : 1 / 4 ≤ (x : ℝ)) : testFun x = 0 :=
  max_eq_left (by linarith)

private lemma lipschitzWith_testFun : LipschitzWith 4 testFun := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp [testFun]
  have habs1 : -|(x : ℝ) - (y : ℝ)| ≤ (x : ℝ) - (y : ℝ) := neg_abs_le _
  have habs2 : (x : ℝ) - (y : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := le_abs_self _
  rcases le_total 0 (1 - 4 * (x : ℝ)) with hx | hx <;>
    rcases le_total 0 (1 - 4 * (y : ℝ)) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_right hx, max_eq_left hy]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left hx, max_eq_right hy]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left hx, max_eq_left hy]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def testBCF : Icc03 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup testFun lipschitzWith_testFun.continuous 1
    fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (testFun_nonneg x)]; exact testFun_le_one x

private noncomputable def testVarHolder :
    TauCeti.VariableHolderSpace (fun _ : Icc03 ↦ (1 : ℝ)) ℝ :=
  TauCeti.VariableHolderSpace.ofBoundedContinuousFunction testBCF <|
    TauCeti.memVarHolder_def _ _ |>.mpr ⟨4, by norm_num, fun x y _ ↦ by
      simpa [testBCF, Real.rpow_one] using lipschitzWith_testFun.dist_le_mul x y⟩

private lemma coe_testVarHolder : (testVarHolder : Icc03 → ℝ) = testFun :=
  funext fun x ↦ by simp [testVarHolder, testBCF]

private lemma integral_ν₁_le_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    ∫ y in {y : Icc03 | (y : ℝ) ≤ u}, testFun y ∂ν₁ =
      Real.sqrt u * (1 - 4 / 3 * u) := by
  set L : Set Icc03 := {y : Icc03 | (y : ℝ) ≤ u}
  have hL_meas : MeasurableSet L :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  rw [ν₁, setIntegral_map hL_meas lipschitzWith_testFun.continuous.aestronglyMeasurable
    continuous_φ₁.measurable.aemeasurable,
    Measure.restrict_restrict (continuous_φ₁.measurable hL_meas)]
  have hpre : φ₁ ⁻¹' L ∩ Set.Icc 0 (Real.sqrt 3) = Set.Icc 0 (Real.sqrt u) := by
    ext s
    simp only [mem_inter_iff, mem_preimage, L, Set.mem_ofPred_eq, mem_Icc]
    refine ⟨fun ⟨hsL, hs0, hs3⟩ ↦ ⟨hs0, ?_⟩, fun ⟨hs0, hsu⟩ ↦ ?_⟩
    · rw [φ₁_coe_of_mem ⟨hs0, hs3⟩] at hsL
      exact (Real.sqrt_sq hs0).symm.trans_le (Real.sqrt_le_sqrt hsL)
    · have hs3 : s ≤ Real.sqrt 3 := hsu.trans (Real.sqrt_le_sqrt (by linarith))
      refine ⟨?_, hs0, hs3⟩
      rw [φ₁_coe_of_mem ⟨hs0, hs3⟩]
      nlinarith [Real.sq_sqrt hu0, Real.sqrt_nonneg u]
  rw [hpre]
  have heq_on : Set.EqOn (fun s : ℝ ↦ testFun (φ₁ s)) (fun s : ℝ ↦ 1 - 4 * s ^ 2)
      (Set.Icc 0 (Real.sqrt u)) := by
    rintro s ⟨hs0, hsu⟩
    have hs3 : s ≤ Real.sqrt 3 := hsu.trans (Real.sqrt_le_sqrt (by linarith))
    have hs2_u : s ^ 2 ≤ u := by nlinarith [Real.sq_sqrt hu0, Real.sqrt_nonneg u]
    dsimp [testFun]
    rw [φ₁_coe_of_mem ⟨hs0, hs3⟩, max_eq_right (by linarith)]
  rw [setIntegral_congr_fun measurableSet_Icc heq_on, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg u)]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (Real.sqrt u) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ 4 * s ^ 2) volume 0 (Real.sqrt u) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (Real.sqrt u)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [smul_eq_mul, sub_zero, mul_one, zero_pow (by positivity : 2 + 1 ≠ 0)]
  have hsq : Real.sqrt u ^ 3 = Real.sqrt u * u := by
    rw [pow_succ, Real.sq_sqrt hu0]; ring
  rw [hsq]
  ring

private lemma integral_ν₁_univ : ∫ y, testFun y ∂ν₁ = 1 / 3 := by
  set L : Set Icc03 := {y : Icc03 | (y : ℝ) ≤ 1 / 4}
  have hL_meas : MeasurableSet L :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hind : L.indicator testFun = testFun := by
    ext y
    by_cases hy : y ∈ L
    · exact indicator_of_mem hy testFun
    · rw [indicator_of_notMem hy]
      simp only [L, Set.mem_ofPred_eq, not_le] at hy
      exact (testFun_eq_zero_of_ge hy.le).symm
  rw [← hind, integral_indicator hL_meas,
    integral_ν₁_le_sub (by norm_num) le_rfl,
    sqrt_eq_of_sq (c := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)]
  norm_num

private lemma integral_ν₂₃_univ_le :
    ∫ y, testFun y ∂ν₂₃ ≤ Real.sqrt 2 - Real.sqrt (7 / 4) := by
  set S : Set Icc03 := openSlice (-1) (1 / 4)
  have hS_meas : MeasurableSet S := (isOpen_openSlice (-1) (1 / 4)).measurableSet
  have hind : S.indicator testFun = testFun := by
    ext y
    by_cases hy : y ∈ S
    · exact indicator_of_mem hy testFun
    · rw [indicator_of_notMem hy]
      have hy_ge : 1 / 4 ≤ (y : ℝ) := by
        by_contra! hlt
        exact hy ⟨by linarith [y.2.1], hlt⟩
      exact (testFun_eq_zero_of_ge hy_ge).symm
  rw [← hind, integral_indicator hS_meas]
  have hle : ∫ y in S, testFun y ∂ν₂₃ ≤ ∫ _ in S, (1 : ℝ) ∂ν₂₃ :=
    setIntegral_mono_on (lipschitzWith_testFun.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
      (integrableOn_const (measure_ne_top ν₂₃ S)) hS_meas fun y _ ↦ testFun_le_one y
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, ν₂₃_openSlice] at hle
  have hcl : clampVal (-1) = 0 := by norm_num [clampVal]
  have hcu : clampVal (1 / 4) = 1 / 4 := by norm_num [clampVal]
  have hψ : ψInv (1 / 4) - ψInv 0 = Real.sqrt 2 - Real.sqrt (7 / 4) := by
    have h14 : ¬ (2 : ℝ) ≤ 1 / 4 := by norm_num
    rw [ψInv_zero]
    simp only [ψInv, h14, ↓reduceIte, show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num]
    ring
  rw [hcl, hcu, hψ, ENNReal.toReal_ofReal] at hle
  · exact hle
  · have hlt : Real.sqrt (7 / 4) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    linarith

private def x₀ : Icc03 := ⟨1, by norm_num⟩

private noncomputable def num₀ : ℝ := ∫ y, testFun y ∂counterexampleMeasure

private noncomputable def den₀ : ℝ := counterexampleMeasure.real (Metric.ball x₀ 1)

private noncomputable def optQ : ℝ := num₀ / den₀

private lemma den₀_eq : den₀ = 2 * Real.sqrt 2 := by
  rw [den₀, counterexampleMeasure_real_apply, ν₁_real_ball x₀ one_pos, ν₂₃_real_ball x₀ one_pos]
  have hx : (x₀ : ℝ) = 1 := rfl
  rw [hx]
  have hmin : min 3 ((1 : ℝ) + 1) = 2 := by norm_num
  have hmax : max 0 ((1 : ℝ) - 1) = 0 := by norm_num
  have hψ2 : ψInv 2 = 0 := by simp [ψInv]
  rw [hmin, hmax, hψ2, ψInv_zero, Real.sqrt_zero]
  ring

private lemma den₀_pos : 0 < den₀ := by rw [den₀_eq]; positivity

private lemma sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 17 / 12 := by
  refine ⟨?_, ?_⟩
  · rw [← sqrt_eq_of_sq (c := 7 / 5) (q := 49 / 25) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← sqrt_eq_of_sq (c := 17 / 12) (q := 289 / 144) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma one_div_nine_lt_optQ_and_lt_one_div_six :
    1 / 9 < optQ ∧ optQ < 1 / 6 := by
  have hint_ν₁ : Integrable testFun ν₁ :=
    lipschitzWith_testFun.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ν₂₃ : Integrable testFun ν₂₃ :=
    lipschitzWith_testFun.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnum_eq : num₀ = (∫ y, testFun y ∂ν₁) + ∫ y, testFun y ∂ν₂₃ := by
    rw [num₀, counterexampleMeasure, integral_add_measure hint_ν₁ hint_ν₂₃]
  have hnonneg_ν₂₃ : 0 ≤ ∫ y, testFun y ∂ν₂₃ :=
    integral_nonneg (show 0 ≤ testFun from testFun_nonneg)
  have hnum_ge : 1 / 3 ≤ num₀ := by
    rw [hnum_eq, integral_ν₁_univ]; linarith
  have hsq74 : 31 / 24 < Real.sqrt (7 / 4) := by
    rw [← sqrt_eq_of_sq (c := 31 / 24) (q := 961 / 576) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnum_lt : num₀ < 11 / 24 := by
    linarith [hnum_eq, integral_ν₁_univ, integral_ν₂₃_univ_le, sqrt_two_bounds.2, hsq74]
  have hden_lt : den₀ < 3 := by rw [den₀_eq]; linarith [sqrt_two_bounds.2]
  have hden_gt : 14 / 5 < den₀ := by rw [den₀_eq]; linarith [sqrt_two_bounds.1]
  rw [optQ]
  refine ⟨(lt_div_iff₀ den₀_pos).mpr (by linarith), (div_lt_iff₀ den₀_pos).mpr (by linarith)⟩

private lemma measureReal_univ_lt_five : counterexampleMeasure.real Set.univ < 5 := by
  have huniv : (Set.univ : Set Icc03) = Metric.ball x₀ 4 := by
    ext y
    simp only [mem_univ, true_iff, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hx : (x₀ : ℝ) = 1 := rfl
    rw [hx]
    exact abs_lt.mpr ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  rw [huniv, counterexampleMeasure_real_apply, ν₁_real_ball x₀ (by norm_num),
    ν₂₃_real_ball x₀ (by norm_num)]
  have hx : (x₀ : ℝ) = 1 := rfl
  rw [hx]
  have hmin : min 3 ((1 : ℝ) + 4) = 3 := by norm_num
  have hmax : max 0 ((1 : ℝ) - 4) = 0 := by norm_num
  have hsq3 : Real.sqrt 3 < 2 := by
    rw [← sqrt_eq_of_sq (c := 2) (q := 4) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hmin, hmax, ψInv_three, ψInv_zero, Real.sqrt_zero]
  linarith [sqrt_two_bounds.2]

private lemma setIntegral_ball_eq_num₀ {x : Icc03} {r : ℝ} (hl : (x : ℝ) - r ≤ 0)
    (hu : 1 / 4 ≤ (x : ℝ) + r) :
    ∫ y in Metric.ball x r, testFun y ∂counterexampleMeasure = num₀ := by
  set z0 : Icc03 := ⟨0, by norm_num⟩
  have hae : (Metric.ball x r).indicator testFun =ᵐ[counterexampleMeasure] testFun := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z0}ᶜ, ?_, fun y hy ↦ ?_⟩
    · rw [mem_ae_iff, compl_compl]; exact counterexampleMeasure_singleton z0
    · rw [mem_compl_iff, mem_singleton_iff] at hy
      by_cases hyb : y ∈ Metric.ball x r
      · exact indicator_of_mem hyb testFun
      · rw [indicator_of_notMem hyb]
        have hy_pos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1
          (fun h0 ↦ hy (Subtype.ext h0.symm))
        have hy_ge : 1 / 4 ≤ (y : ℝ) := by
          by_contra! hlt
          apply hyb
          rw [ball_eq_openSlice, openSlice, Set.mem_ofPred_eq]
          exact ⟨hl.trans_lt hy_pos, hlt.trans_le hu⟩
        exact (testFun_eq_zero_of_ge hy_ge).symm
  rw [← integral_indicator measurableSet_ball, integral_congr_ae hae, num₀]

private lemma setIntegral_ball_le_num₀ (x : Icc03) (r : ℝ) :
    ∫ y in Metric.ball x r, testFun y ∂counterexampleMeasure ≤ num₀ := by
  have hint : Integrable testFun counterexampleMeasure :=
    lipschitzWith_testFun.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact setIntegral_le_integral hint (.of_forall testFun_nonneg)

private lemma setIntegral_ball_le_sub_sqrt (x : Icc03) (r : ℝ)
    (hu0 : 0 ≤ (x : ℝ) - r) (hu1 : (x : ℝ) - r ≤ 1 / 4) :
    ∫ y in Metric.ball x r, testFun y ∂counterexampleMeasure ≤
      num₀ - 2 / 3 * Real.sqrt ((x : ℝ) - r) := by
  set u := (x : ℝ) - r
  set L : Set Icc03 := {y : Icc03 | (y : ℝ) ≤ u}
  have hL_meas : MeasurableSet L :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hdisj : Disjoint (Metric.ball x r) L :=
    disjoint_left.mpr fun y hyB hyL ↦ by
      rw [ball_eq_openSlice, openSlice, Set.mem_ofPred_eq] at hyB
      simp only [L, Set.mem_ofPred_eq] at hyL
      linarith
  have hint : Integrable testFun counterexampleMeasure :=
    lipschitzWith_testFun.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hunion : (∫ y in Metric.ball x r, testFun y ∂counterexampleMeasure) +
      ∫ y in L, testFun y ∂counterexampleMeasure ≤ num₀ := by
    rw [← setIntegral_union hdisj hL_meas hint.integrableOn hint.integrableOn]
    exact setIntegral_le_integral hint (.of_forall testFun_nonneg)
  have hint_ν₁ : IntegrableOn testFun L ν₁ :=
    (lipschitzWith_testFun.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hint_ν₂₃ : IntegrableOn testFun L ν₂₃ :=
    (lipschitzWith_testFun.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hL_ge : 2 / 3 * Real.sqrt u ≤ ∫ y in L, testFun y ∂counterexampleMeasure := by
    rw [counterexampleMeasure, Measure.restrict_add, integral_add_measure hint_ν₁ hint_ν₂₃,
      integral_ν₁_le_sub hu0 hu1]
    have hnonneg : 0 ≤ ∫ y in L, testFun y ∂ν₂₃ :=
      integral_nonneg (show 0 ≤ testFun from testFun_nonneg)
    have hcoef : 2 / 3 ≤ 1 - 4 / 3 * u := by linarith
    nlinarith [Real.sqrt_nonneg u]
  linarith

private lemma sqrt_two_sub_sqrt_two_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.sqrt 2 - Real.sqrt (2 - u) ≤ 1 / 4 * Real.sqrt u := by
  have h1 : 1 ≤ Real.sqrt (2 - u) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have h2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hprod : (Real.sqrt 2 - Real.sqrt (2 - u)) * 2 ≤ u := by
    have hdiff : 0 ≤ Real.sqrt 2 - Real.sqrt (2 - u) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by linarith : 0 ≤ 2 - u)]
  have hsq_half : Real.sqrt u ≤ 1 / 2 := by
    rw [← sqrt_eq_of_sq (c := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)]
    exact Real.sqrt_le_sqrt hu1
  nlinarith [Real.sq_sqrt hu0, Real.sqrt_nonneg u]

private lemma measureReal_ball_x₀_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 4) :
    den₀ - 5 / 2 * Real.sqrt u ≤ counterexampleMeasure.real (Metric.ball x₀ (1 - u)) := by
  have hr : 0 < 1 - u := by linarith
  rw [counterexampleMeasure_real_apply, ν₁_real_ball x₀ hr, ν₂₃_real_ball x₀ hr]
  have hx : (x₀ : ℝ) = 1 := rfl
  rw [hx]
  have hmin : min 3 (1 + (1 - u)) = 2 - u := (min_eq_right (by linarith)).trans (by ring)
  have hmax : max 0 (1 - (1 - u)) = u := (max_eq_right (by linarith)).trans (by ring)
  rw [hmin, hmax]
  have h2u : ¬ (2 ≤ 2 - u) := by linarith
  have hu2 : ¬ (2 ≤ u) := by linarith
  simp only [ψInv, h2u, hu2, ↓reduceIte]
  have hsub1 : (2 : ℝ) - (2 - u) = u := by ring
  rw [hsub1, den₀_eq]
  linarith [sqrt_two_sub_sqrt_two_sub_le hu0.le hu1.le]

private lemma setAverage_norm_testBCF_eq (x : Icc03) (r : ℝ) :
    (⨍ y in Metric.ball x r, ‖testBCF y‖ ∂counterexampleMeasure) =
      (∫ y in Metric.ball x r, testFun y ∂counterexampleMeasure) /
        counterexampleMeasure.real (Metric.ball x r) := by
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  change ‖testFun y‖ = testFun y
  exact Real.norm_of_nonneg (testFun_nonneg y)

private lemma realMaximalFunction_x₀ :
    realMaximalFunction counterexampleMeasure testFun x₀ = optQ := by
  have hcoe : (testBCF : Icc03 → ℝ) = testFun := rfl
  rw [← hcoe, realMaximalFunction_eq_sSup_setAverage_norm]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    rw [setAverage_norm_testBCF_eq]
    have hm_pos : 0 < counterexampleMeasure.real (Metric.ball x₀ r) :=
      measureReal_ball_pos counterexampleMeasure x₀ hr
    rw [div_le_iff₀ hm_pos]
    rcases le_or_gt r (3 / 4) with hr34 | hr34
    · have hzero : ∫ y in Metric.ball x₀ r, testFun y ∂counterexampleMeasure = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ testFun_eq_zero_of_ge ?_
        rw [ball_eq_openSlice, openSlice, Set.mem_ofPred_eq] at hy
        have hx : (x₀ : ℝ) = 1 := rfl
        rw [hx] at hy; linarith
      rw [hzero]
      exact mul_nonneg (one_div_nine_lt_optQ_and_lt_one_div_six.1.le.trans' (by norm_num)) hm_pos.le
    · rcases le_or_gt 1 r with hr1 | hr1
      · have hden_le : den₀ ≤ counterexampleMeasure.real (Metric.ball x₀ r) :=
          measureReal_mono (ball_subset_ball hr1) (measure_ne_top _ _)
        have hnum_le := setIntegral_ball_le_num₀ x₀ r
        have hq_nonneg : 0 ≤ optQ := by linarith [one_div_nine_lt_optQ_and_lt_one_div_six.1]
        have hqd : num₀ = optQ * den₀ := by rw [optQ, div_mul_cancel₀ _ den₀_pos.ne']
        exact hnum_le.trans (hqd ▸ mul_le_mul_of_nonneg_left hden_le hq_nonneg)
      · set u := 1 - r
        have hu0 : 0 < u := by linarith
        have hu1 : u < 1 / 4 := by linarith
        have hx : (x₀ : ℝ) - r = u := rfl
        have hnum := setIntegral_ball_le_sub_sqrt x₀ r (hx ▸ hu0.le) (hx ▸ hu1.le)
        rw [hx] at hnum
        have hden := measureReal_ball_x₀_ge hu0 hu1
        rw [show 1 - u = r by ring] at hden
        have hqd : num₀ = optQ * den₀ := by rw [optQ, div_mul_cancel₀ _ den₀_pos.ne']
        have hq_pos : 0 < optQ := by linarith [one_div_nine_lt_optQ_and_lt_one_div_six.1]
        have hq_lt : optQ < 1 / 6 := one_div_nine_lt_optQ_and_lt_one_div_six.2
        nlinarith [Real.sqrt_nonneg u]
  · have hmem : (⨍ y in Metric.ball x₀ 1, ‖testBCF y‖ ∂counterexampleMeasure) ∈
        (fun r ↦ ⨍ y in Metric.ball x₀ r, ‖testBCF y‖ ∂counterexampleMeasure) '' Set.Ioi 0 :=
      ⟨1, one_pos, rfl⟩
    refine le_trans ?_ (le_csSup (bddAbove_image_setAverage_norm_ball testBCF x₀) hmem)
    rw [setAverage_norm_testBCF_eq,
      setIntegral_ball_eq_num₀ (by change (1 : ℝ) - 1 ≤ 0; norm_num)
        (by change (1 / 4 : ℝ) ≤ 1 + 1; norm_num),
      ← den₀, ← optQ]

private lemma realMaximalFunction_shift_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 16) :
    realMaximalFunction counterexampleMeasure testFun
        ⟨1 + h, ⟨by linarith, by linarith⟩⟩ ≤ optQ - 1 / 45 * Real.sqrt h := by
  set xh : Icc03 := ⟨1 + h, ⟨by linarith, by linarith⟩⟩
  have hxh : (xh : ℝ) = 1 + h := rfl
  have hcoe : (testBCF : Icc03 → ℝ) = testFun := rfl
  have hq_gt : 1 / 9 < optQ := one_div_nine_lt_optQ_and_lt_one_div_six.1
  have hq_lt : optQ < 1 / 6 := one_div_nine_lt_optQ_and_lt_one_div_six.2
  have hqd : num₀ = optQ * den₀ := by rw [optQ, div_mul_cancel₀ _ den₀_pos.ne']
  rw [← hcoe, realMaximalFunction_eq_sSup_setAverage_norm]
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  dsimp only
  rw [setAverage_norm_testBCF_eq]
  set D := counterexampleMeasure.real (Metric.ball xh r) with hD_def
  have hD_pos : 0 < D := measureReal_ball_pos counterexampleMeasure xh hr
  have hD_lt5 : D < 5 :=
    (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_lt measureReal_univ_lt_five
  rw [div_le_iff₀ hD_pos]
  rcases le_or_gt r (3 / 4 + h) with hr_small | hr_small
  · have hzero : ∫ y in Metric.ball xh r, testFun y ∂counterexampleMeasure = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ testFun_eq_zero_of_ge ?_
      rw [ball_eq_openSlice, openSlice, Set.mem_ofPred_eq, hxh] at hy
      linarith
    rw [hzero]
    have hsqh : Real.sqrt h ≤ 1 / 4 := by
      rw [← sqrt_eq_of_sq (c := 1 / 4) (q := 1 / 16) (by norm_num) (by norm_num)]
      exact Real.sqrt_le_sqrt hh1
    exact mul_nonneg (by linarith) hD_pos.le
  · suffices hgap : 1 / 9 * Real.sqrt h ≤ optQ * D -
        ∫ y in Metric.ball xh r, testFun y ∂counterexampleMeasure by
      have hdiv : 1 / 45 * Real.sqrt h * D ≤ 1 / 9 * Real.sqrt h := by
        nlinarith [Real.sqrt_nonneg h]
      linarith
    rcases le_or_gt (1 + h) r with hr_large | hr_large
    · have hD_ge : den₀ + Real.sqrt h ≤ D := by
        rw [hD_def, counterexampleMeasure_real_apply, ν₁_real_ball xh hr,
          ν₂₃_real_ball xh hr, hxh]
        have hmax : max 0 (1 + h - r) = 0 := max_eq_left (by linarith)
        have hb_ge : 2 + 2 * h ≤ min 3 (1 + h + r) := le_min (by linarith) (by linarith)
        have hb2 : 2 ≤ min 3 (1 + h + r) := by linarith
        rw [hmax]
        have hψb : ψInv (min 3 (1 + h + r)) = Real.sqrt (min 3 (1 + h + r) - 2) := by
          simp [ψInv, hb2]
        rw [ψInv_zero, hψb, Real.sqrt_zero, sub_zero, den₀_eq]
        have h1 : Real.sqrt 2 ≤ Real.sqrt (min 3 (1 + h + r)) := Real.sqrt_le_sqrt hb2
        have h2 : Real.sqrt h ≤ Real.sqrt (min 3 (1 + h + r) - 2) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      have hnum_le := setIntegral_ball_le_num₀ xh r
      nlinarith [Real.sqrt_nonneg h]
    · set u := 1 + h - r with hu_def
      have hu0 : 0 < u := by linarith
      have hu1 : u < 1 / 4 := by linarith
      have hxh_sub : (xh : ℝ) - r = u := rfl
      have hnum := setIntegral_ball_le_sub_sqrt xh r (hxh_sub ▸ hu0.le) (hxh_sub ▸ hu1.le)
      rw [hxh_sub] at hnum
      rcases le_or_gt u (2 * h) with hu_2h | hu_2h
      · have hD_ge : den₀ - 5 / 4 * Real.sqrt u + Real.sqrt (2 * h - u) ≤ D := by
          rw [hD_def, counterexampleMeasure_real_apply, ν₁_real_ball xh hr,
            ν₂₃_real_ball xh hr, hxh]
          have hmax : max 0 (1 + h - r) = u := max_eq_right hu0.le
          have hmin : min 3 (1 + h + r) = 2 + 2 * h - u :=
            (min_eq_right (by linarith)).trans (by linarith [hu_def])
          rw [hmax, hmin]
          have hb2 : 2 ≤ 2 + 2 * h - u := by linarith
          have hu2 : ¬ (2 ≤ u) := by linarith
          simp only [ψInv, hb2, hu2, ↓reduceIte]
          have hsub : 2 + 2 * h - u - 2 = 2 * h - u := by ring
          rw [hsub, den₀_eq]
          have hsqb : Real.sqrt 2 ≤ Real.sqrt (2 + 2 * h - u) := Real.sqrt_le_sqrt hb2
          linarith [sqrt_two_sub_sqrt_two_sub_le hu0.le hu1.le]
        have hsum_sq : Real.sqrt h ≤ Real.sqrt u + Real.sqrt (2 * h - u) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          nlinarith [Real.sq_sqrt hu0.le, Real.sq_sqrt (sub_nonneg.mpr hu_2h),
            Real.sqrt_nonneg u, Real.sqrt_nonneg (2 * h - u)]
        nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg (2 * h - u)]
      · have hsub_ball : Metric.ball x₀ (1 - u) ⊆ Metric.ball xh r := by
          intro y hy
          rw [ball_eq_openSlice, openSlice, Set.mem_ofPred_eq] at hy ⊢
          have hx0 : (x₀ : ℝ) = 1 := rfl
          rw [hx0] at hy; rw [hxh]
          exact ⟨by linarith, by linarith⟩
        have hD_ge : den₀ - 5 / 2 * Real.sqrt u ≤ D :=
          (measureReal_ball_x₀_ge hu0 hu1).trans
            (measureReal_mono hsub_ball (measure_ne_top _ _))
        have hsq_hu : Real.sqrt h ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg u]

private lemma not_memVarHolder_realMaximalFunction_testFun :
    ¬ TauCeti.MemVarHolder (fun _ : Icc03 ↦ (3 / 4 : ℝ))
        (realMaximalFunction counterexampleMeasure testFun) := by
  intro hf
  obtain ⟨C, hC0, hC⟩ := (TauCeti.memVarHolder_def _ _).mp hf
  set t : ℝ := min (1 / 2) (1 / (90 * (C + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_C : t ≤ 1 / (90 * (C + 1)) := min_le_right _ _
  set h : ℝ := t ^ 4
  have hh0 : 0 < h := pow_pos ht_pos 4
  have hh1 : h ≤ 1 / 16 := by
    have hpow := pow_le_pow_left₀ ht_pos.le ht_half 4
    norm_num at hpow; exact hpow
  set xh : Icc03 := ⟨1 + h, ⟨by linarith, by linarith⟩⟩
  have hne : x₀ ≠ xh := fun heq ↦ by
    have : (1 : ℝ) = 1 + h := congrArg Subtype.val heq
    linarith
  have hdist : dist x₀ xh = h := by
    change |(1 : ℝ) - (1 + h)| = h
    rw [show (1 : ℝ) - (1 + h) = -h by ring, abs_neg, abs_of_pos hh0]
  have hrpow : h ^ (3 / 4 : ℝ) = t ^ 3 := by
    rw [show h = t ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hsq : Real.sqrt h = t ^ 2 := by
    rw [show h = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  have hbound := hC hne
  rw [hdist, hrpow, Real.dist_eq, realMaximalFunction_x₀] at hbound
  have hshift := realMaximalFunction_shift_le hh0 hh1
  rw [hsq] at hshift
  have hlow : 1 / 45 * t ^ 2 ≤
      |optQ - realMaximalFunction counterexampleMeasure testFun xh| :=
    (by linarith : 1 / 45 * t ^ 2 ≤ optQ - realMaximalFunction counterexampleMeasure testFun xh
      ).trans (le_abs_self _)
  have hstep : 1 / 45 * t ^ 2 ≤ C * t ^ 3 := hlow.trans hbound
  have hCt : C * t ≤ 1 / 90 := by
    have hpos90 : 0 < 90 * (C + 1) := by positivity
    calc C * t ≤ (C + 1) * (1 / (90 * (C + 1))) :=
          mul_le_mul (by linarith) ht_C ht_pos.le (by positivity)
      _ = 1 / 90 := by field_simp [hpos90.ne']
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  nlinarith

end CounterexampleConstruction

/-! ### Public disproof theorems for un-repaired variable-exponent continuity -/

/-- **Counterexample on `[0, 3]` when `δ < β < α ≤ 1`.**
For `δ = 1 / 2`, `α = fun _ ↦ 1`, and `β = fun _ ↦ 3 / 4` on the compact metric Borel space
`Set.Icc (0 : ℝ) 3`, there exists a Borel measure `μ` satisfying `μ.IsOpenPosMeasure`,
`IsFiniteMeasureOnBounded μ`, and `HasAnnularDecay μ δ`, together with a function
`f : TauCeti.VariableHolderSpace α ℝ` whose centered Hardy–Littlewood maximal function
`realMaximalFunction μ f` fails `TauCeti.MemVarHolder β`; in particular, no operator from
`TauCeti.VariableHolderSpace α ℝ` to `TauCeti.VariableHolderSpace β ℝ` represents
`realMaximalFunction μ`. -/
theorem exists_hasAnnularDecay_not_memVarHolder_realMaximalFunction :
    let δ : ℝ := 1 / 2
    let α : Set.Icc (0 : ℝ) 3 → ℝ := fun _ ↦ 1
    let β : Set.Icc (0 : ℝ) 3 → ℝ := fun _ ↦ 3 / 4
    ∃ μ : Measure (Set.Icc (0 : ℝ) 3),
      (0 < δ ∧ δ ≤ 1) ∧
      μ.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBounded μ ∧
      HasAnnularDecay μ δ ∧
      (∀ x, 0 < α x ∧ α x ≤ 1) ∧
      (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      (⨆ x, ENNReal.ofReal (β x / α x)) < 1 ∧
      (∃ f : TauCeti.VariableHolderSpace α ℝ,
        ¬ TauCeti.MemVarHolder β (realMaximalFunction μ (f : Set.Icc (0 : ℝ) 3 → ℝ))) ∧
      ¬ ∃ T : TauCeti.VariableHolderSpace α ℝ → TauCeti.VariableHolderSpace β ℝ,
        (∀ g x, T g x = realMaximalFunction μ (g : Set.Icc (0 : ℝ) 3 → ℝ) x) ∧ Continuous T := by
  intro δ α β
  refine ⟨counterexampleMeasure, ⟨by norm_num [δ], by norm_num [δ]⟩, inferInstance, inferInstance,
    hasAnnularDecay_counterexampleMeasure, fun _ ↦ ⟨by norm_num [α], by norm_num [α]⟩,
    fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩, ?_, ⟨testVarHolder, ?_⟩, ?_⟩
  · calc (⨆ x : Set.Icc (0 : ℝ) 3, ENNReal.ofReal (β x / α x))
        ≤ ENNReal.ofReal (3 / 4) := iSup_le fun _ ↦ by norm_num [α, β]
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  · rw [coe_testVarHolder]
    exact not_memVarHolder_realMaximalFunction_testFun
  · intro hex
    rcases hex with ⟨T, hT⟩
    have hmem : TauCeti.MemVarHolder β ((T testVarHolder : TauCeti.VariableHolderSpace β ℝ) :
        Set.Icc (0 : ℝ) 3 → ℝ) := (T testVarHolder).memVarHolder
    have heq : ((T testVarHolder : TauCeti.VariableHolderSpace β ℝ) : Set.Icc (0 : ℝ) 3 → ℝ) =
        realMaximalFunction counterexampleMeasure testFun := by
      ext x
      rw [hT.1 testVarHolder x, coe_testVarHolder]
    rw [heq] at hmem
    exact not_memVarHolder_realMaximalFunction_testFun hmem

/-- **Disproof of universal variable-exponent maximal continuity for `α : X → (0, 1]`.**
It is not true that for every metric Borel measure space `(X, μ)` with an open-positive measure
finite on bounded sets satisfying `HasAnnularDecay μ δ` for some `δ ∈ (0, 1]` and all exponents
`α : X → (0, 1]` and `β : X → [0, 1]` with `(⨆ x, ENNReal.ofReal (β x / α x)) < 1`, there exists
a continuous operator `TauCeti.VariableHolderSpace α ℝ → TauCeti.VariableHolderSpace β ℝ`
representing `realMaximalFunction μ`. -/
theorem not_forall_exists_continuous_maximal_of_alpha_le_one :
    ¬ ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
        (δ : ℝ), 0 < δ → δ ≤ 1 → [HasAnnularDecay μ δ] →
        ∀ (α β : X → ℝ), (∀ x, 0 < α x ∧ α x ≤ 1) → (∀ x, 0 ≤ β x ∧ β x ≤ 1) →
          (⨆ x, ENNReal.ofReal (β x / α x)) < 1 →
          ∃ T : TauCeti.VariableHolderSpace α ℝ → TauCeti.VariableHolderSpace β ℝ,
            (∀ g x, T g x = realMaximalFunction μ (g : X → ℝ) x) ∧ Continuous T := by
  intro hall
  obtain ⟨μ, ⟨hδ0, hδ1⟩, hopen, hfin, hann, hα, hβ, hsup, _, hnoT⟩ :=
    exists_hasAnnularDecay_not_memVarHolder_realMaximalFunction
  exact hnoT (@hall (Set.Icc (0 : ℝ) 3) _ _ _ μ hopen hfin (1 / 2) hδ0 hδ1 hann _ _ hα hβ hsup)

end Papers.arxiv_2303_16713
