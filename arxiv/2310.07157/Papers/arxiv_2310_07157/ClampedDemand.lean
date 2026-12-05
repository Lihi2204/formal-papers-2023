module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "Operating-Envelopes-Aware Decentralized Welfare Maximization for
   Energy Communities", arXiv:2310.07157 (v1), https://arxiv.org/abs/2310.07157, DOI:
   https://doi.org/10.1109/Allerton58177.2023.10313459. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Clamped Demand Response and Shadow-Price Existence

This module formalizes the box-clamped device demand response and shadow-price existence
lemmas used in the optimal scheduling characterizations of the operating-envelopes-aware
dynamic net energy metering (D-NEM) paper (`arXiv:2310.07157v1`), building on
`PaperLib.Optimization.SeparableTariff.Basic`.

## Main declarations

- `Papers.«arxiv-2310.07157».clampedDemand`: scalar box clamping via `SeparableTariff.clampBox`.
- `Papers.«arxiv-2310.07157».aggClampedDemand`: aggregate box-clamped device consumption.
- `Papers.«arxiv-2310.07157».exists_shadowPrice`: Intermediate Value Theorem existence of a
  shadow price achieving any feasible target total consumption.
- `Papers.«arxiv-2310.07157».shadowPrice`: canonical choice of shadow price via `Classical.choose`.
- `Papers.«arxiv-2310.07157».clampedDemand_variational`: first-order variational inequality for
  box-clamped inverse marginal utility.
- `Papers.«arxiv-2310.07157».twoThresholdDemand`: two-threshold prosumer consumption policy
  under uniform price and operating envelopes.
- `Papers.«arxiv-2310.07157».twoThresholdDemand_optimality`: global optimality of the
  two-threshold policy for concave differentiable additive utilities.

## Source correspondence

- `ECmodel.tex` (`eq:Conslimit`, `eq:Netconsi`, `eq:SurplusMemberOpt`, `eq:feasibilityAssum`).
- `MktMech.tex` (`lem:OptSchedule`, `eq:MemberThresholds`, `eq:MemberOptd`, `eq:MemberOptz`).
- `appendixAV2/MemberLemV2.tex` (`eq:ProofLem11`, `eq:ProofLem12`).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset Filter
open scoped Topology

namespace SeparableTariff

/-- Scalar box clamping onto `[a, b]`: `max a (min b x)`. -/
noncomputable def clampBox (a b x : ℝ) : ℝ :=
  max a (min b x)

lemma clampBox_apply (a b x : ℝ) : clampBox a b x = max a (min b x) := by rfl

lemma clampBox_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampBox a b x ∈ Icc a b := by
  rw [clampBox_apply]
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clampBox_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clampBox a b x = x := by
  rw [clampBox_apply, min_eq_right hx.2, max_eq_right hx.1]

lemma clampBox_eq_left {a b x : ℝ} (hx : x ≤ a) : clampBox a b x = a := by
  rw [clampBox_apply]
  exact max_eq_left ((min_le_right b x).trans hx)

lemma clampBox_eq_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) : clampBox a b x = b := by
  rw [clampBox_apply, min_eq_left hx, max_eq_right hab]

lemma continuous_clampBox_comp {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun p ↦ clampBox a b (f p)) :=
  continuous_const.max (continuous_const.min hf)

lemma le_add_deriv_mul_sub_of_concaveOn {s : Set ℝ} {U : ℝ → ℝ} {L x y : ℝ}
    (hconc : ConcaveOn ℝ s U) (hx : x ∈ s) (hderiv : HasDerivWithinAt U L s x) (hy : y ∈ s) :
    U y ≤ U x + L * (y - x) := by
  by_cases hyx : y = x
  · subst hyx; simp
  have hslope : Tendsto (slope U x) (𝓝[s \ {x}] x) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope).mp hderiv
  let g : ℝ → ℝ := fun t ↦ x + t * (y - x)
  have hg_cont : Continuous g := by
    dsimp [g]; fun_prop
  have hg_tendsto : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝[s \ {x}] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : g 0 = x := by simp [g]
      rw [← h0]
      exact (hg_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      refine ⟨?_, ?_⟩
      · have hconv : (1 - t) • x + t • y ∈ s :=
          hconc.1 hx hy (by linarith [ht.2]) ht.1.le (by ring)
        have heq : g t = (1 - t) • x + t • y := by
          simp only [g, smul_eq_mul]; ring
        rwa [heq]
      · simp only [mem_singleton_iff, g]
        intro h
        have hmul : t * (y - x) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with ht0 | hxy0
        · linarith [ht.1]
        · exact hyx (sub_eq_zero.mp hxy0)
  have hcomp : Tendsto (fun t ↦ slope U x (g t) * (y - x)) (𝓝[>] (0 : ℝ)) (𝓝 (L * (y - x))) :=
    (hslope.comp hg_tendsto).mul_const (y - x)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), U y - U x ≤ slope U x (g t) * (y - x) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have h1 := hconc.2 hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
    simp only [smul_eq_mul] at h1
    have hge : (1 - t) * U x + t * U y ≤ U (g t) := by
      have heq : g t = (1 - t) * x + t * y := by dsimp [g]; ring
      rwa [heq]
    have hgt : g t - x = t * (y - x) := by dsimp [g]; ring
    have hslope_eq : slope U x (g t) * (y - x) = (U (g t) - U x) / t := by
      rw [slope_def_field, hgt]
      field_simp [ht.1.ne', sub_ne_zero.mpr hyx]
    rw [hslope_eq, le_div_iff₀ ht.1]
    linarith
  have hle : U y - U x ≤ L * (y - x) := ge_of_tendsto hcomp hev
  linarith

lemma deriv_antitoneOn_of_concaveOn {s : Set ℝ} {U L : ℝ → ℝ}
    (hconc : ConcaveOn ℝ s U) (hderiv : ∀ x ∈ s, HasDerivWithinAt U (L x) s x) :
    AntitoneOn L s := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := le_add_deriv_mul_sub_of_concaveOn hconc hx (hderiv x hx) hy
  have h2 := le_add_deriv_mul_sub_of_concaveOn hconc hy (hderiv y hy) hx
  nlinarith

lemma antitone_sum_summand_eq_of_sum_eq {κ : Type*} [Fintype κ] {g : κ → ℝ → ℝ}
    (hg : ∀ j, Antitone (g j)) {x y : ℝ} (hsum : ∑ j, g j x = ∑ j, g j y) (k : κ) :
    g k x = g k y := by
  rcases le_total x y with hxy | hyx
  · have hle : ∀ j ∈ (Finset.univ : Finset κ), g j y ≤ g j x := fun j _ ↦ hg j hxy
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm k (Finset.mem_univ k)).symm
  · have hle : ∀ j ∈ (Finset.univ : Finset κ), g j x ≤ g j y := fun j _ ↦ hg j hyx
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum k (Finset.mem_univ k)

/-- Two-threshold volumetric tariff rate: `pHigh` for `z ≥ 0` and `pLow` for `z < 0`. -/
noncomputable def twoThresholdRate (pHigh pLow z : ℝ) : ℝ :=
  if 0 ≤ z then pHigh else pLow

lemma twoThresholdRate_apply (pHigh pLow z : ℝ) :
    twoThresholdRate pHigh pLow z = if 0 ≤ z then pHigh else pLow := by rfl

/-- Two-threshold tariff payment `twoThresholdRate pHigh pLow z * z`. -/
noncomputable def twoThresholdCost (pHigh pLow z : ℝ) : ℝ :=
  twoThresholdRate pHigh pLow z * z

lemma twoThresholdCost_apply (pHigh pLow z : ℝ) :
    twoThresholdCost pHigh pLow z = twoThresholdRate pHigh pLow z * z := by rfl

lemma twoThresholdCost_eq_max {pHigh pLow : ℝ} (h : pLow ≤ pHigh) (z : ℝ) :
    twoThresholdCost pHigh pLow z = max (pHigh * z) (pLow * z) := by
  rw [twoThresholdCost_apply, twoThresholdRate_apply]
  split_ifs with hz
  · exact (max_eq_left (mul_le_mul_of_nonneg_right h hz)).symm
  · have hneg : z ≤ 0 := (not_le.mp hz).le
    exact (max_eq_right (mul_le_mul_of_nonpos_right h hneg)).symm

lemma convexOn_twoThresholdCost {pHigh pLow : ℝ} (h : pLow ≤ pHigh) :
    ConvexOn ℝ Set.univ (twoThresholdCost pHigh pLow) := by
  have heq : twoThresholdCost pHigh pLow = fun z ↦ max (pHigh * z) (pLow * z) :=
    funext (twoThresholdCost_eq_max h)
  rw [heq]
  have h1 : ConvexOn ℝ Set.univ (fun z : ℝ ↦ pHigh * z) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have h2 : ConvexOn ℝ Set.univ (fun z : ℝ ↦ pLow * z) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  exact h1.sup h2

lemma continuous_twoThresholdCost (pHigh pLow : ℝ) :
    Continuous (twoThresholdCost pHigh pLow) := by
  have heq : twoThresholdCost pHigh pLow = fun z ↦ pHigh * max z 0 + pLow * min z 0 := by
    ext z
    rw [twoThresholdCost_apply, twoThresholdRate_apply]
    split_ifs with hz
    · rw [max_eq_left hz, min_eq_right hz]; ring
    · have hneg : z ≤ 0 := (not_le.mp hz).le
      rw [max_eq_right hneg, min_eq_left hneg]; ring
  rw [heq]
  exact (continuous_const.mul (continuous_id.max continuous_const)).add
    (continuous_const.mul (continuous_id.min continuous_const))

lemma mul_sub_le_twoThresholdCost_sub {pHigh pLow z₀ μ : ℝ}
    (h : pLow ≤ pHigh)
    (hpos : 0 < z₀ → μ = pHigh)
    (hzero : z₀ = 0 → μ ∈ Icc pLow pHigh)
    (hneg : z₀ < 0 → μ = pLow)
    (z : ℝ) :
    μ * (z - z₀) ≤ twoThresholdCost pHigh pLow z - twoThresholdCost pHigh pLow z₀ := by
  rw [twoThresholdCost_eq_max h z, twoThresholdCost_eq_max h z₀]
  rcases lt_trichotomy z₀ 0 with hz0 | rfl | hz0
  · rw [hneg hz0, max_eq_right (mul_le_mul_of_nonpos_right h hz0.le)]
    have := le_max_right (pHigh * z) (pLow * z)
    linarith
  · have hμ := hzero rfl
    simp only [sub_zero, mul_zero, max_self]
    rcases le_total 0 z with hz | hz
    · exact (mul_le_mul_of_nonneg_right hμ.2 hz).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonpos_right hμ.1 hz).trans (le_max_right _ _)
  · rw [hpos hz0, max_eq_left (mul_le_mul_of_nonneg_right h hz0.le)]
    have := le_max_left (pHigh * z) (pLow * z)
    linarith

end SeparableTariff

/-- Box-clamped scalar demand `max dMin (min (f p) dMax)` at price `p`, implemented via
`SeparableTariff.clampBox`. -/
noncomputable def clampedDemand (dMin dMax : ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  SeparableTariff.clampBox dMin dMax (f p)

lemma clampedDemand_eq_clampBox (dMin dMax : ℝ) (f : ℝ → ℝ) (p : ℝ) :
    clampedDemand dMin dMax f p = SeparableTariff.clampBox dMin dMax (f p) := by rfl

lemma clampedDemand_def (dMin dMax : ℝ) (f : ℝ → ℝ) (p : ℝ) :
    clampedDemand dMin dMax f p = max dMin (min (f p) dMax) := by
  rw [clampedDemand_eq_clampBox, SeparableTariff.clampBox_apply, min_comm]

lemma clampedDemand_mem_Icc {dMin dMax : ℝ} (hd : dMin ≤ dMax) (f : ℝ → ℝ) (p : ℝ) :
    clampedDemand dMin dMax f p ∈ Icc dMin dMax :=
  SeparableTariff.clampBox_mem_Icc hd (f p)

lemma clampedDemand_eq_of_mem_Icc {dMin dMax : ℝ} (f : ℝ → ℝ) {p : ℝ}
    (hp : f p ∈ Icc dMin dMax) :
    clampedDemand dMin dMax f p = f p :=
  SeparableTariff.clampBox_eq_self hp

lemma clampedDemand_eq_dMin {dMin dMax : ℝ} (f : ℝ → ℝ) {p : ℝ}
    (hp : f p ≤ dMin) :
    clampedDemand dMin dMax f p = dMin :=
  SeparableTariff.clampBox_eq_left hp

lemma clampedDemand_eq_dMax {dMin dMax : ℝ} (hd : dMin ≤ dMax) (f : ℝ → ℝ) {p : ℝ}
    (hp : dMax ≤ f p) :
    clampedDemand dMin dMax f p = dMax :=
  SeparableTariff.clampBox_eq_right hd hp

lemma clampedDemand_antitone {dMin dMax : ℝ} {f : ℝ → ℝ} (hf : Antitone f) :
    Antitone (clampedDemand dMin dMax f) := by
  intro p q hpq
  rw [clampedDemand_def, clampedDemand_def]
  exact max_le_max_left dMin (min_le_min_right dMax (hf hpq))

lemma clampedDemand_continuous {dMin dMax : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (clampedDemand dMin dMax f) :=
  SeparableTariff.continuous_clampBox_comp hf

/-- Aggregate box-clamped demand across a finite device set `κ`. -/
noncomputable def aggClampedDemand {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑ k : κ, clampedDemand (dMin k) (dMax k) (f k) p

lemma aggClampedDemand_def {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (p : ℝ) :
    aggClampedDemand dMin dMax f p = ∑ k : κ, clampedDemand (dMin k) (dMax k) (f k) p := by rfl

lemma aggClampedDemand_mem_Icc {κ : Type*} [Fintype κ] {dMin dMax : κ → ℝ}
    (hd : ∀ k, dMin k ≤ dMax k) (f : κ → ℝ → ℝ) (p : ℝ) :
    aggClampedDemand dMin dMax f p ∈ Icc (∑ k, dMin k) (∑ k, dMax k) :=
  ⟨Finset.sum_le_sum fun k _ ↦ (clampedDemand_mem_Icc (hd k) (f k) p).1,
   Finset.sum_le_sum fun k _ ↦ (clampedDemand_mem_Icc (hd k) (f k) p).2⟩

lemma aggClampedDemand_antitone {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    {f : κ → ℝ → ℝ} (hf : ∀ k, Antitone (f k)) :
    Antitone (aggClampedDemand dMin dMax f) := by
  intro p q hpq
  exact Finset.sum_le_sum fun k _ ↦ clampedDemand_antitone (hf k) hpq

lemma aggClampedDemand_continuous {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    {f : κ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) :
    Continuous (aggClampedDemand dMin dMax f) := by
  classical
  rw [show aggClampedDemand dMin dMax f =
      fun p ↦ ∑ k : κ, clampedDemand (dMin k) (dMax k) (f k) p from
    funext (aggClampedDemand_def dMin dMax f)]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (clampedDemand_continuous (hf a)).add ih

/-- Existence of a shadow price `μ ∈ [pLo, pHi]` achieving any target aggregate demand `T`
lying between `aggClampedDemand dMin dMax f pHi` and `aggClampedDemand dMin dMax f pLo`. -/
theorem exists_shadowPrice {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    {f : κ → ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    {pLo pHi T : ℝ} (hp : pLo ≤ pHi)
    (hT_lo : aggClampedDemand dMin dMax f pHi ≤ T)
    (hT_hi : T ≤ aggClampedDemand dMin dMax f pLo) :
    ∃ μ ∈ Icc pLo pHi, aggClampedDemand dMin dMax f μ = T :=
  intermediate_value_Icc' hp (aggClampedDemand_continuous dMin dMax hf).continuousOn ⟨hT_lo, hT_hi⟩

/-- Canonical choice of shadow price in `[pLo, pHi]` achieving target aggregate demand `T`. -/
noncomputable def shadowPrice {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pLo pHi T : ℝ) : ℝ := by
  classical
  exact if h : ∃ μ ∈ Icc pLo pHi, aggClampedDemand dMin dMax f μ = T then
    Classical.choose h
  else
    pLo

lemma shadowPrice_spec {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    {f : κ → ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    {pLo pHi T : ℝ} (hp : pLo ≤ pHi)
    (hT_lo : aggClampedDemand dMin dMax f pHi ≤ T)
    (hT_hi : T ≤ aggClampedDemand dMin dMax f pLo) :
    shadowPrice dMin dMax f pLo pHi T ∈ Icc pLo pHi ∧
      aggClampedDemand dMin dMax f (shadowPrice dMin dMax f pLo pHi T) = T := by
  classical
  have hex := exists_shadowPrice dMin dMax hf hp hT_lo hT_hi
  rw [shadowPrice, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Inverse marginal utility condition on `[dMin, dMax]`: `f` inverts the marginal utility `L`
on the interior `(dMin, dMax)` and respects the boundary slopes at `dMin` and `dMax`. -/
def IsInverseMarginalOn (dMin dMax : ℝ) (L f : ℝ → ℝ) : Prop :=
  ∀ p : ℝ,
    (f p ∈ Ioo dMin dMax → L (f p) = p) ∧
    (f p ≤ dMin → L dMin ≤ p) ∧
    (dMax ≤ f p → p ≤ L dMax)

lemma isInverseMarginalOn_iff (dMin dMax : ℝ) (L f : ℝ → ℝ) :
    IsInverseMarginalOn dMin dMax L f ↔
      ∀ p : ℝ,
        (f p ∈ Ioo dMin dMax → L (f p) = p) ∧
        (f p ≤ dMin → L dMin ≤ p) ∧
        (dMax ≤ f p → p ≤ L dMax) := by
  rfl

/-- First-order variational inequality for `d* = clampedDemand dMin dMax f p`:
`(L d* - p) * (d - d*) ≤ 0` for every `d ∈ [dMin, dMax]`. -/
theorem clampedDemand_variational {dMin dMax : ℝ} (hd : dMin ≤ dMax)
    {L f : ℝ → ℝ} (hinv : IsInverseMarginalOn dMin dMax L f) (p : ℝ)
    {d : ℝ} (hd_mem : d ∈ Icc dMin dMax) :
    (L (clampedDemand dMin dMax f p) - p) * (d - clampedDemand dMin dMax f p) ≤ 0 := by
  rcases hinv p with ⟨h_int, h_lo, h_hi⟩
  by_cases h1 : f p ≤ dMin
  · rw [clampedDemand_eq_dMin f h1]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h_lo h1)) (sub_nonneg.mpr hd_mem.1)
  · push Not at h1
    by_cases h2 : dMax ≤ f p
    · rw [clampedDemand_eq_dMax hd f h2]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h_hi h2)) (sub_nonpos.mpr hd_mem.2)
    · push Not at h2
      have hmem : f p ∈ Icc dMin dMax := ⟨h1.le, h2.le⟩
      rw [clampedDemand_eq_of_mem_Icc f hmem, h_int ⟨h1, h2⟩]
      simp

/-- Concave differentiable single-device surplus inequality: if `U` is concave on `[dMin, dMax]`
with derivative `L` and `f` satisfies `IsInverseMarginalOn`, then `clampedDemand dMin dMax f p`
satisfies `U d - U d* ≤ p * (d - d*)` for all `d ∈ [dMin, dMax]`. -/
theorem concave_clampedDemand_bound {dMin dMax : ℝ} (hd : dMin ≤ dMax)
    {U L f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc dMin dMax) U)
    (hderiv : ∀ x ∈ Icc dMin dMax, HasDerivAt U (L x) x)
    (hinv : IsInverseMarginalOn dMin dMax L f)
    (p : ℝ) {d : ℝ} (hd_mem : d ∈ Icc dMin dMax) :
    U d - U (clampedDemand dMin dMax f p) ≤ p * (d - clampedDemand dMin dMax f p) := by
  set dStar := clampedDemand dMin dMax f p
  have hdStar_mem : dStar ∈ Icc dMin dMax := clampedDemand_mem_Icc hd f p
  have h1 : U d ≤ U dStar + L dStar * (d - dStar) :=
    SeparableTariff.le_add_deriv_mul_sub_of_concaveOn
      hconc hdStar_mem (hderiv dStar hdStar_mem).hasDerivWithinAt hd_mem
  have h2 := clampedDemand_variational hd hinv p hd_mem
  linarith

/-- Lower generation threshold `θ₁ = aggClampedDemand dMin dMax f p - zMax` for a prosumer
facing uniform price `p` and import operating envelope `zMax`. -/
noncomputable def memberTheta1 {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (p zMax : ℝ) : ℝ :=
  aggClampedDemand dMin dMax f p - zMax

lemma memberTheta1_def {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (p zMax : ℝ) :
    memberTheta1 dMin dMax f p zMax = aggClampedDemand dMin dMax f p - zMax := by rfl

/-- Upper generation threshold `θ₂ = aggClampedDemand dMin dMax f p - zMin` for a prosumer
facing uniform price `p` and export operating envelope `zMin`. -/
noncomputable def memberTheta2 {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (p zMin : ℝ) : ℝ :=
  aggClampedDemand dMin dMax f p - zMin

lemma memberTheta2_def {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (p zMin : ℝ) :
    memberTheta2 dMin dMax f p zMin = aggClampedDemand dMin dMax f p - zMin := by rfl

lemma memberTheta1_le_memberTheta2 {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (p : ℝ) {zMin zMax : ℝ} (hz : zMin ≤ zMax) :
    memberTheta1 dMin dMax f p zMax ≤ memberTheta2 dMin dMax f p zMin := by
  rw [memberTheta1_def, memberTheta2_def]
  linarith

/-- Two-threshold optimal device consumption policy under uniform price `p`, operating envelopes
`[zMin, zMax]`, and saturation price bounds `pMin ≤ p ≤ pMax` where `aggClampedDemand` reaches
`∑ dMax` at `pMin` and `∑ dMin` at `pMax`. -/
noncomputable def twoThresholdDemand {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pMin pMax p zMin zMax b : ℝ) (k : κ) : ℝ :=
  if b < memberTheta1 dMin dMax f p zMax then
    clampedDemand (dMin k) (dMax k) (f k)
      (shadowPrice dMin dMax f p pMax (zMax + b))
  else if b ≤ memberTheta2 dMin dMax f p zMin then
    clampedDemand (dMin k) (dMax k) (f k) p
  else
    clampedDemand (dMin k) (dMax k) (f k)
      (shadowPrice dMin dMax f pMin p (zMin + b))

/-- Effective shadow price `μ*(b)` induced by the two-threshold policy. -/
noncomputable def twoThresholdPrice {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pMin pMax p zMin zMax b : ℝ) : ℝ :=
  if b < memberTheta1 dMin dMax f p zMax then
    shadowPrice dMin dMax f p pMax (zMax + b)
  else if b ≤ memberTheta2 dMin dMax f p zMin then
    p
  else
    shadowPrice dMin dMax f pMin p (zMin + b)

lemma twoThresholdDemand_eq_clamped {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pMin pMax p zMin zMax b : ℝ) (k : κ) :
    twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k =
      clampedDemand (dMin k) (dMax k) (f k)
        (twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b) := by
  rw [twoThresholdDemand, twoThresholdPrice]
  split_ifs <;> rfl

lemma twoThresholdPrice_lt {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pMin pMax p zMin zMax b : ℝ)
    (hb : b < memberTheta1 dMin dMax f p zMax) :
    twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b =
      shadowPrice dMin dMax f p pMax (zMax + b) := by
  rw [twoThresholdPrice, ite_eq_left hb]

lemma twoThresholdPrice_mem_Icc {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pMin pMax p zMin zMax b : ℝ)
    (hb : b ∈ Icc (memberTheta1 dMin dMax f p zMax) (memberTheta2 dMin dMax f p zMin)) :
    twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b = p := by
  rw [twoThresholdPrice, ite_eq_right (not_lt.mpr hb.1), ite_eq_left hb.2]

lemma twoThresholdPrice_gt {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pMin pMax p zMin zMax b : ℝ)
    (hb : memberTheta2 dMin dMax f p zMin < b) (hz : zMin ≤ zMax) :
    twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b =
      shadowPrice dMin dMax f pMin p (zMin + b) := by
  have h1 : ¬ b < memberTheta1 dMin dMax f p zMax :=
    not_lt.mpr ((memberTheta1_le_memberTheta2 dMin dMax f p hz).trans hb.le)
  rw [twoThresholdPrice, ite_eq_right h1, ite_eq_right (not_le.mpr hb)]

/-- Feasibility and aggregate consumption characterization of `twoThresholdDemand`:
- if `b < θ₁`, total consumption equals `zMax + b` and `μ* ∈ [p, pMax]`;
- if `θ₁ ≤ b ≤ θ₂`, total consumption equals `aggClampedDemand dMin dMax f p`
  which lies in `[zMin + b, zMax + b]`;
- if `b > θ₂`, total consumption equals `zMin + b` and `μ* ∈ [pMin, p]`. -/
theorem twoThresholdDemand_feasible_and_sum {κ : Type*} [Fintype κ]
    {dMin dMax : κ → ℝ} (hd : ∀ k, dMin k ≤ dMax k)
    {f : κ → ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    {pMin pMax p zMin zMax b : ℝ}
    (hpMin : pMin ≤ p) (hpMax : p ≤ pMax)
    (hz : zMin ≤ zMax)
    (hfeas_hi : ∑ k, dMin k - b ≤ zMax)
    (hfeas_lo : zMin ≤ ∑ k, dMax k - b)
    (hsat_hi : aggClampedDemand dMin dMax f pMax ≤ ∑ k, dMin k)
    (hsat_lo : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin) :
    (∀ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k ∈ Icc (dMin k) (dMax k)) ∧
    ((∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k) - b) ∈ Icc zMin zMax ∧
    (twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b - p) *
      ((∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k) - (zMax + b)) ≥ 0 ∧
    (twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b - p) *
      ((∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k) - (zMin + b)) ≥ 0 ∧
    (b < memberTheta1 dMin dMax f p zMax →
      twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b ∈ Icc p pMax ∧
        ∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k = zMax + b) ∧
    (b ∈ Icc (memberTheta1 dMin dMax f p zMax) (memberTheta2 dMin dMax f p zMin) →
      twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b = p ∧
        ∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k =
          aggClampedDemand dMin dMax f p) ∧
    (memberTheta2 dMin dMax f p zMin < b →
      twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b ∈ Icc pMin p ∧
        ∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k = zMin + b) := by
  have hd_box : ∀ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k ∈
      Icc (dMin k) (dMax k) := fun k ↦ by
    rw [twoThresholdDemand_eq_clamped]
    exact clampedDemand_mem_Icc (hd k) (f k) _
  have hsum_eq : ∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k =
      aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b) := by
    simp only [twoThresholdDemand_eq_clamped, aggClampedDemand]
  by_cases hb1 : b < memberTheta1 dMin dMax f p zMax
  · have hμ_def := twoThresholdPrice_lt dMin dMax f pMin pMax p zMin zMax b hb1
    have hT_lo : aggClampedDemand dMin dMax f pMax ≤ zMax + b :=
      hsat_hi.trans (by linarith)
    have hT_hi : zMax + b ≤ aggClampedDemand dMin dMax f p := by
      rw [memberTheta1_def] at hb1
      linarith
    have hspec := shadowPrice_spec dMin dMax hf hpMax hT_lo hT_hi
    rw [← hμ_def] at hspec
    rw [hsum_eq, hspec.2]
    refine ⟨hd_box, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · exact mul_nonneg (sub_nonneg.mpr hspec.1.1) (by linarith)
    · exact fun _ ↦ ⟨hspec.1, rfl⟩
    · intro hmem; linarith [hmem.1]
    · intro hgt; have := memberTheta1_le_memberTheta2 dMin dMax f p hz; linarith
  · push Not at hb1
    by_cases hb2 : b ≤ memberTheta2 dMin dMax f p zMin
    · have hμ_def := twoThresholdPrice_mem_Icc dMin dMax f pMin pMax p zMin zMax b ⟨hb1, hb2⟩
      rw [hsum_eq, hμ_def]
      have hth1 : aggClampedDemand dMin dMax f p - zMax ≤ b := hb1
      have hth2 : b ≤ aggClampedDemand dMin dMax f p - zMin := hb2
      refine ⟨hd_box, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro hlt; linarith [show b < aggClampedDemand dMin dMax f p - zMax from hlt]
      · exact fun _ ↦ ⟨rfl, rfl⟩
      · intro hgt; linarith [show aggClampedDemand dMin dMax f p - zMin < b from hgt]
    · push Not at hb2
      have hμ_def := twoThresholdPrice_gt dMin dMax f pMin pMax p zMin zMax b hb2 hz
      have hT_lo : aggClampedDemand dMin dMax f p ≤ zMin + b := by
        rw [memberTheta2_def] at hb2
        linarith
      have hT_hi : zMin + b ≤ aggClampedDemand dMin dMax f pMin :=
        (by linarith : zMin + b ≤ ∑ k, dMax k).trans hsat_lo
      have hspec := shadowPrice_spec dMin dMax hf hpMin hT_lo hT_hi
      rw [← hμ_def] at hspec
      rw [hsum_eq, hspec.2]
      refine ⟨hd_box, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr hspec.1.2) (by linarith)
      · simp
      · intro hlt
        have hth := memberTheta1_le_memberTheta2 dMin dMax f p hz
        exact absurd hlt (not_lt.mpr (hth.trans hb2.le))
      · intro hmem; linarith [hmem.2]
      · exact fun _ ↦ ⟨hspec.1, rfl⟩

/-- Global optimality of `twoThresholdDemand` for maximizing `∑ k, U k (d k) - p * (∑ k, d k - b)`
over all feasible schedules `d k ∈ [dMin k, dMax k]` with `∑ k, d k - b ∈ [zMin, zMax]`. -/
theorem twoThresholdDemand_optimality {κ : Type*} [Fintype κ]
    {dMin dMax : κ → ℝ} (hd : ∀ k, dMin k ≤ dMax k)
    {U L f : κ → ℝ → ℝ}
    (hf_cont : ∀ k, Continuous (f k))
    (hconc : ∀ k, ConcaveOn ℝ (Icc (dMin k) (dMax k)) (U k))
    (hderiv : ∀ k, ∀ x ∈ Icc (dMin k) (dMax k), HasDerivAt (U k) (L k x) x)
    (hinv : ∀ k, IsInverseMarginalOn (dMin k) (dMax k) (L k) (f k))
    {pMin pMax p zMin zMax b : ℝ}
    (hpMin : pMin ≤ p) (hpMax : p ≤ pMax)
    (hz : zMin ≤ zMax)
    (hfeas_hi : ∑ k, dMin k - b ≤ zMax)
    (hfeas_lo : zMin ≤ ∑ k, dMax k - b)
    (hsat_hi : aggClampedDemand dMin dMax f pMax ≤ ∑ k, dMin k)
    (hsat_lo : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin)
    {d : κ → ℝ}
    (hd_box : ∀ k, d k ∈ Icc (dMin k) (dMax k))
    (hd_oe : (∑ k, d k - b) ∈ Icc zMin zMax) :
    ∑ k, U k (d k) - p * (∑ k, d k - b) ≤
      ∑ k, U k (twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k) -
        p * ((∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k) - b) := by
  set dStar := twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b
  set μStar := twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b
  have hfeas := twoThresholdDemand_feasible_and_sum hd hf_cont hpMin hpMax hz
    hfeas_hi hfeas_lo hsat_hi hsat_lo
  have hsum_bound : ∑ k, U k (d k) - ∑ k, U k (dStar k) ≤
      μStar * (∑ k, d k - ∑ k, dStar k) := by
    calc ∑ k, U k (d k) - ∑ k, U k (dStar k)
        = ∑ k, (U k (d k) - U k (dStar k)) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ k, μStar * (d k - dStar k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [dStar]
          rw [twoThresholdDemand_eq_clamped]
          exact concave_clampedDemand_bound (hd k) (hconc k) (hderiv k) (hinv k) μStar (hd_box k)
      _ = μStar * (∑ k, d k - ∑ k, dStar k) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hcomp : (μStar - p) * (∑ k, d k - ∑ k, dStar k) ≤ 0 := by
    by_cases hμ : p ≤ μStar
    · have h1 : (μStar - p) * ((∑ k, dStar k) - (zMax + b)) ≥ 0 := hfeas.2.2.1
      by_cases heq : μStar = p
      · simp [heq]
      · have hpos : 0 < μStar - p := sub_pos.mpr (lt_of_le_of_ne hμ (Ne.symm heq))
        have hge : zMax + b ≤ ∑ k, dStar k := sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hpos)
        have hd_hi : ∑ k, d k ≤ zMax + b := sub_le_iff_le_add.mp hd_oe.2
        have hsum_le : ∑ k, d k ≤ ∑ k, dStar k := le_trans hd_hi hge
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hsum_le)
    · push Not at hμ
      have h2 : (μStar - p) * ((∑ k, dStar k) - (zMin + b)) ≥ 0 := hfeas.2.2.2.1
      have hneg : μStar - p < 0 := sub_neg.mpr hμ
      have hle : (∑ k, dStar k) - (zMin + b) ≤ 0 := by nlinarith
      have hd_lo : zMin + b ≤ ∑ k, d k := le_sub_iff_add_le.mp hd_oe.1
      have hsum_ge : ∑ k, dStar k ≤ ∑ k, d k := (sub_nonpos.mp hle).trans hd_lo
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hsum_ge)
  linarith

/-- Uniqueness of the clamped device consumption vector for any given aggregate sum, via
`SeparableTariff.antitone_sum_summand_eq_of_sum_eq`. -/
lemma clampedDemand_eq_of_aggClampedDemand_eq {κ : Type*} [Fintype κ]
    (dMin dMax : κ → ℝ) {f : κ → ℝ → ℝ} (hf : ∀ k, Antitone (f k)) {μ₁ μ₂ : ℝ}
    (hsum : aggClampedDemand dMin dMax f μ₁ = aggClampedDemand dMin dMax f μ₂) (k : κ) :
    clampedDemand (dMin k) (dMax k) (f k) μ₁ =
      clampedDemand (dMin k) (dMax k) (f k) μ₂ :=
  SeparableTariff.antitone_sum_summand_eq_of_sum_eq
    (fun j ↦ clampedDemand_antitone (hf j)) hsum k

/-- Componentwise monotonicity of `clampedDemand` from aggregate sum ordering when every inverse
marginal utility `f k` is antitone (without requiring strict monotonicity). -/
lemma clampedDemand_le_of_aggClampedDemand_le {κ : Type*} [Fintype κ]
    (dMin dMax : κ → ℝ) {f : κ → ℝ → ℝ} (hf : ∀ k, Antitone (f k)) {μ₁ μ₂ : ℝ}
    (hsum : aggClampedDemand dMin dMax f μ₁ ≤ aggClampedDemand dMin dMax f μ₂) (k : κ) :
    clampedDemand (dMin k) (dMax k) (f k) μ₁ ≤
      clampedDemand (dMin k) (dMax k) (f k) μ₂ := by
  by_cases hμ : μ₁ ≤ μ₂
  · have heq : aggClampedDemand dMin dMax f μ₁ = aggClampedDemand dMin dMax f μ₂ :=
      le_antisymm hsum (aggClampedDemand_antitone dMin dMax hf hμ)
    exact le_of_eq (clampedDemand_eq_of_aggClampedDemand_eq dMin dMax hf heq k)
  · push Not at hμ
    exact clampedDemand_antitone (hf k) hμ.le

lemma twoThresholdDemand_sum_eq_agg {κ : Type*} [Fintype κ] (dMin dMax : κ → ℝ)
    (f : κ → ℝ → ℝ) (pMin pMax p zMin zMax b : ℝ) :
    ∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k =
      aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b) := by
  simp only [twoThresholdDemand_eq_clamped, aggClampedDemand]

/-- Aggregate consumption under `twoThresholdDemand` equals the operating-envelope clamping
`max (zMin + b) (min (aggClampedDemand dMin dMax f p) (zMax + b))`. -/
lemma twoThresholdDemand_sum_eq_clamp {κ : Type*} [Fintype κ]
    {dMin dMax : κ → ℝ} (hd : ∀ k, dMin k ≤ dMax k)
    {f : κ → ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    {pMin pMax p zMin zMax b : ℝ}
    (hpMin : pMin ≤ p) (hpMax : p ≤ pMax)
    (hz : zMin ≤ zMax)
    (hfeas_hi : ∑ k, dMin k - b ≤ zMax)
    (hfeas_lo : zMin ≤ ∑ k, dMax k - b)
    (hsat_hi : aggClampedDemand dMin dMax f pMax ≤ ∑ k, dMin k)
    (hsat_lo : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin) :
    ∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b k =
      max (zMin + b) (min (aggClampedDemand dMin dMax f p) (zMax + b)) := by
  have hfeas := twoThresholdDemand_feasible_and_sum hd hf hpMin hpMax hz
    hfeas_hi hfeas_lo hsat_hi hsat_lo
  by_cases hb1 : b < memberTheta1 dMin dMax f p zMax
  · rw [(hfeas.2.2.2.2.1 hb1).2]
    have hle : zMax + b ≤ aggClampedDemand dMin dMax f p := by
      rw [memberTheta1_def] at hb1
      linarith
    rw [min_eq_right hle, max_eq_right (by linarith : zMin + b ≤ zMax + b)]
  · push Not at hb1
    by_cases hb2 : b ≤ memberTheta2 dMin dMax f p zMin
    · rw [(hfeas.2.2.2.2.2.1 ⟨hb1, hb2⟩).2]
      have hlo : zMin + b ≤ aggClampedDemand dMin dMax f p := by
        rw [memberTheta2_def] at hb2
        linarith
      have hhi : aggClampedDemand dMin dMax f p ≤ zMax + b := by
        rw [memberTheta1_def] at hb1
        linarith
      rw [min_eq_left hhi, max_eq_right hlo]
    · push Not at hb2
      rw [(hfeas.2.2.2.2.2.2 hb2).2]
      have hlo : aggClampedDemand dMin dMax f p ≤ zMin + b := by
        rw [memberTheta2_def] at hb2
        linarith
      have hhi : aggClampedDemand dMin dMax f p ≤ zMax + b := hlo.trans (by linarith)
      rw [min_eq_left hhi, max_eq_left hlo]

/-- Componentwise monotonicity of `twoThresholdDemand` in renewable generation `b`. -/
lemma twoThresholdDemand_mono_b {κ : Type*} [Fintype κ]
    {dMin dMax : κ → ℝ} (hd : ∀ k, dMin k ≤ dMax k)
    {f : κ → ℝ → ℝ} (hf_cont : ∀ k, Continuous (f k)) (hf_anti : ∀ k, Antitone (f k))
    {pMin pMax p zMin zMax b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (hpMin : pMin ≤ p) (hpMax : p ≤ pMax) (hz : zMin ≤ zMax)
    (hfeas_hi₁ : ∑ k, dMin k - b₁ ≤ zMax) (hfeas_lo₁ : zMin ≤ ∑ k, dMax k - b₁)
    (hfeas_hi₂ : ∑ k, dMin k - b₂ ≤ zMax) (hfeas_lo₂ : zMin ≤ ∑ k, dMax k - b₂)
    (hsat_hi : aggClampedDemand dMin dMax f pMax ≤ ∑ k, dMin k)
    (hsat_lo : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin) (k : κ) :
    twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b₁ k ≤
      twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b₂ k := by
  have hs₁ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin hpMax hz
    hfeas_hi₁ hfeas_lo₁ hsat_hi hsat_lo
  have hs₂ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin hpMax hz
    hfeas_hi₂ hfeas_lo₂ hsat_hi hsat_lo
  have hsum :
      aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b₁) ≤
        aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin pMax p zMin zMax b₂) := by
    rw [← twoThresholdDemand_sum_eq_agg, ← twoThresholdDemand_sum_eq_agg, hs₁, hs₂]
    exact max_le_max (by linarith) (min_le_min le_rfl (by linarith))
  rw [twoThresholdDemand_eq_clamped, twoThresholdDemand_eq_clamped]
  exact clampedDemand_le_of_aggClampedDemand_le dMin dMax hf_anti hsum k

/-- Componentwise antitonicity of `twoThresholdDemand` in uniform price `p`. -/
lemma twoThresholdDemand_antitone_p {κ : Type*} [Fintype κ]
    {dMin dMax : κ → ℝ} (hd : ∀ k, dMin k ≤ dMax k)
    {f : κ → ℝ → ℝ} (hf_cont : ∀ k, Continuous (f k)) (hf_anti : ∀ k, Antitone (f k))
    {pMin pMax p₁ p₂ zMin zMax b : ℝ} (hp : p₁ ≤ p₂)
    (hpMin₁ : pMin ≤ p₁) (hpMax₁ : p₁ ≤ pMax)
    (hpMin₂ : pMin ≤ p₂) (hpMax₂ : p₂ ≤ pMax) (hz : zMin ≤ zMax)
    (hfeas_hi : ∑ k, dMin k - b ≤ zMax) (hfeas_lo : zMin ≤ ∑ k, dMax k - b)
    (hsat_hi : aggClampedDemand dMin dMax f pMax ≤ ∑ k, dMin k)
    (hsat_lo : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin) (k : κ) :
    twoThresholdDemand dMin dMax f pMin pMax p₂ zMin zMax b k ≤
      twoThresholdDemand dMin dMax f pMin pMax p₁ zMin zMax b k := by
  have hs₁ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin₁ hpMax₁ hz
    hfeas_hi hfeas_lo hsat_hi hsat_lo
  have hs₂ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin₂ hpMax₂ hz
    hfeas_hi hfeas_lo hsat_hi hsat_lo
  have hagg : aggClampedDemand dMin dMax f p₂ ≤ aggClampedDemand dMin dMax f p₁ :=
    aggClampedDemand_antitone dMin dMax hf_anti hp
  have hsum :
      aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin pMax p₂ zMin zMax b) ≤
        aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin pMax p₁ zMin zMax b) := by
    rw [← twoThresholdDemand_sum_eq_agg, ← twoThresholdDemand_sum_eq_agg, hs₁, hs₂]
    exact max_le_max le_rfl (min_le_min hagg le_rfl)
  rw [twoThresholdDemand_eq_clamped, twoThresholdDemand_eq_clamped]
  exact clampedDemand_le_of_aggClampedDemand_le dMin dMax hf_anti hsum k

/-- Antitonicity of induced net consumption `(∑ k, twoThresholdDemand ... b k) - b` in
renewable generation `b`. -/
lemma twoThresholdNet_antitone_b {κ : Type*} [Fintype κ]
    {dMin dMax : κ → ℝ} (hd : ∀ k, dMin k ≤ dMax k)
    {f : κ → ℝ → ℝ} (hf_cont : ∀ k, Continuous (f k))
    {pMin pMax p zMin zMax b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (hpMin : pMin ≤ p) (hpMax : p ≤ pMax) (hz : zMin ≤ zMax)
    (hfeas_hi₁ : ∑ k, dMin k - b₁ ≤ zMax) (hfeas_lo₁ : zMin ≤ ∑ k, dMax k - b₁)
    (hfeas_hi₂ : ∑ k, dMin k - b₂ ≤ zMax) (hfeas_lo₂ : zMin ≤ ∑ k, dMax k - b₂)
    (hsat_hi : aggClampedDemand dMin dMax f pMax ≤ ∑ k, dMin k)
    (hsat_lo : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin) :
    (∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b₂ k) - b₂ ≤
      (∑ k, twoThresholdDemand dMin dMax f pMin pMax p zMin zMax b₁ k) - b₁ := by
  have hs₁ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin hpMax hz
    hfeas_hi₁ hfeas_lo₁ hsat_hi hsat_lo
  have hs₂ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin hpMax hz
    hfeas_hi₂ hfeas_lo₂ hsat_hi hsat_lo
  rw [hs₁, hs₂]
  have h1 : max (zMin + b₁) (min (aggClampedDemand dMin dMax f p) (zMax + b₁)) - b₁ =
      max zMin (min (aggClampedDemand dMin dMax f p - b₁) zMax) := by
    rw [← max_sub_sub_right, ← min_sub_sub_right, add_sub_cancel_right, add_sub_cancel_right]
  have h2 : max (zMin + b₂) (min (aggClampedDemand dMin dMax f p) (zMax + b₂)) - b₂ =
      max zMin (min (aggClampedDemand dMin dMax f p - b₂) zMax) := by
    rw [← max_sub_sub_right, ← min_sub_sub_right, add_sub_cancel_right, add_sub_cancel_right]
  rw [h1, h2]
  exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)

/-- Invariance of `twoThresholdDemand` across any valid saturation bounds `pMin`, `pMax`. -/
lemma twoThresholdDemand_eq_of_sat {κ : Type*} [Fintype κ]
    {dMin dMax : κ → ℝ} (hd : ∀ k, dMin k ≤ dMax k)
    {f : κ → ℝ → ℝ} (hf_cont : ∀ k, Continuous (f k)) (hf_anti : ∀ k, Antitone (f k))
    {pMin₁ pMax₁ pMin₂ pMax₂ p zMin zMax b : ℝ}
    (hpMin₁ : pMin₁ ≤ p) (hpMax₁ : p ≤ pMax₁)
    (hpMin₂ : pMin₂ ≤ p) (hpMax₂ : p ≤ pMax₂) (hz : zMin ≤ zMax)
    (hfeas_hi : ∑ k, dMin k - b ≤ zMax) (hfeas_lo : zMin ≤ ∑ k, dMax k - b)
    (hsat_hi₁ : aggClampedDemand dMin dMax f pMax₁ ≤ ∑ k, dMin k)
    (hsat_lo₁ : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin₁)
    (hsat_hi₂ : aggClampedDemand dMin dMax f pMax₂ ≤ ∑ k, dMin k)
    (hsat_lo₂ : ∑ k, dMax k ≤ aggClampedDemand dMin dMax f pMin₂) (k : κ) :
    twoThresholdDemand dMin dMax f pMin₁ pMax₁ p zMin zMax b k =
      twoThresholdDemand dMin dMax f pMin₂ pMax₂ p zMin zMax b k := by
  have hs₁ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin₁ hpMax₁ hz
    hfeas_hi hfeas_lo hsat_hi₁ hsat_lo₁
  have hs₂ := twoThresholdDemand_sum_eq_clamp hd hf_cont hpMin₂ hpMax₂ hz
    hfeas_hi hfeas_lo hsat_hi₂ hsat_lo₂
  have hsum :
      aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin₁ pMax₁ p zMin zMax b) =
        aggClampedDemand dMin dMax f (twoThresholdPrice dMin dMax f pMin₂ pMax₂ p zMin zMax b) := by
    rw [← twoThresholdDemand_sum_eq_agg, ← twoThresholdDemand_sum_eq_agg, hs₁, hs₂]
  rw [twoThresholdDemand_eq_clamped, twoThresholdDemand_eq_clamped]
  exact clampedDemand_eq_of_aggClampedDemand_eq dMin dMax hf_anti hsum k

end Papers.arxiv_2310_07157
