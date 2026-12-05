module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MusielakSobolev.FractionalTranslation
public import PaperLib.Analysis.MusielakSobolev.MusielakCalculus
public import Papers.arxiv_2302_09073.Assumptions

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Preliminaries on Fractional Musielak--Sobolev Spaces

Auxiliary inequalities, Musielak--Orlicz and fractional Musielak--Sobolev Banach/reflexive
properties, Donaldson--Trudinger conjugate scaling, slow-growth auxiliary functions, weak
differentiability, and `(S_+)` convergence from Section 2 (plus Lemma A.1 in Section 7) of
Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`).

## Main declarations

* `rem1_diag_simonenko`, `rem1_complement_repaired`, `rem1_delta2`, `young_ineq`
* `lem1_1`, `lem1_2`, `lem1_3_repaired`, `lem1_4`, `lem1_5_repaired`, `lem3`, `lemhol`
* `lem55_repaired`, `rem2_banach_separable_reflexive`
* `lem2_1`, `lem2_2`, `lem2_3`, `lemAux`, `lemAux_uniform`
* `weak_diff_gagliardo`, `prop_s_plus_repaired_joint`, `prop_s_plus_repaired_of_strong`
* `joint_norm_properties`, `lempx_repaired`, `rempx`

## Source correspondence

Formalizes Section 2 (`main.tex:490-737`) and `Lemma \ref{lempx}` / `Remark \ref{rempx}`
(`main.tex:1244-1251`) on canonical `MeasureTheory` / `FractionalMusielakSobolev` carriers.

## Formalization Notes

* `Remark \ref{rem1}` and `Lemma \ref{lem1}(3),(5)` swap `\widetilde{g}^-` and `\widetilde{g}^+`
  and reuse `(g^-, g^+)` instead of `(\widetilde{g}^+, \widetilde{g}^-)` in `(5)`.
* `Lemma \ref{lem55}` requires monotone radial density `a(x, y, ·)` on `(0, ∞)` when `g^- < 2`.
* `Proposition \ref{s+}` on `ℝ^d` requires the joint modular derivative or strong
  `L^{\widehat{G}_x}` convergence.
* `Lemma \ref{lempx}` omits `(max 1 h_1^+)^{1/h_2^-}` under the `1/h_2(x)`-normalized modular.
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

noncomputable section
public section

/-! ### 1. Remark 1, Young's inequality, Lemma 1, Lemma 3, Hölder, and repaired Lemma 2.9 -/

/-- `Remark \ref{rem1}` (first half): diagonal Simonenko ratio bounds for `\widehat{G}_x`. -/
theorem rem1_diag_simonenko {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {t : ℝ} (ht : 0 < t) :
    gMinus ≤ diagTrace a x t * t ^ 2 / diagTrace (twoPointNFunctionOfDensity a) x t ∧
      diagTrace (twoPointNFunctionOfDensity a) x t * gMinus ≤ diagTrace a x t * t ^ 2 ∧
      diagTrace a x t * t ^ 2 / diagTrace (twoPointNFunctionOfDensity a) x t ≤ gPlus := by
  obtain ⟨hlo, hhi⟩ := h.simonenko_div hx hx ht
  have hsim := (hasSimonenkoBounds_iff.1 (h.diagTrace_bounds hx).2.2) t ht
  exact ⟨hlo, by nlinarith [hsim.1], hhi⟩

/-- `Remark \ref{rem1}` (second half, repaired): the complementary function
`\widetilde{\widehat{G}}_x` satisfies scaling bounds with swapped exponents
`(g^+ / (g^+ - 1), g^- / (g^- - 1))`. -/
theorem rem1_complement_repaired {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) :
    HasUniformScalingBoundsOn Ω (genComplement (diagTrace (twoPointNFunctionOfDensity a)))
      (gPlus / (gPlus - 1)) (gMinus / (gMinus - 1)) := by
  let a' := extendDensity Ω 1 gMinus a
  have h' := extendDensity_assumesG14 hΩ zero_lt_one h
  have hsc := h'.hasUniformScalingBounds_univ.diagTrace_univ.genComplement
    h'.isGenNFunction_univ.diagTrace h.hg_lo h.hg_le
  intro x hx
  have hfn : diagTrace (twoPointNFunctionOfDensity a) x =
      diagTrace (twoPointNFunctionOfDensity a') x :=
    funext fun τ ↦ (diagTrace_extendDensity_mem hx τ).symm
  have hdiag : genComplement (diagTrace (twoPointNFunctionOfDensity a)) x =
      genComplement (diagTrace (twoPointNFunctionOfDensity a')) x := by
    ext t
    rw [genComplement_apply, genComplement_apply, hfn]
  rw [hdiag]
  exact hsc x (mem_univ x)

/-- `Remark \ref{rem1}` (`\Delta_2`-condition): `G_{x,y}`, `\widehat{G}_x`, and
`\widetilde{\widehat{G}}_x` satisfy the `\Delta_2`-condition uniformly on `Ω`. -/
theorem rem1_delta2 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) :
    (∀ x ∈ Ω, ∀ y ∈ Ω,
      SatisfiesDelta2 (toYoungFunction (twoPointNFunctionOfDensity a x y)) ∧
      twoPointNFunctionOfDensity a x y (2 * 1) ≤
        2 ^ gPlus * twoPointNFunctionOfDensity a x y 1) ∧
    (∀ x ∈ Ω,
      SatisfiesDelta2 (toYoungFunction (diagTrace (twoPointNFunctionOfDensity a) x)) ∧
      SatisfiesDelta2
        (toYoungFunction (genComplement (diagTrace (twoPointNFunctionOfDensity a)) x))) := by
  let a' := extendDensity Ω 1 gMinus a
  have h' := extendDensity_assumesG14 hΩ zero_lt_one h
  have hG' := h'.isGenNFunction_univ
  have hsc := h'.hasUniformScalingBounds_univ
  have hcomp_sc := rem1_complement_repaired hΩ h
  have hcomp_le : gPlus / (gPlus - 1) ≤ gMinus / (gMinus - 1) := by
    have h1 : 0 < gMinus - 1 := sub_pos.2 h.hg_lo
    have h2 : 0 < gPlus - 1 := sub_pos.2 (h.hg_lo.trans_le h.hg_le)
    rw [div_le_div_iff₀ h2 h1]
    nlinarith [h.hg_le]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hxy_eq : uncurryTwoPoint (twoPointNFunctionOfDensity a') (x, y) =
        twoPointNFunctionOfDensity a x y :=
      funext (twoPointNFunctionOfDensity_extendDensity_mem hx hy)
    have hN : IsNFunction (twoPointNFunctionOfDensity a x y) := by
      have := hG'.isNFunction (x, y)
      rwa [hxy_eq] at this
    have hsc_xy : HasScalingBounds (twoPointNFunctionOfDensity a x y) gMinus gPlus := by
      have := hsc (x, y) (mem_univ _)
      rwa [hxy_eq] at this
    refine ⟨hsc_xy.satisfiesDelta2 hN h.hg_le, ?_⟩
    have hle := (hasScalingBounds_iff.1 hsc_xy 1 zero_le_one 2 (by norm_num)).2
    rw [one_mul, simonenkoUpper_of_one_le h.hg_le (by norm_num)] at hle
    simpa only [mul_one] using hle
  · have hdiag_eq : diagTrace (twoPointNFunctionOfDensity a') x =
        diagTrace (twoPointNFunctionOfDensity a) x :=
      funext (diagTrace_extendDensity_mem hx)
    have hNx : IsNFunction (diagTrace (twoPointNFunctionOfDensity a) x) := by
      have := hG'.diagTrace.isNFunction x
      rwa [hdiag_eq] at this
    have hsc_x : HasScalingBounds (diagTrace (twoPointNFunctionOfDensity a) x) gMinus gPlus := by
      have := hsc.diagTrace_univ x (mem_univ _)
      rwa [hdiag_eq] at this
    have hNc : IsNFunction (genComplement (diagTrace (twoPointNFunctionOfDensity a)) x) := by
      rw [funext (genComplement_apply (diagTrace (twoPointNFunctionOfDensity a)) x)]
      exact hNx.nComplement
    exact ⟨hsc_x.satisfiesDelta2 hNx h.hg_le, (hcomp_sc x hx).satisfiesDelta2 hNc hcomp_le⟩

/-- Young's inequality `\eqref{2eq95}` for `G_{x,y}` and its complementary function. -/
theorem young_ineq {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) (τ σ : ℝ) :
    |τ * σ| ≤ twoPointNFunctionOfDensity a x y τ +
      nComplement (twoPointNFunctionOfDensity a x y) σ := by
  let a' := extendDensity Ω 1 gMinus a
  have h' := extendDensity_assumesG14 hΩ zero_lt_one h
  have hxy_eq : uncurryTwoPoint (twoPointNFunctionOfDensity a') (x, y) =
      twoPointNFunctionOfDensity a x y :=
    funext (twoPointNFunctionOfDensity_extendDensity_mem hx hy)
  have hN : IsNFunction (twoPointNFunctionOfDensity a x y) := by
    have := h'.isGenNFunction_univ.isNFunction (x, y)
    rwa [hxy_eq] at this
  exact abs_mul_le_add_nComplement hN τ σ

/-- `Lemma \ref{lem1}(1)`: Simonenko scaling bounds for `G_{x,y}(τ t)` on `Ω ×ˢ Ω`. -/
theorem lem1_1 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    simonenkoLower gMinus gPlus τ * twoPointNFunctionOfDensity a x y t ≤
      twoPointNFunctionOfDensity a x y (τ * t) ∧
    twoPointNFunctionOfDensity a x y (τ * t) ≤
      simonenkoUpper gMinus gPlus τ * twoPointNFunctionOfDensity a x y t := by
  let a' := extendDensity Ω 1 gMinus a
  have h' := extendDensity_assumesG14 hΩ zero_lt_one h
  have hxy_eq : uncurryTwoPoint (twoPointNFunctionOfDensity a') (x, y) =
      twoPointNFunctionOfDensity a x y :=
    funext (twoPointNFunctionOfDensity_extendDensity_mem hx hy)
  have hsc := h'.hasUniformScalingBounds_univ (x, y) (mem_univ _)
  rw [hxy_eq] at hsc
  simpa only [mul_comm t τ] using hasScalingBounds_iff.1 hsc t ht τ hτ

/-- `Lemma \ref{lem1}(2)`: Simonenko scaling bounds for `\widehat{G}_x(τ t)` on `Ω`. -/
theorem lem1_2 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    simonenkoLower gMinus gPlus τ * diagTrace (twoPointNFunctionOfDensity a) x t ≤
      diagTrace (twoPointNFunctionOfDensity a) x (τ * t) ∧
    diagTrace (twoPointNFunctionOfDensity a) x (τ * t) ≤
      simonenkoUpper gMinus gPlus τ * diagTrace (twoPointNFunctionOfDensity a) x t :=
  lem1_1 hΩ h hx hx hτ ht

/-- `Lemma \ref{lem1}(3)` (repaired): scaling bounds for `\widetilde{\widehat{G}}_x(τ t)` using
swapped exponents `(\widetilde{g}^+, \widetilde{g}^-) = (g^+ / (g^+ - 1), g^- / (g^- - 1))`. -/
theorem lem1_3_repaired {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    simonenkoLower (gPlus / (gPlus - 1)) (gMinus / (gMinus - 1)) τ *
        genComplement (diagTrace (twoPointNFunctionOfDensity a)) x t ≤
      genComplement (diagTrace (twoPointNFunctionOfDensity a)) x (τ * t) ∧
    genComplement (diagTrace (twoPointNFunctionOfDensity a)) x (τ * t) ≤
      simonenkoUpper (gPlus / (gPlus - 1)) (gMinus / (gMinus - 1)) τ *
        genComplement (diagTrace (twoPointNFunctionOfDensity a)) x t := by
  have hsc := rem1_complement_repaired hΩ h x hx
  simpa only [mul_comm t τ] using hasScalingBounds_iff.1 hsc t ht τ hτ

/-- `Lemma \ref{lem1}(4)`: modular vs Luxemburg norm bounds in `L^{\widehat{G}_x}(Ω)`. -/
theorem lem1_4 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (diagTrace (twoPointNFunctionOfDensity a)))]
    (u : MusielakOrliczSpace ℝ (diagTrace (twoPointNFunctionOfDensity a)) (volume.restrict Ω)) :
    simonenkoLower gMinus gPlus ‖u‖ ≤
      musielakIntegral (diagTrace (twoPointNFunctionOfDensity a)) u (volume.restrict Ω) ∧
    musielakIntegral (diagTrace (twoPointNFunctionOfDensity a)) u (volume.restrict Ω) ≤
      simonenkoUpper gMinus gPlus ‖u‖ :=
  ⟨MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ.diagTrace_univ u,
   MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ.diagTrace_univ u⟩

/-- `Lemma \ref{lem1}(5)` (repaired): modular vs Luxemburg norm bounds in
`L^{\widetilde{\widehat{G}}_x}(Ω)` with swapped exponents `(g^+ / (g^+ - 1), g^- / (g^- - 1))`. -/
theorem lem1_5_repaired {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (diagTrace (twoPointNFunctionOfDensity a)))]
    (u : MusielakOrliczSpace ℝ
      (genComplement (diagTrace (twoPointNFunctionOfDensity a))) (volume.restrict Ω)) :
    simonenkoLower (gPlus / (gPlus - 1)) (gMinus / (gMinus - 1)) ‖u‖ ≤
      musielakIntegral (genComplement (diagTrace (twoPointNFunctionOfDensity a))) u
        (volume.restrict Ω) ∧
    musielakIntegral (genComplement (diagTrace (twoPointNFunctionOfDensity a))) u
      (volume.restrict Ω) ≤
      simonenkoUpper (gPlus / (gPlus - 1)) (gMinus / (gMinus - 1)) ‖u‖ := by
  have hsc := h.hasUniformScalingBounds_univ.diagTrace_univ.genComplement
    h.isGenNFunction_univ.diagTrace h.hg_lo h.hg_le
  have hℓ : 0 < gPlus / (gPlus - 1) := div_pos h.hgPlus_pos (sub_pos.2 (h.hg_lo.trans_le h.hg_le))
  have hℓm : gPlus / (gPlus - 1) ≤ gMinus / (gMinus - 1) := by
    have h1 : 0 < gMinus - 1 := sub_pos.2 h.hg_lo
    have h2 : 0 < gPlus - 1 := sub_pos.2 (h.hg_lo.trans_le h.hg_le)
    rw [div_le_div_iff₀ h2 h1]
    nlinarith [h.hg_le]
  exact ⟨MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral hℓ hℓm hsc u,
    MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓ hℓm hsc u⟩

/-- `Lemma \ref{lem3}`: `‖u‖_{L^Φ(Ω)} ≤ J_Φ(u) + 1` for `u ∈ L^Φ(Ω)`. -/
theorem lem3 {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ} [Fact (IsGenNFunction Φ)]
    {μ : Measure X} (u : MusielakOrliczSpace ℝ Φ μ)
    (hu : Integrable (fun x ↦ Φ x ‖u x‖) μ) :
    ‖u‖ ≤ musielakIntegral Φ u μ + 1 :=
  MusielakOrliczSpace.norm_le_musielakIntegral_add_one u hu

/-- `Lemma \ref{lemhol}` (`\eqref{2eq96}`): Hölder's inequality on Musielak--Orlicz spaces. -/
theorem lemhol {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ} [Fact (IsGenNFunction Φ)]
    {μ : Measure X} (u : MusielakOrliczSpace ℝ Φ μ)
    (v : MusielakOrliczSpace ℝ (genComplement Φ) μ) :
    |∫ x, u x * v x ∂μ| ≤ 2 * ‖u‖ * ‖v‖ :=
  MusielakOrliczSpace.abs_integral_mul_le u v

/-- Elementary core for repaired `Lemma \ref{lem55}` when the radial density `a` is nondecreasing
on `(0, ∞)`. -/
private lemma four_nFunctionOfDensity_half_sub_le {a : ℝ → ℝ} (ha : IsNFunctionDensity a)
    (hmono : MonotoneOn a (Ioi 0)) (τ σ : ℝ) :
    4 * nFunctionOfDensity a ((τ - σ) / 2) ≤
      (genFlux (fun _ : Unit ↦ a) () τ - genFlux (fun _ : Unit ↦ a) () σ) * (τ - σ) := by
  obtain ⟨ha_cont, ha_pos, _, ha_zero, _⟩ := isNFunctionDensity_iff.1 ha
  have hcont_Ici : ContinuousOn (fun s ↦ s * a s) (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [ContinuousWithinAt, zero_mul,
        show (Ici (0 : ℝ)) = insert 0 (Ioi 0) by ext y; simp [le_iff_eq_or_lt, eq_comm],
        nhdsWithin_insert, tendsto_sup]
      exact ⟨by simpa [zero_mul] using tendsto_pure_nhds (fun s ↦ s * a s) 0, ha_zero⟩
    · exact (continuousAt_id.mul (ha_cont.continuousAt (Ioi_mem_nhds hx_pos))).continuousWithinAt
  have h_half_bound : ∀ z : ℝ, 0 ≤ z →
      4 * nFunctionOfDensity a (z / 2) ≤ a z * (z ^ 2 / 2) := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · simp
    · have hz2 : 0 ≤ z / 2 := (half_pos hz_pos).le
      rw [nFunctionOfDensity_of_nonneg a hz2]
      have hi1 : IntervalIntegrable (fun s ↦ s * a s) volume 0 (z / 2) :=
        (hcont_Ici.mono
          (by rw [Set.uIcc_of_le hz2]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ s * a z) volume 0 (z / 2) :=
        (continuous_id.mul continuous_const).intervalIntegrable _ _
      have h_int_le : ∫ s in (0 : ℝ)..z / 2, s * a s ≤ ∫ s in (0 : ℝ)..z / 2, s * a z := by
        refine intervalIntegral.integral_mono_on hz2 hi1 hi2 fun s hs ↦ ?_
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp
        · exact mul_le_mul_of_nonneg_left
            (hmono hs_pos hz_pos (hs.2.trans (half_le_self hz))) hs_pos.le
      have h_eval : ∫ s in (0 : ℝ)..z / 2, s * a z = a z * (z ^ 2 / 8) := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      linarith [h_int_le.trans_eq h_eval]
  have h_main : ∀ u v : ℝ, 0 ≤ u → v ≤ u → -u ≤ v →
      4 * nFunctionOfDensity a ((u - v) / 2) ≤
        (genFlux (fun _ : Unit ↦ a) () u - genFlux (fun _ : Unit ↦ a) () v) * (u - v) := by
    intro u v hu hvu hneg
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv0 : v = 0 := by linarith
      subst hv0; simp
    · rcases le_or_gt 0 v with hv | hv
      · have hdiff_nn : 0 ≤ u - v := sub_nonneg.2 hvu
        have h_half := h_half_bound (u - v) hdiff_nn
        rcases eq_or_lt_of_le hdiff_nn with h0 | hpos
        · have huv : u = v := by linarith
          subst huv; simp
        · have hflux : (u - v) * a u ≤
              genFlux (fun _ : Unit ↦ a) () u - genFlux (fun _ : Unit ↦ a) () v := by
            rw [genFlux_of_pos _ _ hu_pos]
            rcases eq_or_lt_of_le hv with rfl | hv_pos
            · simp
            · rw [genFlux_of_pos _ _ hv_pos]
              have hav : a v ≤ a u := hmono hv_pos hu_pos hvu
              nlinarith
          have ha_u_nn : 0 ≤ a u := (ha_pos u hu_pos).le
          have h1 : 4 * nFunctionOfDensity a ((u - v) / 2) ≤ (u - v) ^ 2 * a u := by
            calc 4 * nFunctionOfDensity a ((u - v) / 2)
                ≤ a (u - v) * ((u - v) ^ 2 / 2) := h_half
              _ ≤ a u * ((u - v) ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_right (hmono hpos hu_pos (by linarith)) (by positivity)
              _ ≤ (u - v) ^ 2 * a u := by nlinarith
          exact h1.trans (by nlinarith)
      · have hw_pos : 0 < -v := neg_pos.2 hv
        have hdiff_nn : 0 ≤ u - v := by linarith
        have h_half := h_half_bound (u - v) hdiff_nn
        have hdiv_le : (u - v) / 2 ≤ u := by linarith
        have ha_u_nn : 0 ≤ a u := (ha_pos u hu_pos).le
        have h_int_u : 4 * nFunctionOfDensity a ((u - v) / 2) ≤ a u * ((u - v) * u) := by
          have h_full : 4 * nFunctionOfDensity a ((u - v) / 2) ≤ a u * ((u - v) ^ 2 / 2) := by
            rcases le_or_gt (u - v) u with hle | hgt
            · exact h_half.trans (mul_le_mul_of_nonneg_right
                (hmono (by linarith) hu_pos hle) (by positivity))
            · rw [nFunctionOfDensity_of_nonneg a (half_pos (by linarith)).le]
              have hz2 : 0 ≤ (u - v) / 2 := (half_pos (by linarith)).le
              have hi1 : IntervalIntegrable (fun s ↦ s * a s) volume 0 ((u - v) / 2) :=
                (hcont_Ici.mono
                  (by rw [Set.uIcc_of_le hz2]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
              have hi2 : IntervalIntegrable (fun s ↦ s * a u) volume 0 ((u - v) / 2) :=
                (continuous_id.mul continuous_const).intervalIntegrable _ _
              have h_int_le : ∫ s in (0 : ℝ)..(u - v) / 2, s * a s ≤
                  ∫ s in (0 : ℝ)..(u - v) / 2, s * a u := by
                refine intervalIntegral.integral_mono_on hz2 hi1 hi2 fun s hs ↦ ?_
                rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
                · simp
                · exact mul_le_mul_of_nonneg_left
                    (hmono hs_pos hu_pos (hs.2.trans hdiv_le)) hs_pos.le
              have h_eval : ∫ s in (0 : ℝ)..(u - v) / 2, s * a u = a u * ((u - v) ^ 2 / 8) := by
                rw [intervalIntegral.integral_mul_const, integral_id]
                ring
              linarith [h_int_le.trans_eq h_eval]
          calc 4 * nFunctionOfDensity a ((u - v) / 2)
              ≤ a u * ((u - v) ^ 2 / 2) := h_full
            _ ≤ a u * ((u - v) * u) := mul_le_mul_of_nonneg_left (by nlinarith) ha_u_nn
        have hflux : u * a u ≤
            genFlux (fun _ : Unit ↦ a) () u - genFlux (fun _ : Unit ↦ a) () v := by
          rw [genFlux_of_pos _ _ hu_pos, genFlux_of_ne_zero _ _ hv.ne, abs_of_neg hv]
          have hnn : 0 ≤ (-v) * a (-v) := mul_nonneg hw_pos.le (ha_pos (-v) hw_pos).le
          linarith
        exact h_int_u.trans (by nlinarith)
  rcases le_or_gt |σ| |τ| with h_abs | h_abs
  · rcases le_or_gt 0 τ with hτ | hτ
    · have hτ_eq : |τ| = τ := abs_of_nonneg hτ
      exact h_main τ σ hτ ((le_abs_self σ).trans (h_abs.trans_eq hτ_eq))
        (neg_le.2 ((neg_le_abs σ).trans (h_abs.trans_eq hτ_eq)))
    · have hτ_pos : 0 < -τ := neg_pos.2 hτ
      have hτ_eq : |τ| = -τ := abs_of_neg hτ
      have h1 : -σ ≤ -τ := (le_abs_self (-σ)).trans (by simpa [abs_neg, hτ_eq] using h_abs)
      have h2 : -(-τ) ≤ -σ := by linarith [(le_abs_self σ).trans (h_abs.trans_eq hτ_eq)]
      have h_res := h_main (-τ) (-σ) hτ_pos.le h1 h2
      have h_lhs : nFunctionOfDensity a ((-τ - (-σ)) / 2) = nFunctionOfDensity a ((τ - σ) / 2) := by
        rw [show (-τ - (-σ)) / 2 = -((τ - σ) / 2) by ring, nFunctionOfDensity_neg]
      have h_rhs :
          (genFlux (fun _ : Unit ↦ a) () (-τ) - genFlux (fun _ : Unit ↦ a) () (-σ)) *
            (-τ - (-σ)) =
          (genFlux (fun _ : Unit ↦ a) () τ - genFlux (fun _ : Unit ↦ a) () σ) * (τ - σ) := by
        rw [genFlux_neg, genFlux_neg]; ring
      rwa [h_lhs, h_rhs] at h_res
  · rcases le_or_gt 0 σ with hσ | hσ
    · have hσ_eq : |σ| = σ := abs_of_nonneg hσ
      have h_res := h_main σ τ hσ ((le_abs_self τ).trans (h_abs.le.trans_eq hσ_eq))
        (neg_le.2 ((neg_le_abs τ).trans (h_abs.le.trans_eq hσ_eq)))
      have h_lhs : nFunctionOfDensity a ((σ - τ) / 2) = nFunctionOfDensity a ((τ - σ) / 2) := by
        rw [show (σ - τ) / 2 = -((τ - σ) / 2) by ring, nFunctionOfDensity_neg]
      have h_rhs :
          (genFlux (fun _ : Unit ↦ a) () σ - genFlux (fun _ : Unit ↦ a) () τ) * (σ - τ) =
          (genFlux (fun _ : Unit ↦ a) () τ - genFlux (fun _ : Unit ↦ a) () σ) * (τ - σ) := by
        ring
      rwa [h_lhs, h_rhs] at h_res
    · have hσ_pos : 0 < -σ := neg_pos.2 hσ
      have hσ_eq : |σ| = -σ := abs_of_neg hσ
      have h1 : -τ ≤ -σ := (le_abs_self (-τ)).trans (by simpa [abs_neg, hσ_eq] using h_abs.le)
      have h2 : -(-σ) ≤ -τ := by linarith [(le_abs_self τ).trans (h_abs.le.trans_eq hσ_eq)]
      have h_res := h_main (-σ) (-τ) hσ_pos.le h1 h2
      have h_lhs : nFunctionOfDensity a ((-σ - (-τ)) / 2) = nFunctionOfDensity a ((τ - σ) / 2) := by
        rw [show (-σ - (-τ)) / 2 = (τ - σ) / 2 by ring]
      have h_rhs :
          (genFlux (fun _ : Unit ↦ a) () (-σ) - genFlux (fun _ : Unit ↦ a) () (-τ)) *
            (-σ - (-τ)) =
          (genFlux (fun _ : Unit ↦ a) () τ - genFlux (fun _ : Unit ↦ a) () σ) * (τ - σ) := by
        rw [genFlux_neg, genFlux_neg]; ring
      rwa [h_lhs, h_rhs] at h_res

/-- `Lemma \ref{lem55}` (repaired): monotonicity of the radial density `a(x, y, ·)` on `(0, ∞)`
ensures `4 G_{x,y}((τ - σ)/2) ≤ (g_{x,y}(τ) - g_{x,y}(σ)) (τ - σ)` for all `τ, σ ∈ ℝ`. -/
theorem lem55_repaired {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    (hmono : ∀ x ∈ Ω, ∀ y ∈ Ω, MonotoneOn (a x y) (Ioi 0))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) (τ σ : ℝ) :
    4 * twoPointNFunctionOfDensity a x y ((τ - σ) / 2) ≤
      (twoPointFlux a x y τ - twoPointFlux a x y σ) * (τ - σ) := by
  have hflux_eq : ∀ t : ℝ, twoPointFlux a x y t = genFlux (fun _ : Unit ↦ a x y) () t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hnt : 0 < -t := neg_pos.2 ht
      have h1 : twoPointFlux a x y (-(-t)) = -twoPointFlux a x y (-t) := twoPointFlux_neg a x y (-t)
      have h2 : genFlux (fun _ : Unit ↦ a x y) () (-(-t)) =
          -genFlux (fun _ : Unit ↦ a x y) () (-t) := genFlux_neg _ () (-t)
      rw [neg_neg] at h1 h2
      rw [h1, h2, twoPointFlux_of_pos a x y hnt, genFlux_of_pos _ () hnt]
    · simp
    · rw [twoPointFlux_of_pos a x y ht, genFlux_of_pos _ () ht]
  rw [hflux_eq τ, hflux_eq σ]
  exact four_nFunctionOfDensity_half_sub_le (h.ha_on x hx y hy).1 (hmono x hx y hy) τ σ

/-! ### 2. Remark 2, Lemma 2, Lemma Aux, weak derivative, `(S_+)` property, and joint norm -/

/-- `Remark \ref{rem2}` (and Section 2.2): under `(g_1)-(g_4)`, both `L^{\widehat{G}_x}(Ω)` and
`W^{s, G_{x,y}}(Ω)` are separable and reflexive Banach spaces. -/
theorem rem2_banach_separable_reflexive {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))] :
    (CompleteSpace (MusielakOrliczSpace ℝ (diagTrace (twoPointNFunctionOfDensity a))
        (volume.restrict Ω)) ∧
      TopologicalSpace.SeparableSpace (MusielakOrliczSpace ℝ
        (diagTrace (twoPointNFunctionOfDensity a)) (volume.restrict Ω)) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (MusielakOrliczSpace ℝ
        (diagTrace (twoPointNFunctionOfDensity a)) (volume.restrict Ω)))) ∧
    (CompleteSpace (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) ∧
      TopologicalSpace.SeparableSpace
        (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
        (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω))) := by
  have hsc := h.hasUniformScalingBounds_univ
  refine ⟨⟨inferInstance, ?_, ?_⟩, ⟨inferInstance, ?_, ?_⟩⟩
  · exact MusielakOrliczSpace.separableSpace_of_uniformScalingBounds h.hg_pos h.hg_le
      hsc.diagTrace_univ
  · exact MusielakOrliczSpace.surjective_inclusionInDoubleDual h.hg_lo h.hg_le hsc.diagTrace_univ
  · exact FractionalMusielakSobolev.separableSpace h.hg_pos h.hg_le hsc
  · exact FractionalMusielakSobolev.surjective_inclusionInDoubleDual h.hg_lo h.hg_le hsc

/-- `Lemma \ref{lem2}(1)`: Gagliardo modular vs Gagliardo seminorm bounds in `W^{s, G}(Ω)`. -/
theorem lem2_1 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    simonenkoLower gMinus gPlus
        (fracGagliardoSeminorm d s (twoPointNFunctionOfDensity a) Ω u) ≤
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω u ∧
    fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω u ≤
      simonenkoUpper gMinus gPlus
        (fracGagliardoSeminorm d s (twoPointNFunctionOfDensity a) Ω u) :=
  ⟨FractionalMusielakSobolev.simonenkoLower_seminorm_le_fracGagliardoIntegral h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ u,
   FractionalMusielakSobolev.fracGagliardoIntegral_le_simonenkoUpper_seminorm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ u⟩

/-- `Lemma \ref{lem2}(2)`: Simonenko scaling bounds `(g^-_*, g^+_*)` for `\widehat{G}_x^*`. -/
theorem lem2_2 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    simonenkoLower (fracSobolevConjugateExp d s gMinus) (fracSobolevConjugateExp d s gPlus) τ *
        fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t ≤
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) (τ * t) ∧
    fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) (τ * t) ≤
      simonenkoUpper (fracSobolevConjugateExp d s gMinus) (fracSobolevConjugateExp d s gPlus) τ *
        fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t := by
  let a' := extendDensity Ω 1 gMinus a
  have h' := extendDensity_assumesG14 hΩ zero_lt_one h
  have hsc := h'.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate h.hd_pos h.hs0
    h'.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi x (mem_univ x)
  have hdiag : diagTrace (twoPointNFunctionOfDensity a') x =
      diagTrace (twoPointNFunctionOfDensity a) x :=
    funext (diagTrace_extendDensity_mem hx)
  dsimp only at hsc
  rw [hdiag] at hsc
  simpa only [mul_comm t τ] using hasScalingBounds_iff.1 hsc t ht τ hτ

/-- `Lemma \ref{lem2}(3)`: modular vs Luxemburg norm bounds in `L^{\widehat{G}_x^*}(Ω)`. -/
theorem lem2_3 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    [Fact (IsGenNFunction fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))]
    (u : MusielakOrliczSpace ℝ
      (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
      (volume.restrict Ω)) :
    simonenkoLower (fracSobolevConjugateExp d s gMinus)
        (fracSobolevConjugateExp d s gPlus) ‖u‖ ≤
      musielakIntegral
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
        u (volume.restrict Ω) ∧
    musielakIntegral
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
        u (volume.restrict Ω) ≤
      simonenkoUpper (fracSobolevConjugateExp d s gMinus)
        (fracSobolevConjugateExp d s gPlus) ‖u‖ := by
  have hsc := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate h.hd_pos h.hs0
    h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hℓ : 0 < fracSobolevConjugateExp d s gMinus :=
    fracSobolevConjugateExp_pos h.hs0 h.hg_pos h.hs_lo
  have hℓm : fracSobolevConjugateExp d s gMinus ≤ fracSobolevConjugateExp d s gPlus :=
    fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  exact ⟨MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral hℓ hℓm hsc u,
    MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓ hℓm hsc u⟩

/-- `Lemma \ref{Aux}`: existence of an auxiliary generalized $N$-function `\widehat{R}_x` with
exponents `1 < r^- ≤ r^+ < g^-_* / g^+`, condition `(\mathcal{B}_f)`, and
`\lim_{t → ∞} \widehat{R}_x(\widehat{G}_x(k t)) / \widehat{G}_x^*(t) = 0` for each `x ∈ Ω`. -/
theorem lemAux {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    (hg5 : AssumesG5 s Ω (diagTrace (twoPointNFunctionOfDensity a))) :
    ∃ (R : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (rMinus rPlus : ℝ),
      IsGenNFunction R ∧
      1 < rMinus ∧ rMinus ≤ rPlus ∧
      rPlus < fracSobolevConjugateExp d s gMinus / gPlus ∧
      HasUniformScalingBoundsOn Set.univ R rMinus rPlus ∧
      UniformUnitBoundsOn Set.univ R (1 / rPlus) (1 / rMinus) ∧
      ∀ x ∈ Ω, ∀ k > 0,
        Tendsto (fun t : ℝ ↦ R x (diagTrace (twoPointNFunctionOfDensity a) x (k * t)) /
          fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t)
          atTop (𝓝 0) := by
  let gStar : ℝ := fracSobolevConjugateExp d s gMinus
  have h1_lt_ratio : 1 < gStar / gPlus := (one_lt_div h.hgPlus_pos).2 h.hg_crit
  let r : ℝ := (1 + gStar / gPlus) / 2
  have hr_gt1 : 1 < r := by dsimp [r]; linarith only [h1_lt_ratio]
  have hr_lt : r < gStar / gPlus := by dsimp [r]; linarith only [h1_lt_ratio]
  let R : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ t ↦ r⁻¹ * |t| ^ r
  have hR_all := isGenNFunction_rpow_var (X := EuclideanSpace ℝ (Fin d)) (p := fun _ ↦ r)
    hr_gt1 le_rfl measurable_const (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hR_N : IsNFunction (fun t : ℝ ↦ r⁻¹ * |t| ^ r) := hR_all.1.isNFunction default
  refine ⟨R, r, r, hR_all.1, hr_gt1, le_rfl, hr_lt, hR_all.2.1,
    by simpa only [one_div] using hR_all.2.2, fun x hx k hk ↦ ?_⟩
  let Φx := diagTrace (twoPointNFunctionOfDensity a) x
  let a' := extendDensity Ω 1 gMinus a
  have h' := extendDensity_assumesG14 hΩ zero_lt_one h
  have hdiag : diagTrace (twoPointNFunctionOfDensity a') x = Φx :=
    funext (diagTrace_extendDensity_mem hx)
  have hΦx_N : IsNFunction Φx := by
    have := h'.isGenNFunction_univ.diagTrace.isNFunction x
    rwa [hdiag] at this
  have hΦx_sc : HasScalingBounds Φx gMinus gPlus := by
    have := h'.hasUniformScalingBounds_univ.diagTrace_univ x (mem_univ _)
    rwa [hdiag] at this
  have hdt : FracDonaldsonTrudinger d s Φx := hg5 x hx
  let K₀ : ℝ := fracSobolevConjugateInv d s Φx 1
  let M₀ : ℝ := max 1 K₀
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_gap : 0 < gStar - gPlus * r := by
    have hmul := (lt_div_iff₀ h.hgPlus_pos).1 hr_lt
    linarith only [hmul]
  have h_tend : Tendsto (fun t : ℝ ↦
      (r⁻¹ * (Φx k) ^ r * M₀ ^ gStar) * t ^ (gPlus * r - gStar)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ (-(gStar - gPlus * r))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop h_gap
    have h0' : Tendsto (fun t : ℝ ↦ t ^ (gPlus * r - gStar)) atTop (𝓝 0) := by
      simpa only [neg_sub] using h0
    simpa [mul_zero] using h0'.const_mul (r⁻¹ * (Φx k) ^ r * M₀ ^ gStar)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg (hR_N.nonneg _) (fracSobolevConjugate_nonneg hΦx_N hdt t)
  · filter_upwards [eventually_ge_atTop (max 1 M₀)] with t ht
    have ht1 : 1 ≤ t := (le_max_left 1 M₀).trans ht
    have htM : M₀ ≤ t := (le_max_right 1 M₀).trans ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hΦ_k_nn : 0 ≤ Φx k := hΦx_N.nonneg k
    have hΦ_le := (hasScalingBounds_iff.1 hΦx_sc k hk.le t ht_pos.le).2
    rw [simonenkoUpper_of_one_le h.hg_le ht1] at hΦ_le
    have hΦ_abs : |Φx (k * t)| ≤ t ^ gPlus * Φx k := by
      rwa [abs_of_nonneg (hΦx_N.nonneg _)]
    have hR_le : R x (Φx (k * t)) ≤ (r⁻¹ * (Φx k) ^ r) * t ^ (gPlus * r) := by
      dsimp only [R]
      calc r⁻¹ * |Φx (k * t)| ^ r
          ≤ r⁻¹ * (t ^ gPlus * Φx k) ^ r := by gcongr
        _ = r⁻¹ * ((t ^ gPlus) ^ r * (Φx k) ^ r) := by
            rw [Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) hΦ_k_nn]
        _ = (r⁻¹ * (Φx k) ^ r) * t ^ (gPlus * r) := by
            rw [← Real.rpow_mul ht_pos.le]; ring
    have hstar_lb : (t / M₀) ^ gStar ≤ fracSobolevConjugate d s Φx t := by
      have htabs : M₀ ≤ |t| := by rwa [abs_of_nonneg ht_pos.le]
      simpa only [abs_of_nonneg ht_pos.le] using
        hΦx_sc.rpow_le_fracSobolevConjugate_of_inv_one_le h.hd_pos h.hs0 hΦx_N h.hg_pos
          h.hg_le h.hs_lo hdt (K₀ := K₀) le_rfl htabs
    have hstar_lb' : t ^ gStar / M₀ ^ gStar ≤ fracSobolevConjugate d s Φx t := by
      rwa [← Real.div_rpow ht_pos.le hM₀_pos.le]
    have hstar_pos : 0 < t ^ gStar / M₀ ^ gStar :=
      div_pos (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_pos_of_pos hM₀_pos _)
    calc R x (Φx (k * t)) / fracSobolevConjugate d s Φx t
        ≤ ((r⁻¹ * (Φx k) ^ r) * t ^ (gPlus * r)) / (t ^ gStar / M₀ ^ gStar) :=
          div_le_div₀ (by positivity) hR_le hstar_pos hstar_lb'
      _ = (r⁻¹ * (Φx k) ^ r * M₀ ^ gStar) * (t ^ (gPlus * r) / t ^ gStar) := by
          rw [div_div_eq_mul_div]; ring
      _ = (r⁻¹ * (Φx k) ^ r * M₀ ^ gStar) * t ^ (gPlus * r - gStar) := by
          rw [← Real.rpow_sub ht_pos]

/-- Uniform version of `Lemma \ref{Aux}` under `(\mathcal{B}_f)` and `s * g^+ < d`, giving
`EssentialSlowGrowthOn Ω (fun x t ↦ R x (\widehat{G}_x t)) \widehat{G}_x^*` as needed in Sec 4. -/
theorem lemAux_uniform {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Ω (twoPointNFunctionOfDensity a) C₁ C₂) :
    ∃ (R : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (rMinus rPlus : ℝ),
      IsGenNFunction R ∧
      1 < rMinus ∧ rMinus ≤ rPlus ∧
      rPlus < fracSobolevConjugateExp d s gMinus / gPlus ∧
      HasUniformScalingBoundsOn Set.univ R rMinus rPlus ∧
      UniformUnitBoundsOn Set.univ R (1 / rPlus) (1 / rMinus) ∧
      EssentialSlowGrowthOn Ω
        (fun x t ↦ R x (diagTrace (twoPointNFunctionOfDensity a) x t))
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) := by
  let gStar : ℝ := fracSobolevConjugateExp d s gMinus
  have h1_lt_ratio : 1 < gStar / gPlus := (one_lt_div h.hgPlus_pos).2 h.hg_crit
  let r : ℝ := (1 + gStar / gPlus) / 2
  have hr_gt1 : 1 < r := by dsimp [r]; linarith only [h1_lt_ratio]
  have hr_lt : r < gStar / gPlus := by dsimp [r]; linarith only [h1_lt_ratio]
  have hmr_lt : r * gPlus < gStar := (lt_div_iff₀ h.hgPlus_pos).1 hr_lt
  let R : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ t ↦ r⁻¹ * |t| ^ r
  have hR_all := isGenNFunction_rpow_var (X := EuclideanSpace ℝ (Fin d)) (p := fun _ ↦ r)
    hr_gt1 le_rfl measurable_const (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hbf_info := assumesBf_iff.1 hbf
  let a' := extendDensity Ω C₁ gMinus a
  have h' := extendDensity_assumesG14 hΩ hbf_info.1 h
  have hG' := h'.isGenNFunction_univ
  have hsc' := h'.hasUniformScalingBounds_univ.diagTrace_univ
  have hb' : UniformUnitBoundsOn Set.univ
      (diagTrace (twoPointNFunctionOfDensity a')) C₁ C₂ :=
    (extendDensity_uniformUnitBoundsOn h.hg_lo hbf).diagTrace_univ
  have hdt' := hsc'.fracDonaldsonTrudingerOn h.hd_pos h.hs0 hG'.diagTrace h.hg_pos h.hg_le hs_hi
  have hK₀' := hsc'.uniformFracDTZeroBoundOn h.hd_pos h.hs0 hG'.diagTrace h.hg_pos h.hg_le
    hs_hi hb'
  have hsg' := hsc'.rpow_comp_essentialSlowGrowthOn h.hd_pos h.hs0 hG'.diagTrace h.hg_pos h.hg_le
    h.hs_lo hr_gt1 hmr_lt hb' hdt' hK₀' (p := fun _ ↦ r) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
  refine ⟨R, r, r, hR_all.1, hr_gt1, le_rfl, hr_lt, hR_all.2.1,
    by simpa only [one_div] using hR_all.2.2, ?_⟩
  intro k hk ε hε
  obtain ⟨T, hT, hbd⟩ := hsg' k hk ε hε
  refine ⟨T, hT, fun x hx t ht ↦ ?_⟩
  have hle := hbd x (mem_univ x) t ht
  have hdiag : diagTrace (twoPointNFunctionOfDensity a') x =
      diagTrace (twoPointNFunctionOfDensity a) x :=
    funext (diagTrace_extendDensity_mem hx)
  dsimp only at hle ⊢
  rw [hdiag] at hle
  exact hle

/-- Weak derivative `\eqref{2eq85}` of `J_{s, G_{x,y}}`: `HasFDerivAt` and equality with the
two-point fractional Laplacian pairing. -/
theorem weak_diff_gagliardo {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) :
    HasFDerivAt
      (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ ↦
        fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ w)
      (fracGagliardoFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ u) u ∧
    ∀ v : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ,
      fracGagliardoFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ u v =
        ∫ p, twoPointFlux a p.1 p.2 (fracDiffQuot s u p) * fracDiffQuot s v p
          ∂(fracGagliardoMeasure d Set.univ) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · simpa only [uncurryTwoPoint_twoPointNFunctionOfDensity] using
      hasFDerivAt_fracGagliardoIntegral h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ u
  · simp only [fracGagliardoFDeriv_apply, twoPointFlux_def]

/-- `Proposition \ref{s+}` (repaired — joint modular form): weak convergence plus nonpositive
`limsup` of `⟨J'_{joint}(u_n), u_n - u⟩` implies strong convergence in `W^{s, G}(Ω)`. -/
theorem prop_s_plus_repaired_joint {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    {u₀ : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ
        (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) (u n))
      atTop (𝓝 (toWeakSpace ℝ
        (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) u₀)))
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop,
      jointModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ (u n) (u n - u₀) ≤ ε) :
    Tendsto u atTop (𝓝 u₀) :=
  tendsto_of_weak_tendsto_of_limsup_jointModularFDeriv_le_zero h.isGenNFunctionDensity_univ
    h.hg_lo h.hg_le h.hasUniformSimonenkoBounds_univ hw
    fun ε hε ↦ (hlim (ε / 2) (half_pos hε)).mono fun _ hn ↦ hn.trans_lt (half_lt_self hε)

/-- `Proposition \ref{s+}` (repaired — Gagliardo + strong `L^{\widehat{G}_x}` form): weak
convergence in `W^{s,G}(Ω)` plus strong convergence in `L^{\widehat{G}_x}(Ω)` and nonpositive
`limsup` of `⟨J'_{s,G}(u_n), u_n - u⟩` implies strong convergence in `W^{s, G}(Ω)`. -/
theorem prop_s_plus_repaired_of_strong {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    {u₀ : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ
        (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) (u n))
      atTop (𝓝 (toWeakSpace ℝ
        (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) u₀)))
    (hstrong : Tendsto (fun n ↦ (u n).toMusielakOrlicz) atTop (𝓝 u₀.toMusielakOrlicz))
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop,
      fracGagliardoFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ (u n) (u n - u₀) ≤ ε) :
    Tendsto u atTop (𝓝 u₀) :=
  tendsto_of_weak_tendsto_of_limsup_fracGagliardoFDeriv_le_zero_of_tendsto_toMusielakOrlicz
    h.isGenNFunctionDensity_univ h.hg_lo h.hg_le h.hasUniformSimonenkoBounds_univ hw hstrong
    fun ε hε ↦ (hlim (ε / 2) (half_pos hε)).mono fun _ hn ↦ hn.trans_lt (half_lt_self hε)

/-- Joint modular `\eqref{2eq7}`, joint Luxemburg norm `\eqref{2eq6}`, `Remark \ref{norm}`,
`Lemma \ref{3.5}` `\eqref{equivalence}`, and `Lemma \ref{rho}`. -/
theorem joint_norm_properties {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    u.jointModular =
      musielakIntegral (diagTrace (twoPointNFunctionOfDensity a)) u (volume.restrict Ω) +
        fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω u ∧
    ((u.jointLuxemburgNorm)⁻¹ • u).jointModular ≤ 1 ∧
    (1 / 2 * ‖u‖ ≤ u.jointLuxemburgNorm ∧ u.jointLuxemburgNorm ≤ 2 * ‖u‖) ∧
    (simonenkoLower gMinus gPlus u.jointLuxemburgNorm ≤ u.jointModular ∧
      u.jointModular ≤ simonenkoUpper gMinus gPlus u.jointLuxemburgNorm) :=
  ⟨u.jointModular_def, u.jointModular_div_jointLuxemburgNorm_le_one, u.jointLuxemburgNorm_bounds,
    u.simonenkoLower_jointLuxemburgNorm_le_jointModular h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ,
    u.jointModular_le_simonenkoUpper_jointLuxemburgNorm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ⟩

/-- `Lemma \ref{lempx}` (`\cite[Lemma A.1]{M61}`, repaired): under the `1 / h₂(x)`-normalized
modular `\widehat{B}_x(t) = (h₂(x))^{-1} |t|^{h₂(x)}` from `main.tex:1247`, variable-exponent
power composition satisfies
`‖|u|^{h₁}‖_{L^{h₂}} ≤ (max 1 h₁^+)^{1 / h₂^-} (‖u‖^{h₁^-}_{L^{h₁ h₂}} + ‖u‖^{h₁^+}_{L^{h₁ h₂}})`.
-/
theorem lempx_repaired {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h₁ h₂ : X → ℝ} {h₁_lo h₁_hi h₂_lo h₂_hi : ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂)
    (hh₁_lo : 0 < h₁_lo) (hh₁_bd : ∀ x, h₁_lo ≤ h₁ x ∧ h₁ x ≤ h₁_hi)
    (hh₂_lo : 1 < h₂_lo) (hh₂_bd : ∀ x, h₂_lo ≤ h₂ x ∧ h₂ x ≤ h₂_hi)
    (hh₁₂ : 1 < h₁_lo * h₂_lo)
    [Fact (IsGenNFunction (fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)))]
    (u : MusielakOrliczSpace ℝ (fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)) μ) :
    musielakLuxemburgNorm (fun x t ↦ (h₂ x)⁻¹ * |t| ^ h₂ x)
        (fun x ↦ |u x| ^ h₁ x) μ ≤
      (max 1 h₁_hi) ^ (1 / h₂_lo) * (‖u‖ ^ h₁_lo + ‖u‖ ^ h₁_hi) :=
  norm_rpow_le_add hh₁_meas hh₂_meas hh₁_lo hh₁_bd hh₂_lo hh₂_bd hh₁₂
    (MusielakOrliczSpace.memGenMusielakOrlicz u)

/-- `Remark \ref{rempx}`: `B_x(t) = (h₂(x))^{-1} |t|^{h₂(x)}` is a generalized $N$-function
satisfying `(\mathcal{B}_f)` and scaling bounds (hence `\Delta_2`). -/
theorem rempx {X : Type*} [MeasurableSpace X] {h₂ : X → ℝ} {r_lo r_hi : ℝ}
    (hr_lo : 1 < r_lo) (hlo_hi : r_lo ≤ r_hi) (hp_meas : Measurable h₂)
    (hp_bd : ∀ x, r_lo ≤ h₂ x ∧ h₂ x ≤ r_hi) :
    IsGenNFunction (fun x t ↦ (h₂ x)⁻¹ * |t| ^ h₂ x) ∧
    HasUniformScalingBoundsOn Set.univ (fun x t ↦ (h₂ x)⁻¹ * |t| ^ h₂ x) r_lo r_hi ∧
    UniformUnitBoundsOn Set.univ (fun x t ↦ (h₂ x)⁻¹ * |t| ^ h₂ x) r_hi⁻¹ r_lo⁻¹ :=
  isGenNFunction_rpow_var hr_lo hlo_hi hp_meas hp_bd

end
end
end Papers.arxiv_2302_09073
