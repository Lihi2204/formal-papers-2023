module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Papers.arxiv_2311_04134.DynamicalClassification
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import PaperLib.Analysis.Complex.WolffDenjoy
import PaperLib.Analysis.Complex.WolffDenjoy.ErgodicRates
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Hyperbolic Step and Discrete Total Speed (`arXiv:2311.04134`)

This module formalizes the hyperbolic step of non-elliptic holomorphic self-maps of `unitDisc`
from `main.tex` (§2.2, lines 383–387), together with the discrete
total speed formula used to determine the strip width of canonical hyperbolic models:

1. **Hyperbolic step (`HolSelfMap.hyperbolicStep`)**: using the curvature-`-1` hyperbolic distance
   `2 * TauCeti.hyperbolicDist`, `φ.hyperbolicStep z` is the monotone limit
   `lim_{n → ∞} 2 * d_𝔻(φ^[n + 1] z, φ^[n] z)`.
2. **Independence of basepoint & trichotomy**: for non-elliptic `φ`, `φ.hyperbolicStep z = 0` holds
   at one point `z₀ ∈ unitDisc` iff it holds for all `z ∈ unitDisc`
   (`hyperbolicStep_eq_zero_of_exists`), giving the clean dichotomy between
   `IsPositiveHyperbolicStep` and `IsZeroHyperbolicStep`, and showing every hyperbolic self-map has
   positive hyperbolic step (`IsHyperbolic.isPositiveHyperbolicStep`).
3. **Discrete total speed (`tendsto_hyperbolicDist_iterate_div`)**: for every non-elliptic
   `φ : HolSelfMap unitDisc` and every `z : unitDisc`,
   `2 * TauCeti.hyperbolicDist (φ^[n] z) z / n → -Real.log (φ.multiplier).re`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.04134`), Section 2.2
(lines 383–387).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate UpperHalfPlane

/-! ### Auxiliary Hyperbolic-Geometry Helpers -/

private lemma uhp_dist_affine_eq (r : ℝ) {y : ℝ} (hy : 0 < y) {u v : ℂ}
    {hu : 0 < u.im} {hv : 0 < v.im}
    {hu' : 0 < ((u - (r : ℂ)) / (y : ℂ)).im}
    {hv' : 0 < ((v - (r : ℂ)) / (y : ℂ)).im} :
    dist (⟨(u - (r : ℂ)) / (y : ℂ), hu'⟩ : ℍ) ⟨(v - (r : ℂ)) / (y : ℂ), hv'⟩ =
      dist (⟨u, hu⟩ : ℍ) ⟨v, hv⟩ := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have him_u : ((u - (r : ℂ)) / (y : ℂ)).im = u.im / y := by
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
  have him_v : ((v - (r : ℂ)) / (y : ℂ)).im = v.im / y := by
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
  have hdist : dist ((u - (r : ℂ)) / (y : ℂ)) ((v - (r : ℂ)) / (y : ℂ)) = dist u v / y := by
    rw [Complex.dist_eq, Complex.dist_eq,
      show (u - (r : ℂ)) / (y : ℂ) - (v - (r : ℂ)) / (y : ℂ) = (u - v) / (y : ℂ) by ring,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le]
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq]
  congr 2
  dsimp only [UpperHalfPlane.coe_mk, UpperHalfPlane.mk_im]
  rw [him_u, him_v, hdist,
    show u.im / y * (v.im / y) = (u.im * v.im) / y ^ 2 by ring,
    Real.sqrt_div (mul_nonneg hu.le hv.le), Real.sqrt_sq hy.le]
  field_simp [hy.ne']

private lemma uhp_dist_mul_pos_eq {y : ℝ} (hy : 0 < y) {u v : ℂ}
    {hu : 0 < u.im} {hv : 0 < v.im}
    {hu' : 0 < ((y : ℂ) * u).im} {hv' : 0 < ((y : ℂ) * v).im} :
    dist (⟨(y : ℂ) * u, hu'⟩ : ℍ) ⟨(y : ℂ) * v, hv'⟩ =
      dist (⟨u, hu⟩ : ℍ) ⟨v, hv⟩ := by
  have him_u : ((y : ℂ) * u).im = y * u.im := by simp
  have him_v : ((y : ℂ) * v).im = y * v.im := by simp
  have hdist : dist ((y : ℂ) * u) ((y : ℂ) * v) = y * dist u v := by
    rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hy.le]
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq]
  congr 2
  dsimp only [UpperHalfPlane.coe_mk, UpperHalfPlane.mk_im]
  rw [him_u, him_v, hdist,
    show y * u.im * (y * v.im) = y ^ 2 * (u.im * v.im) by ring,
    Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
  field_simp [hy.ne']

private lemma cayleyAt_inv_apply {τ : ℂ} (hτ : ‖τ‖ = 1) (w : ℂ) (hw : w ∈ upperHalfPlaneSet) :
    (cayleyInvAt τ w ∈ unitDisc) ∧ cayleyAt τ (cayleyInvAt τ w) = w := by
  have hmem := (bijOn_cayleyInvAt hτ).mapsTo hw
  have hden : w + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le
  exact ⟨hmem, cayleyAt_cayleyInvAt hτ hden⟩

private lemma tendsto_cayleyAt_cobounded_of_tendsto_sphere {τ : ℂ} (hτ : ‖τ‖ = 1)
    {u : ℕ → unitDisc} (hu : Tendsto (fun n ↦ (u n : ℂ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ cayleyAt τ (u n : ℂ)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hnorm_num : Tendsto (fun n ↦ ‖τ + (u n : ℂ)‖) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n ↦ τ + (u n : ℂ)) atTop (𝓝 (τ + τ)) := tendsto_const_nhds.add hu
    have h2 : ‖τ + τ‖ = 2 := by
      rw [← two_mul, norm_mul, Complex.norm_ofNat, hτ, mul_one]
    exact h2 ▸ h1.norm
  have hnorm_den : Tendsto (fun n ↦ ‖τ - (u n : ℂ)‖) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)⟩
    · have h1 : Tendsto (fun n ↦ τ - (u n : ℂ)) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := τ)).sub hu
      simpa using h1.norm
    · have hlt := mem_unitDisc_iff.mp (u n).2
      rw [← h, hτ] at hlt
      exact lt_irrefl 1 hlt
  have hdiv : Tendsto (fun n ↦ ‖τ + (u n : ℂ)‖ / ‖τ - (u n : ℂ)‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro C
    have hgt1 : ∀ᶠ n in atTop, 1 < ‖τ + (u n : ℂ)‖ := hnorm_num (Ioi_mem_nhds one_lt_two)
    have hinv : ∀ᶠ n in atTop, max C 0 ≤ ‖τ - (u n : ℂ)‖⁻¹ :=
      (tendsto_inv_nhdsGT_zero.comp hnorm_den).eventually_ge_atTop (max C 0)
    filter_upwards [hgt1, hinv] with n hn1 hn2
    have hpos : 0 ≤ ‖τ - (u n : ℂ)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    calc C ≤ max C 0 := le_max_left _ _
      _ ≤ 1 * ‖τ - (u n : ℂ)‖⁻¹ := by linarith
      _ ≤ ‖τ + (u n : ℂ)‖ * ‖τ - (u n : ℂ)‖⁻¹ := mul_le_mul_of_nonneg_right hn1.le hpos
      _ = ‖τ + (u n : ℂ)‖ / ‖τ - (u n : ℂ)‖ := (div_eq_mul_inv _ _).symm
  refine hdiv.congr fun n ↦ ?_
  rw [show cayleyAt τ (u n : ℂ) = I * (τ + (u n : ℂ)) / (τ - (u n : ℂ)) from rfl,
    show I * (τ + (u n : ℂ)) / (τ - (u n : ℂ)) =
      I * ((τ + (u n : ℂ)) / (τ - (u n : ℂ))) by ring, norm_mul, norm_I, one_mul, norm_div]

private lemma eq_zero_of_re_nonneg_of_apply_zero {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p unitDisc) (hp0 : p 0 = 0)
    (hp_re : ∀ z ∈ unitDisc, 0 ≤ (p z).re) :
    ∀ z ∈ unitDisc, p z = 0 := by
  let q : ℂ → ℂ := fun z ↦ (1 + p z)⁻¹
  have hne : ∀ z ∈ unitDisc, 1 + p z ≠ 0 := fun z hz h0 ↦ by
    have hr := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hr
    linarith [hp_re z hz]
  have hq_diff : DifferentiableOn ℂ q unitDisc :=
    (differentiableOn_const 1 |>.add hp_diff).inv hne
  have hq_max : IsMaxOn (norm ∘ q) unitDisc 0 := fun z hz ↦ by
    change ‖(1 + p z)⁻¹‖ ≤ ‖(1 + p 0)⁻¹‖
    rw [hp0, add_zero, inv_one, norm_one, norm_inv, inv_le_one_iff₀]
    refine Or.inr ?_
    have hre1 : 1 ≤ |(1 + p z).re| := by
      rw [add_re, one_re, abs_of_nonneg (by linarith [hp_re z hz])]
      linarith [hp_re z hz]
    exact hre1.trans (Complex.abs_re_le_norm _)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    convex_unitDisc.isPreconnected isOpen_unitDisc hq_diff zero_mem_unitDisc hq_max
  intro z hz
  have hqz := hconst hz
  change (1 + p z)⁻¹ = (1 + p 0)⁻¹ at hqz
  rw [hp0, add_zero, inv_one, inv_eq_one] at hqz
  exact add_eq_left.mp hqz

private lemma differentiableOn_iterate_toComplexFun (φ : HolSelfMap unitDisc) (n : ℕ) :
    DifferentiableOn ℂ (φ.toComplexFun^[n]) unitDisc := by
  induction n with
  | zero => exact differentiableOn_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact φ.differentiableOn_toComplexFun.comp ih (φ.mapsTo_toComplexFun.iterate k)

/-! ### Hyperbolic Step Definitions & Basepoint Independence -/

namespace HolSelfMap

/-- The **hyperbolic step** of `φ : HolSelfMap unitDisc` at `z : unitDisc`, defined as the
monotone limit `lim_{n → ∞} 2 * TauCeti.hyperbolicDist (φ^[n + 1] z) (φ^[n] z)` in the
curvature-`-1` hyperbolic metric matching `UpperHalfPlane.dist`. -/
@[expose] def hyperbolicStep (φ : HolSelfMap unitDisc) (z : unitDisc) : ℝ :=
  ⨅ n : ℕ, 2 * TauCeti.hyperbolicDist ((φ^[n + 1] z : unitDisc) : ℂ)
    ((φ^[n] z : unitDisc) : ℂ)

lemma antitone_two_mul_hyperbolicDist_iterate (φ : HolSelfMap unitDisc) (z : unitDisc) :
    Antitone (fun n : ℕ ↦ 2 * TauCeti.hyperbolicDist ((φ^[n + 1] z : unitDisc) : ℂ)
      ((φ^[n] z : unitDisc) : ℂ)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h := Complex.hyperbolicDist_iterate_antitone
    φ.differentiableOn_toComplexFun φ.mapsTo_toComplexFun z.2 (Nat.le_succ n)
  simpa only [iterate_toComplexFun_eq] using h

lemma hyperbolicStep_nonneg (φ : HolSelfMap unitDisc) (z : unitDisc) :
    0 ≤ φ.hyperbolicStep z := by
  refine le_ciInf fun n ↦ ?_
  exact mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)

lemma hyperbolicStep_le_iterate (φ : HolSelfMap unitDisc) (z : unitDisc) (n : ℕ) :
    φ.hyperbolicStep z ≤
      2 * TauCeti.hyperbolicDist ((φ^[n + 1] z : unitDisc) : ℂ) ((φ^[n] z : unitDisc) : ℂ) := by
  refine ciInf_le ⟨0, ?_⟩ n
  rintro _ ⟨m, rfl⟩
  exact mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)

theorem tendsto_hyperbolicStep (φ : HolSelfMap unitDisc) (z : unitDisc) :
    Tendsto (fun n : ℕ ↦
      2 * TauCeti.hyperbolicDist ((φ^[n + 1] z : unitDisc) : ℂ) ((φ^[n] z : unitDisc) : ℂ))
      atTop (𝓝 (φ.hyperbolicStep z)) := by
  refine tendsto_atTop_ciInf (antitone_two_mul_hyperbolicDist_iterate φ z) ?_
  exact ⟨0, by rintro _ ⟨n, rfl⟩; exact mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)⟩

/-- A non-elliptic self-map `φ : HolSelfMap unitDisc` is of **positive hyperbolic step** if
`0 < φ.hyperbolicStep z` for every `z : unitDisc`. -/
@[expose] def IsPositiveHyperbolicStep (φ : HolSelfMap unitDisc) : Prop :=
  φ.IsNonElliptic ∧ ∀ z : unitDisc, 0 < φ.hyperbolicStep z

/-- A non-elliptic self-map `φ : HolSelfMap unitDisc` is of **zero hyperbolic step** if
`φ.hyperbolicStep z = 0` for every `z : unitDisc`. -/
@[expose] def IsZeroHyperbolicStep (φ : HolSelfMap unitDisc) : Prop :=
  φ.IsNonElliptic ∧ ∀ z : unitDisc, φ.hyperbolicStep z = 0

lemma isPositiveHyperbolicStep_def (φ : HolSelfMap unitDisc) :
    φ.IsPositiveHyperbolicStep ↔ φ.IsNonElliptic ∧ ∀ z : unitDisc, 0 < φ.hyperbolicStep z :=
  Iff.rfl

lemma isZeroHyperbolicStep_def (φ : HolSelfMap unitDisc) :
    φ.IsZeroHyperbolicStep ↔ φ.IsNonElliptic ∧ ∀ z : unitDisc, φ.hyperbolicStep z = 0 :=
  Iff.rfl

/-- If a non-elliptic holomorphic self-map `φ` of `unitDisc` has zero hyperbolic step at one
point `z₀`, then it has zero hyperbolic step everywhere on `unitDisc` (`Abate2, Corollary 4.6.9`).
-/
theorem hyperbolicStep_eq_zero_of_exists {φ : HolSelfMap unitDisc}
    (hφ : φ.IsNonElliptic) {z₀ : unitDisc} (hz₀ : φ.hyperbolicStep z₀ = 0)
    (z : unitDisc) : φ.hyperbolicStep z = 0 := by
  classical
  have hτ : ‖φ.denjoyWolffPoint‖ = 1 := hφ.norm_denjoyWolffPoint
  set τ : ℂ := φ.denjoyWolffPoint
  let Cτ : ℂ → ℂ := cayleyAt τ
  let Cτ_inv : ℂ → ℂ := cayleyInvAt τ
  let g : ℂ → ℂ := fun w ↦ Cτ (φ.toComplexFun (Cτ_inv w))
  have hCτ_diff : DifferentiableOn ℂ Cτ unitDisc := differentiableOn_cayleyAt hτ
  have hCτ_inv_diff : DifferentiableOn ℂ Cτ_inv upperHalfPlaneSet := differentiableOn_cayleyInvAt τ
  have hCτ_maps : MapsTo Cτ unitDisc upperHalfPlaneSet := (bijOn_cayleyAt hτ).mapsTo
  have hCτ_inv_maps : MapsTo Cτ_inv upperHalfPlaneSet unitDisc := (bijOn_cayleyInvAt hτ).mapsTo
  have hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet :=
    hCτ_diff.comp (φ.differentiableOn_toComplexFun.comp hCτ_inv_diff hCτ_inv_maps)
      (φ.mapsTo_toComplexFun.comp hCτ_inv_maps)
  have hg_maps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet :=
    hCτ_maps.comp (φ.mapsTo_toComplexFun.comp hCτ_inv_maps)
  have hg_it : ∀ w (hw : w ∈ upperHalfPlaneSet), ∀ n : ℕ,
      g^[n] w = Cτ ((φ^[n] ⟨Cτ_inv w, hCτ_inv_maps hw⟩ : unitDisc) : ℂ) := by
    intro w hw n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact (cayleyAt_inv_apply hτ w hw).2.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      dsimp only [g, Cτ, Cτ_inv]
      have hu_mem : ((φ^[n] ⟨cayleyInvAt τ w, hCτ_inv_maps hw⟩ : unitDisc) : ℂ) ∈ unitDisc :=
        (φ^[n] ⟨cayleyInvAt τ w, hCτ_inv_maps hw⟩).2
      rw [cayleyInvAt_cayleyAt hτ hu_mem, φ.toComplexFun_apply]
  have hg_cob : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ g^[n] w) atTop (cobounded ℂ) := by
    intro w hw
    have ht := tendsto_cayleyAt_cobounded_of_tendsto_sphere hτ
      (hφ.tendsto_iterate ⟨Cτ_inv w, hCτ_inv_maps hw⟩)
    exact ht.congr fun n ↦ (hg_it w hw n).symm
  have hg_im_le : ∀ w ∈ upperHalfPlaneSet, w.im ≤ (g w).im := fun w hw ↦
    Complex.uhp_im_le_of_tendsto_cobounded hg_diff hg_maps hg_cob hw
  let a : ℕ → ℂ := fun n ↦ Cτ ((φ^[n] z₀ : unitDisc) : ℂ)
  have ha_mem : ∀ n : ℕ, a n ∈ upperHalfPlaneSet := fun n ↦ hCτ_maps (φ^[n] z₀).2
  have ha_succ : ∀ n : ℕ, g (a n) = a (n + 1) := fun n ↦ by
    dsimp only [g, a, Cτ, Cτ_inv]
    rw [cayleyInvAt_cayleyAt hτ (φ^[n] z₀).2, φ.toComplexFun_apply, Function.iterate_succ_apply']
  let A : ℕ → ℂ → ℂ := fun n w ↦ (w - ((a n).re : ℂ)) / ((a n).im : ℂ)
  let Ainv : ℕ → ℂ → ℂ := fun n w ↦ ((a n).im : ℂ) * w + ((a n).re : ℂ)
  have hA_im : ∀ n w, 0 < w.im → 0 < (A n w).im := fun n w hw ↦ by
    dsimp only [A]
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
    exact div_pos hw (ha_mem n)
  have hAinv_im : ∀ n w, 0 < w.im → 0 < (Ainv n w).im := fun n w hw ↦ by
    dsimp only [Ainv]
    rw [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ofReal_im, add_zero]
    exact mul_pos (ha_mem n) hw
  let ψ : ℕ → ℂ → ℂ := fun n w ↦ A n (g (Ainv n w))
  have hψ_diff : ∀ n : ℕ, DifferentiableOn ℂ (ψ n) upperHalfPlaneSet := fun n ↦ by
    have hA_diff : DifferentiableOn ℂ (A n) upperHalfPlaneSet :=
      (differentiableOn_id.sub (differentiableOn_const _)).div_const _
    have hAi_diff : DifferentiableOn ℂ (Ainv n) upperHalfPlaneSet :=
      ((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)
    exact hA_diff.comp (hg_diff.comp hAi_diff fun w hw ↦ hAinv_im n w hw)
      fun w hw ↦ hg_maps (hAinv_im n w hw)
  have hψ_maps : ∀ n : ℕ, MapsTo (ψ n) upperHalfPlaneSet upperHalfPlaneSet := fun n w hw ↦
    hA_im n _ (hg_maps (hAinv_im n w hw))
  have hψ_im_le : ∀ n : ℕ, ∀ w ∈ upperHalfPlaneSet, w.im ≤ (ψ n w).im := fun n w hw ↦ by
    have h1 := hg_im_le (Ainv n w) (hAinv_im n w hw)
    have hAi_im : (Ainv n w).im = (a n).im * w.im := by
      dsimp only [Ainv]
      simp
    have hψ_im : (ψ n w).im = (g (Ainv n w)).im / (a n).im := by
      dsimp only [ψ, A]
      rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
    rw [hAi_im] at h1
    rw [hψ_im, le_div_iff₀ (ha_mem n)]
    linarith
  have hψI_dist : Tendsto (fun n : ℕ ↦
      dist (⟨ψ n I, hψ_maps n (by simp)⟩ : ℍ) ⟨I, by simp⟩) atTop (𝓝 0) := by
    have hstep0 := tendsto_hyperbolicStep φ z₀
    rw [hz₀] at hstep0
    refine hstep0.congr fun n ↦ ?_
    rw [← dist_upperHalfPlane_cayleyAt hτ (φ^[n + 1] z₀).2 (φ^[n] z₀).2]
    have hA_a : A n (a n) = I := by
      have him0 : ((a n).im : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mem_upperHalfPlaneSet_iff.mp (ha_mem n)).ne'
      dsimp only [A]
      rw [div_eq_iff him0]
      apply Complex.ext <;> simp
    have hAinv_I : Ainv n I = a n := by
      dsimp only [Ainv]
      apply Complex.ext <;> simp
    have hψI_eq : ψ n I = A n (a (n + 1)) := by
      dsimp only [ψ]
      rw [hAinv_I, ha_succ n]
    have hdist_eq : dist (⟨ψ n I, hψ_maps n (by simp)⟩ : ℍ) ⟨I, by simp⟩ =
        dist (⟨a (n + 1), ha_mem (n + 1)⟩ : ℍ) ⟨a n, ha_mem n⟩ := by
      have h1 : (⟨ψ n I, hψ_maps n (by simp)⟩ : ℍ) =
          ⟨A n (a (n + 1)), hA_im n _ (ha_mem (n + 1))⟩ := UpperHalfPlane.ext hψI_eq
      have h2 : (⟨I, by simp⟩ : ℍ) = ⟨A n (a n), hA_im n _ (ha_mem n)⟩ :=
        UpperHalfPlane.ext hA_a.symm
      rw [h1, h2]
      exact uhp_dist_affine_eq ((a n).re) (ha_mem n)
    rw [hdist_eq]
  have hψI_lim : Tendsto (fun n : ℕ ↦ ψ n I) atTop (𝓝 I) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hexp : Tendsto (fun n : ℕ ↦
        Real.exp (dist (⟨ψ n I, hψ_maps n (by simp)⟩ : ℍ) ⟨I, by simp⟩) - 1)
        atTop (𝓝 0) := by
      have h0 := ((Real.continuous_exp.tendsto 0).comp hψI_dist).sub_const 1
      rwa [Real.exp_zero, sub_self] at h0
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hexp
    have hle := UpperHalfPlane.dist_coe_le (⟨ψ n I, hψ_maps n (by simp)⟩ : ℍ) ⟨I, by simp⟩
    have hI : (⟨I, by simp⟩ : ℍ).im = 1 := by change I.im = 1; simp
    change dist (ψ n I) I ≤ (⟨I, by simp⟩ : ℍ).im *
      (Real.exp (dist (⟨ψ n I, hψ_maps n (by simp)⟩ : ℍ) ⟨I, by simp⟩) - 1) at hle
    rwa [hI, one_mul] at hle
  let Fn : ℕ → HolMap unitDisc Set.univ := fun n ↦
    HolMap.mkOfMapsTo
      ((differentiableOn_cayleyInvAt 1).comp
        ((hψ_diff n).comp (differentiableOn_cayleyAt norm_one) (bijOn_cayleyAt norm_one).mapsTo)
        ((hψ_maps n).comp (bijOn_cayleyAt norm_one).mapsTo))
      (fun u hu ↦ mem_univ _)
  have hFn_val : ∀ n : ℕ, ∀ u ∈ unitDisc,
      (Fn n).toComplexFun u = cayleyInvAt 1 (ψ n (cayleyAt 1 u)) := fun n u hu ↦ by
    rw [(Fn n).toComplexFun_apply_of_mem hu]
    rfl
  have hFn_mem : ∀ n : ℕ, ∀ u ∈ unitDisc, (Fn n).toComplexFun u ∈ unitDisc := fun n u hu ↦ by
    rw [hFn_val n u hu]
    exact (bijOn_cayleyInvAt norm_one).mapsTo
      (hψ_maps n ((bijOn_cayleyAt norm_one).mapsTo hu))
  have hFn_bd : TauCeti.IsLocallyBoundedOn (fun n ↦ (Fn n).toComplexFun) unitDisc :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n v hv ↦
      (mem_unitDisc_iff.mp (hFn_mem n v hv)).le
  obtain ⟨p, G, hp_mono, hp_conv⟩ :=
    HolMap.exists_subseq_tendsto_of_isLocallyBoundedOn isOpen_unitDisc Fn hFn_bd
  have hp_unif : TendstoLocallyUniformlyOn (fun k ↦ (Fn (p k)).toComplexFun)
      G.toComplexFun atTop unitDisc :=
    (HolMap.tendsto_holMap_iff_tendstoLocallyUniformlyOn isOpen_unitDisc).mp hp_conv
  let wseq : ℕ → ℂ := fun n ↦ A n (Cτ ((φ^[n] z : unitDisc) : ℂ))
  have hwseq_mem : ∀ n : ℕ, wseq n ∈ upperHalfPlaneSet := fun n ↦
    hA_im n _ (hCτ_maps (φ^[n] z).2)
  let useq : ℕ → ℂ := fun n ↦ cayleyInvAt 1 (wseq n)
  let R : ℝ := 2 * TauCeti.hyperbolicDist (z : ℂ) (z₀ : ℂ)
  have hR_nonneg : 0 ≤ R := mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)
  have huseq_mem : ∀ n : ℕ, useq n ∈ unitDisc := fun n ↦
    (bijOn_cayleyInvAt norm_one).mapsTo (hwseq_mem n)
  have huseq_bd : ∀ n : ℕ, useq n ∈ closedBall (0 : ℂ) (Real.tanh (R / 2)) := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    have hdist_u : 2 * TauCeti.hyperbolicDist (useq n) 0 =
        dist (⟨wseq n, hwseq_mem n⟩ : ℍ) ⟨I, by simp⟩ := by
      have hc0 : cayleyAt 1 0 = I := by change I * (1 + 0) / (1 - 0) = I; simp
      have hc1 : cayleyAt 1 (useq n) = wseq n := (cayleyAt_inv_apply norm_one _ (hwseq_mem n)).2
      rw [← dist_upperHalfPlane_cayleyAt norm_one (huseq_mem n) zero_mem_unitDisc]
      congr 1 <;> exact UpperHalfPlane.ext (by first | exact hc1 | exact hc0)
    have hdist_le : dist (⟨wseq n, hwseq_mem n⟩ : ℍ) ⟨I, by simp⟩ ≤ R := by
      have hA_a : A n (a n) = I := by
        have him0 : ((a n).im : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mem_upperHalfPlaneSet_iff.mp (ha_mem n)).ne'
        dsimp only [A]
        rw [div_eq_iff him0]
        apply Complex.ext <;> simp
      have heq1 : dist (⟨wseq n, hwseq_mem n⟩ : ℍ) ⟨I, by simp⟩ =
          dist (⟨Cτ ((φ^[n] z : unitDisc) : ℂ), hCτ_maps (φ^[n] z).2⟩ : ℍ)
            ⟨a n, ha_mem n⟩ := by
        have h2 : (⟨I, by simp⟩ : ℍ) = ⟨A n (a n), hA_im n _ (ha_mem n)⟩ :=
          UpperHalfPlane.ext hA_a.symm
        rw [h2]
        exact uhp_dist_affine_eq ((a n).re) (ha_mem n)
      rw [heq1, dist_upperHalfPlane_cayleyAt hτ (φ^[n] z).2 (φ^[n] z₀).2]
      have hsp := TauCeti.hyperbolicDist_map_le (differentiableOn_iterate_toComplexFun φ n)
        (φ.mapsTo_toComplexFun.iterate n) z.2 z₀.2
      rw [iterate_toComplexFun_eq, iterate_toComplexFun_eq] at hsp
      linarith
    have hart : Real.artanh ‖useq n‖ ≤ R / 2 := by
      have h1 := hdist_le
      rw [← hdist_u, TauCeti.hyperbolicDist_zero_right] at h1
      linarith
    have htanh := Real.tanh_strictMono.monotone hart
    rwa [Real.tanh_artanh ⟨by linarith [norm_nonneg (useq n)],
      mem_unitDisc_iff.mp (huseq_mem n)⟩] at htanh
  have hcomp_cl : IsCompact (closedBall (0 : ℂ) (Real.tanh (R / 2))) := isCompact_closedBall _ _
  obtain ⟨u_lim, hu_cl, q, hq_mono, hq_lim⟩ :=
    hcomp_cl.tendsto_subseq fun k ↦ huseq_bd (p k)
  have hu_mem : u_lim ∈ unitDisc := by
    rw [mem_unitDisc_iff]
    exact (mem_closedBall_zero_iff.mp hu_cl).trans_lt (Real.tanh_lt_one _)
  let r : ℕ → ℕ := p ∘ q
  have hr_unif : TendstoLocallyUniformlyOn (fun k ↦ (Fn (r k)).toComplexFun)
      G.toComplexFun atTop unitDisc :=
    (HolMap.tendsto_holMap_iff_tendstoLocallyUniformlyOn isOpen_unitDisc).mp
      (hp_conv.comp hq_mono.tendsto_atTop)
  have hG_norm_le : ∀ u ∈ unitDisc, ‖G.toComplexFun u‖ ≤ 1 := fun u hu ↦ by
    have hlim := hr_unif.tendsto_at hu
    exact le_of_tendsto hlim.norm
      (Eventually.of_forall fun k ↦ (mem_unitDisc_iff.mp (hFn_mem (r k) u hu)).le)
  have hG0 : G.toComplexFun 0 = 0 := by
    have hlim := hr_unif.tendsto_at zero_mem_unitDisc
    have hFn0 : Tendsto (fun k ↦ (Fn (r k)).toComplexFun 0) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ cayleyInvAt 1 (ψ (r k) I)) atTop (𝓝 (cayleyInvAt 1 I)) := by
        have hc_inv : ContinuousAt (cayleyInvAt 1) I :=
          (hasDerivAt_cayleyInvAt (τ := 1) (w := I) (by simp)).continuousAt
        exact hc_inv.tendsto.comp (hψI_lim.comp (hp_mono.comp hq_mono).tendsto_atTop)
      have hc0 : cayleyAt 1 0 = I := by change I * (1 + 0) / (1 - 0) = I; simp
      have hci0 : cayleyInvAt 1 I = 0 := by change 1 * (I - I) / (I + I) = 0; simp
      rw [hci0] at h1
      refine h1.congr fun k ↦ ?_
      rw [hFn_val (r k) 0 zero_mem_unitDisc, hc0]
    exact tendsto_nhds_unique hlim hFn0
  have hG_mem : ∀ u ∈ unitDisc, G.toComplexFun u ∈ unitDisc := fun u hu ↦ by
    rw [mem_unitDisc_iff]
    rcases (hG_norm_le u hu).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hmax : IsMaxOn (norm ∘ G.toComplexFun) unitDisc u := fun v hv ↦ by
        change ‖G.toComplexFun v‖ ≤ ‖G.toComplexFun u‖
        rw [heq]
        exact hG_norm_le v hv
      have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        convex_unitDisc.isPreconnected isOpen_unitDisc G.differentiableOn_toComplexFun hu hmax
      have h0 := hc zero_mem_unitDisc
      rw [Function.const_apply, hG0] at h0
      have := congrArg norm h0
      rw [norm_zero, heq] at this
      exact one_ne_zero this.symm
  let P : ℂ → ℂ := fun u ↦ I⁻¹ * (cayleyAt 1 (G.toComplexFun u) - cayleyAt 1 u)
  have hP_diff : DifferentiableOn ℂ P unitDisc :=
    (differentiableOn_const _).mul
      (((differentiableOn_cayleyAt norm_one).comp G.differentiableOn_toComplexFun hG_mem).sub
        (differentiableOn_cayleyAt norm_one))
  have hP0 : P 0 = 0 := by
    simp only [P, hG0, sub_self, mul_zero]
  have hP_re : ∀ u ∈ unitDisc, 0 ≤ (P u).re := fun u hu ↦ by
    have him_eq : (P u).re = (cayleyAt 1 (G.toComplexFun u)).im - (cayleyAt 1 u).im := by
      dsimp only [P]
      rw [inv_I, show (-I) * (cayleyAt 1 (G.toComplexFun u) - cayleyAt 1 u) =
        -(I * (cayleyAt 1 (G.toComplexFun u) - cayleyAt 1 u)) by ring,
        neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg, sub_im]
    rw [him_eq, sub_nonneg]
    have him_k : ∀ k : ℕ, (cayleyAt 1 u).im ≤ (cayleyAt 1 ((Fn (r k)).toComplexFun u)).im :=
      fun k ↦ by
        rw [hFn_val (r k) u hu,
          (cayleyAt_inv_apply norm_one _ (hψ_maps (r k) ((bijOn_cayleyAt norm_one).mapsTo hu))).2]
        exact hψ_im_le (r k) (cayleyAt 1 u) ((bijOn_cayleyAt norm_one).mapsTo hu)
    have hc_at : ContinuousAt (cayleyAt 1) (G.toComplexFun u) :=
      (differentiableOn_cayleyAt norm_one).continuousOn.continuousAt
        (isOpen_unitDisc.mem_nhds (hG_mem u hu))
    have hlim_im : Tendsto (fun k ↦ (cayleyAt 1 ((Fn (r k)).toComplexFun u)).im)
        atTop (𝓝 (cayleyAt 1 (G.toComplexFun u)).im) :=
      (Complex.continuous_im.tendsto _).comp (hc_at.tendsto.comp (hr_unif.tendsto_at hu))
    exact ge_of_tendsto hlim_im (Eventually.of_forall him_k)
  have hP_zero := eq_zero_of_re_nonneg_of_apply_zero hP_diff hP0 hP_re
  have hG_id : ∀ u ∈ unitDisc, G.toComplexFun u = u := fun u hu ↦ by
    have h1 := hP_zero u hu
    dsimp only [P] at h1
    have hsub0 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (inv_ne_zero I_ne_zero))
    exact (bijOn_cayleyAt norm_one).injOn (hG_mem u hu) hu hsub0
  have hcomp_lim : Tendsto (fun k ↦ (Fn (r k)).toComplexFun (useq (r k)))
      atTop (𝓝 u_lim) := by
    have hcont : ContinuousWithinAt G.toComplexFun unitDisc u_lim :=
      G.continuousOn_toComplexFun u_lim hu_mem
    have hu_nhds : Tendsto (fun k ↦ useq (r k)) atTop (𝓝[unitDisc] u_lim) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
        (Eventually.of_forall fun k ↦ huseq_mem (r k))
    have htc := hr_unif.tendsto_comp hcont hu_mem hu_nhds
    rwa [hG_id u_lim hu_mem] at htc
  have hdist_lim : Tendsto (fun k ↦
      TauCeti.hyperbolicDist ((Fn (r k)).toComplexFun (useq (r k))) (useq (r k)))
      atTop (𝓝 0) :=
    Complex.hyperbolicDist_iterate_tendsto_zero_of_tendsto_interior hu_mem hcomp_lim hq_lim
  have hstep_sub : Tendsto (fun k ↦
      2 * TauCeti.hyperbolicDist ((φ^[r k + 1] z : unitDisc) : ℂ) ((φ^[r k] z : unitDisc) : ℂ))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦
        2 * TauCeti.hyperbolicDist ((Fn (r k)).toComplexFun (useq (r k))) (useq (r k)))
        atTop (𝓝 0) := by
      have h0 := hdist_lim.const_mul 2
      rwa [mul_zero] at h0
    refine h2.congr fun k ↦ ?_
    set n : ℕ := r k
    have hFu_val : (Fn n).toComplexFun (useq n) = cayleyInvAt 1 (ψ n (wseq n)) := by
      rw [hFn_val n (useq n) (huseq_mem n), (cayleyAt_inv_apply norm_one _ (hwseq_mem n)).2]
    rw [← dist_upperHalfPlane_cayleyAt norm_one (hFn_mem n (useq n) (huseq_mem n)) (huseq_mem n),
      ← dist_upperHalfPlane_cayleyAt hτ (φ^[n + 1] z).2 (φ^[n] z).2]
    have hc1 : cayleyAt 1 ((Fn n).toComplexFun (useq n)) = ψ n (wseq n) := by
      rw [hFu_val]
      exact (cayleyAt_inv_apply norm_one _ (hψ_maps n (hwseq_mem n))).2
    have hc2 : cayleyAt 1 (useq n) = wseq n :=
      (cayleyAt_inv_apply norm_one _ (hwseq_mem n)).2
    have hAinv_w : Ainv n (wseq n) = Cτ ((φ^[n] z : unitDisc) : ℂ) := by
      have him0 : ((a n).im : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mem_upperHalfPlaneSet_iff.mp (ha_mem n)).ne'
      dsimp only [Ainv, wseq, A]
      field_simp [him0]
      ring
    have hψ_w : ψ n (wseq n) = A n (Cτ ((φ^[n + 1] z : unitDisc) : ℂ)) := by
      dsimp only [ψ]
      rw [hAinv_w]
      dsimp only [g, Cτ, Cτ_inv]
      rw [cayleyInvAt_cayleyAt hτ (φ^[n] z).2, φ.toComplexFun_apply, Function.iterate_succ_apply']
    have h1 : dist (⟨cayleyAt 1 ((Fn n).toComplexFun (useq n)),
        (bijOn_cayleyAt norm_one).mapsTo (hFn_mem n (useq n) (huseq_mem n))⟩ : ℍ)
        ⟨cayleyAt 1 (useq n), (bijOn_cayleyAt norm_one).mapsTo (huseq_mem n)⟩ =
        dist (⟨A n (Cτ ((φ^[n + 1] z : unitDisc) : ℂ)),
          hA_im n _ (hCτ_maps (φ^[n + 1] z).2)⟩ : ℍ)
          ⟨A n (Cτ ((φ^[n] z : unitDisc) : ℂ)), hA_im n _ (hCτ_maps (φ^[n] z).2)⟩ := by
      congr 1 <;> exact UpperHalfPlane.ext (by first | exact hc1.trans hψ_w | exact hc2)
    rw [h1]
    have haff := uhp_dist_affine_eq ((a n).re) (ha_mem n)
      (u := Cτ ((φ^[n + 1] z : unitDisc) : ℂ)) (v := Cτ ((φ^[n] z : unitDisc) : ℂ))
      (hu := hCτ_maps (φ^[n + 1] z).2) (hv := hCτ_maps (φ^[n] z).2)
      (hu' := hA_im n _ (hCτ_maps (φ^[n + 1] z).2)) (hv' := hA_im n _ (hCτ_maps (φ^[n] z).2))
    dsimp only [A, Cτ] at haff ⊢
    exact haff
  have hle0 : φ.hyperbolicStep z ≤ 0 :=
    ge_of_tendsto hstep_sub (Eventually.of_forall fun k ↦ φ.hyperbolicStep_le_iterate z (r k))
  exact le_antisymm hle0 (φ.hyperbolicStep_nonneg z)

theorem isPositiveHyperbolicStep_iff_exists {φ : HolSelfMap unitDisc} :
    φ.IsPositiveHyperbolicStep ↔ φ.IsNonElliptic ∧ ∃ z : unitDisc, 0 < φ.hyperbolicStep z := by
  constructor
  · rintro ⟨hφ, hz⟩
    exact ⟨hφ, ⟨0, zero_mem_unitDisc⟩, hz ⟨0, zero_mem_unitDisc⟩⟩
  · rintro ⟨hφ, z₀, hz₀⟩
    refine ⟨hφ, fun z ↦ ?_⟩
    exact (φ.hyperbolicStep_nonneg z).lt_of_ne' fun h0 ↦
      hz₀.ne' (hyperbolicStep_eq_zero_of_exists hφ h0 z₀)

theorem isZeroHyperbolicStep_iff_exists {φ : HolSelfMap unitDisc} :
    φ.IsZeroHyperbolicStep ↔ φ.IsNonElliptic ∧ ∃ z : unitDisc, φ.hyperbolicStep z = 0 := by
  constructor
  · rintro ⟨hφ, hz⟩
    exact ⟨hφ, ⟨0, zero_mem_unitDisc⟩, hz ⟨0, zero_mem_unitDisc⟩⟩
  · rintro ⟨hφ, z₀, hz₀⟩
    exact ⟨hφ, hyperbolicStep_eq_zero_of_exists hφ hz₀⟩

lemma IsNonElliptic.positiveHyperbolicStep_or_zeroHyperbolicStep {φ : HolSelfMap unitDisc}
    (hφ : φ.IsNonElliptic) :
    (φ.IsPositiveHyperbolicStep ∨ φ.IsZeroHyperbolicStep) ∧
      ¬ (φ.IsPositiveHyperbolicStep ∧ φ.IsZeroHyperbolicStep) := by
  refine ⟨?_, fun ⟨hp, hz⟩ ↦ (hp.2 ⟨0, zero_mem_unitDisc⟩).ne' (hz.2 ⟨0, zero_mem_unitDisc⟩)⟩
  by_cases hex : ∃ z₀ : unitDisc, φ.hyperbolicStep z₀ = 0
  · exact Or.inr (isZeroHyperbolicStep_iff_exists.mpr ⟨hφ, hex⟩)
  · push Not at hex
    exact Or.inl ⟨hφ, fun z ↦ (φ.hyperbolicStep_nonneg z).lt_of_ne' (hex z)⟩

lemma IsHyperbolic.isPositiveHyperbolicStep {φ : HolSelfMap unitDisc} (hφ : φ.IsHyperbolic) :
    φ.IsPositiveHyperbolicStep := by
  obtain ⟨hne, hlt⟩ := hφ
  obtain ⟨hδ0, hδ1, _, hmeq⟩ := multiplier_spec_of_isNonElliptic hne
  have hang := hasAngularDerivAt_multiplier_of_isNonElliptic hne
  rw [hmeq] at hang
  obtain ⟨c, hc0, hc⟩ := (Complex.hasAngularDerivAt_lt_one_iff_exists_le_hyperbolicDist
    φ.differentiableOn_toComplexFun φ.mapsTo_toComplexFun hne.norm_denjoyWolffPoint
    hδ0 hδ1 hang).mp hlt
  refine ⟨hne, fun z ↦ hc0.trans_le (le_ciInf fun n ↦ ?_)⟩
  have hcm := hc ((φ^[n] z : unitDisc) : ℂ) (φ^[n] z).2
  simpa only [φ.toComplexFun_apply, Function.iterate_succ_apply'] using hcm

/-! ### Discrete Total Speed Theorem -/

private lemma cayleyAt_mul_radius_eq {τ : ℂ} (hτ : ‖τ‖ = 1) {r : ℝ}
    (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    cayleyAt τ ((r : ℂ) * τ) = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  change I * (τ + (r : ℂ) * τ) / (τ - (r : ℂ) * τ) = (((1 + r) / (1 - r) : ℝ) : ℂ) * I
  rw [show τ + (r : ℂ) * τ = τ * (1 + r) by ring,
    show τ - (r : ℂ) * τ = τ * (1 - r) by ring]
  push_cast
  field_simp [hτ0, h1r]

theorem tendsto_hyperbolicDist_iterate_div {φ : HolSelfMap unitDisc}
    (hφ : φ.IsNonElliptic) (z : unitDisc) :
    Tendsto (fun n : ℕ ↦
      (2 * TauCeti.hyperbolicDist ((φ^[n] z : unitDisc) : ℂ) (z : ℂ)) / (n : ℝ))
      atTop (𝓝 (-Real.log (φ.multiplier).re)) := by
  set δ : ℝ := (φ.multiplier).re
  set τ : ℂ := φ.denjoyWolffPoint
  have hτ : ‖τ‖ = 1 := hφ.norm_denjoyWolffPoint
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  obtain ⟨hδ0, hδ1, _, hmeq⟩ := multiplier_spec_of_isNonElliptic hφ
  have hang := hasAngularDerivAt_multiplier_of_isNonElliptic hφ
  rw [hmeq] at hang
  have hlower : ∀ n : ℕ, 1 ≤ n →
      -Real.log δ ≤ (2 * TauCeti.hyperbolicDist ((φ^[n] z : unitDisc) : ℂ) (z : ℂ)) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hhor := Complex.horocycleRatio_iterate_le_of_hasAngularDerivAt
      φ.differentiableOn_toComplexFun φ.mapsTo_toComplexFun hδ0.le hang z.2 n
    rw [iterate_toComplexFun_eq] at hhor
    set u_n : unitDisc := φ^[n] z
    have h1u : 0 < 1 - ‖(u_n : ℂ)‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_unitDisc_iff.mp u_n.2)
    have h1z : 0 < 1 - ‖(z : ℂ)‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_unitDisc_iff.mp z.2)
    have hτu : 0 < ‖τ - (u_n : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦ by
      have := mem_unitDisc_iff.mp u_n.2
      rw [← sub_eq_zero.mp h0, hτ] at this
      exact lt_irrefl 1 this) 2
    have hτz : 0 < ‖τ - (z : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦ by
      have := mem_unitDisc_iff.mp z.2
      rw [← sub_eq_zero.mp h0, hτ] at this
      exact lt_irrefl 1 this) 2
    have him_ge : δ⁻¹ ^ n * (cayleyAt τ z).im ≤ (cayleyAt τ u_n).im := by
      rw [im_cayleyAt hτ, im_cayleyAt hτ, mul_div_assoc', div_le_div_iff₀ hτz hτu]
      have hhor' : ‖τ - (u_n : ℂ)‖ ^ 2 / (1 - ‖(u_n : ℂ)‖ ^ 2) ≤
          (δ ^ n * ‖τ - (z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2) := by
        simpa only [mul_div_assoc'] using hhor
      rw [div_le_div_iff₀ h1u h1z] at hhor'
      have hδn : 0 < δ ^ n := pow_pos hδ0 n
      calc δ⁻¹ ^ n * (1 - ‖(z : ℂ)‖ ^ 2) * ‖τ - (u_n : ℂ)‖ ^ 2
          = (δ ^ n)⁻¹ * (‖τ - (u_n : ℂ)‖ ^ 2 * (1 - ‖(z : ℂ)‖ ^ 2)) := by
            rw [inv_pow]; ring
        _ ≤ (δ ^ n)⁻¹ * (δ ^ n * ‖τ - (z : ℂ)‖ ^ 2 * (1 - ‖(u_n : ℂ)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hhor' (inv_pos.mpr hδn).le
        _ = (1 - ‖(u_n : ℂ)‖ ^ 2) * ‖τ - (z : ℂ)‖ ^ 2 := by field_simp [hδn.ne']
    have hlog_le : (n : ℝ) * (-Real.log δ) ≤
        Real.log (cayleyAt τ u_n).im - Real.log (cayleyAt τ z).im := by
      rw [← Real.log_inv δ, ← Real.log_pow δ⁻¹ n,
        ← Real.log_div (mem_upperHalfPlaneSet_iff.mp ((bijOn_cayleyAt hτ).mapsTo u_n.2)).ne'
          (mem_upperHalfPlaneSet_iff.mp ((bijOn_cayleyAt hτ).mapsTo z.2)).ne']
      exact Real.log_le_log (pow_pos (inv_pos.mpr hδ0) n)
        ((le_div_iff₀ (mem_upperHalfPlaneSet_iff.mp ((bijOn_cayleyAt hτ).mapsTo z.2))).mpr him_ge)
    have hdl := UpperHalfPlane.dist_log_im_le
      (⟨cayleyAt τ u_n, (bijOn_cayleyAt hτ).mapsTo u_n.2⟩ : ℍ)
      ⟨cayleyAt τ z, (bijOn_cayleyAt hτ).mapsTo z.2⟩
    change |Real.log (cayleyAt τ u_n).im - Real.log (cayleyAt τ z).im| ≤
      dist (⟨cayleyAt τ u_n, (bijOn_cayleyAt hτ).mapsTo u_n.2⟩ : ℍ)
        ⟨cayleyAt τ z, (bijOn_cayleyAt hτ).mapsTo z.2⟩ at hdl
    rw [dist_upperHalfPlane_cayleyAt hτ u_n.2 z.2] at hdl
    exact (le_div_iff₀ hn_pos).mpr
      (by
        have := le_abs_self (Real.log (cayleyAt τ u_n).im - Real.log (cayleyAt τ z).im)
        change -Real.log δ * (n : ℝ) ≤ 2 * TauCeti.hyperbolicDist (u_n : ℂ) (z : ℂ)
        nlinarith)
  have hlim_rad : Tendsto (fun r : ℝ ↦
      2 * TauCeti.hyperbolicDist (φ.toComplexFun ((r : ℂ) * τ)) ((r : ℂ) * τ))
      (𝓝[<] 1) (𝓝 (-Real.log δ)) := by
    have hrad := hang.tendsto_radial_div
    have hlim_g := hang.hasNontangentialLimit.tendsto_radial hτ
    have hscaled : Tendsto (fun r : ℝ ↦
        (((1 - r) / (1 + r) : ℝ) : ℂ) * cayleyAt τ (φ.toComplexFun ((r : ℂ) * τ)))
        (𝓝[<] 1) (𝓝 (((δ⁻¹ : ℝ) : ℂ) * I)) := by
      have h1 : Tendsto (fun r : ℝ ↦
          (τ + φ.toComplexFun ((r : ℂ) * τ)) / (τ + (r : ℂ) * τ)) (𝓝[<] 1) (𝓝 1) := by
        have hden : Tendsto (fun r : ℝ ↦ τ + (r : ℂ) * τ) (𝓝[<] 1) (𝓝 (τ + τ)) :=
          (tendsto_const_nhds (x := τ)).add
            (((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const τ |>.trans
              (by simp))
        have hne : τ + τ ≠ 0 := by
          rw [← two_mul]
          exact mul_ne_zero two_ne_zero hτ0
        have hquot := ((tendsto_const_nhds (x := τ)).add hlim_g).div hden hne
        change Tendsto (fun r : ℝ ↦ (τ + φ.toComplexFun ((r : ℂ) * τ)) / (τ + (r : ℂ) * τ))
          (𝓝[<] 1) (𝓝 ((τ + τ) / (τ + τ))) at hquot
        rwa [div_self hne] at hquot
      have hinv : Tendsto (fun r : ℝ ↦
          ((τ - (r : ℂ) * τ) / (τ - φ.toComplexFun ((r : ℂ) * τ))))
          (𝓝[<] 1) (𝓝 (((δ⁻¹ : ℝ) : ℂ))) := by
        simpa using hrad.inv₀ (Complex.ofReal_ne_zero.mpr hδ0.ne')
      have hprod : Tendsto (fun r : ℝ ↦
          I * (((τ + φ.toComplexFun ((r : ℂ) * τ)) / (τ + (r : ℂ) * τ)) *
            ((τ - (r : ℂ) * τ) / (τ - φ.toComplexFun ((r : ℂ) * τ)))))
          (𝓝[<] 1) (𝓝 (((δ⁻¹ : ℝ) : ℂ) * I)) := by
        have h2 := (h1.mul hinv).const_mul I
        rwa [one_mul, mul_comm I ((δ⁻¹ : ℝ) : ℂ)] at h2
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hrτ : (r : ℂ) * τ ∈ unitDisc := by
        rw [mem_unitDisc_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hτ, mul_one]
        exact hr1
      have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hp2 : τ - φ.toComplexFun ((r : ℂ) * τ) ≠ 0 := fun h0 ↦
        (mem_unitDisc_iff.mp (φ.mapsTo_toComplexFun hrτ)).ne (by rw [← sub_eq_zero.mp h0, hτ])
      rw [show cayleyAt τ (φ.toComplexFun ((r : ℂ) * τ)) =
          I * (τ + φ.toComplexFun ((r : ℂ) * τ)) / (τ - φ.toComplexFun ((r : ℂ) * τ)) from rfl,
        show τ + (r : ℂ) * τ = τ * (1 + (r : ℂ)) by ring,
        show τ - (r : ℂ) * τ = τ * (1 - (r : ℂ)) by ring]
      push_cast
      field_simp [hτ0, h1r, hp2]
    have him_rad : Tendsto (fun r : ℝ ↦
        ((((1 - r) / (1 + r) : ℝ) : ℂ) * cayleyAt τ (φ.toComplexFun ((r : ℂ) * τ))).im)
        (𝓝[<] 1) (𝓝 δ⁻¹) := by
      have h := (Complex.continuous_im.tendsto (((δ⁻¹ : ℝ) : ℂ) * I)).comp hscaled
      have him1 : ((((δ⁻¹ : ℝ) : ℂ) * I).im) = δ⁻¹ := by simp
      rw [him1] at h
      exact h
    have harsinh_rad : Tendsto (fun r : ℝ ↦
        2 * Real.arsinh (dist ((((1 - r) / (1 + r) : ℝ) : ℂ) *
          cayleyAt τ (φ.toComplexFun ((r : ℂ) * τ))) I /
          (2 * √(((((1 - r) / (1 + r) : ℝ) : ℂ) *
            cayleyAt τ (φ.toComplexFun ((r : ℂ) * τ))).im * 1))))
        (𝓝[<] 1) (𝓝 (2 * Real.arsinh (dist (((δ⁻¹ : ℝ) : ℂ) * I) I / (2 * √(δ⁻¹ * 1))))) := by
      have hc_dist : Tendsto (fun r : ℝ ↦
          dist ((((1 - r) / (1 + r) : ℝ) : ℂ) * cayleyAt τ (φ.toComplexFun ((r : ℂ) * τ))) I)
          (𝓝[<] 1) (𝓝 (dist (((δ⁻¹ : ℝ) : ℂ) * I) I)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hscaled
      have hden : Tendsto (fun r : ℝ ↦
          2 * √(((((1 - r) / (1 + r) : ℝ) : ℂ) *
            cayleyAt τ (φ.toComplexFun ((r : ℂ) * τ))).im * 1))
          (𝓝[<] 1) (𝓝 (2 * √(δ⁻¹ * 1))) :=
        ((Real.continuous_sqrt.tendsto _).comp (him_rad.mul_const 1)).const_mul 2
      have hden0 : 2 * √(δ⁻¹ * 1) ≠ 0 := by positivity
      exact ((Real.continuous_arsinh.tendsto _).comp (hc_dist.div hden hden0)).const_mul 2
    have him_pos : 0 < (((δ⁻¹ : ℝ) : ℂ) * I).im := by
      rw [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, add_zero]
      exact inv_pos.mpr hδ0
    let z1 : ℍ := ⟨((δ⁻¹ : ℝ) : ℂ) * I, him_pos⟩
    let zI : ℍ := ⟨I, by simp⟩
    have hz1_re : z1.re = 0 := by change (((δ⁻¹ : ℝ) : ℂ) * I).re = 0; simp
    have hzI_re : zI.re = 0 := by change I.re = 0; simp
    have hz1_im : z1.im = δ⁻¹ := by change (((δ⁻¹ : ℝ) : ℂ) * I).im = δ⁻¹; simp
    have hzI_im : zI.im = 1 := by change I.im = 1; simp
    have hdist_re : dist z1 zI = -Real.log δ := by
      rw [UpperHalfPlane.dist_of_re_eq (hz1_re.trans hzI_re.symm), hz1_im, hzI_im,
        Real.log_one, Real.log_inv, Real.dist_eq, sub_zero,
        abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ0.le hδ1))]
    have htarget : 2 * Real.arsinh (dist (((δ⁻¹ : ℝ) : ℂ) * I) I / (2 * √(δ⁻¹ * 1))) =
        -Real.log δ := by
      rw [← hdist_re, UpperHalfPlane.dist_eq,
        show (z1 : ℂ) = ((δ⁻¹ : ℝ) : ℂ) * I from rfl,
        show (zI : ℂ) = I from rfl, hz1_im, hzI_im]
    rw [htarget] at harsinh_rad
    refine harsinh_rad.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hrτ : (r : ℂ) * τ ∈ unitDisc := by
      rw [mem_unitDisc_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hτ, mul_one]
      exact hr1
    have hfrτ := φ.mapsTo_toComplexFun hrτ
    have hy_pos : 0 < (1 - r) / (1 + r) := div_pos (sub_pos.mpr hr1) (by linarith)
    have hsc := uhp_dist_mul_pos_eq hy_pos
      (hu := (bijOn_cayleyAt hτ).mapsTo hfrτ)
      (hv := (bijOn_cayleyAt hτ).mapsTo hrτ)
      (hu' := by
        simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_pos hy_pos (mem_upperHalfPlaneSet_iff.mp ((bijOn_cayleyAt hτ).mapsTo hfrτ)))
      (hv' := by
        simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_pos hy_pos (mem_upperHalfPlaneSet_iff.mp ((bijOn_cayleyAt hτ).mapsTo hrτ)))
    have hI_eq : (⟨((1 - r) / (1 + r) : ℝ) * cayleyAt τ ((r : ℂ) * τ), by
        simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_pos hy_pos (mem_upperHalfPlaneSet_iff.mp ((bijOn_cayleyAt hτ).mapsTo hrτ))⟩ :
        ℍ) = ⟨I, by simp⟩ := by
      apply UpperHalfPlane.ext
      dsimp only [UpperHalfPlane.coe_mk]
      rw [cayleyAt_mul_radius_eq hτ hr0.le hr1, ← mul_assoc, ← Complex.ofReal_mul]
      have h1r : (1 - r : ℝ) ≠ 0 := (sub_pos.mpr hr1).ne'
      have h1pr : (1 + r : ℝ) ≠ 0 := by positivity
      rw [show ((1 - r) / (1 + r)) * ((1 + r) / (1 - r)) = 1 by field_simp [h1r, h1pr],
        Complex.ofReal_one, one_mul]
    rw [← dist_upperHalfPlane_cayleyAt hτ hfrτ hrτ, ← hsc, hI_eq, UpperHalfPlane.dist_eq]
    rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hlt_eps, hr0, hr1⟩ :=
    ((Metric.tendsto_nhds.mp hlim_rad (ε / 2) (half_pos hε)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  let w : unitDisc := ⟨(r : ℂ) * τ, by
    rw [mem_unitDisc_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hτ, mul_one]
    exact hr1⟩
  have hstep_w : 2 * TauCeti.hyperbolicDist (φ.toComplexFun w) w < -Real.log δ + ε / 2 := by
    rw [Real.dist_eq] at hlt_eps
    linarith [le_abs_self (2 * TauCeti.hyperbolicDist (φ.toComplexFun w) w - (-Real.log δ))]
  have hstep_n : ∀ n : ℕ, 2 * TauCeti.hyperbolicDist ((φ^[n] w : unitDisc) : ℂ) (w : ℂ) ≤
      (n : ℝ) * (2 * TauCeti.hyperbolicDist (φ.toComplexFun w) w) := by
    intro n
    induction n with
    | zero => simp [TauCeti.hyperbolicDist_self]
    | succ n ih =>
      have htri := TauCeti.hyperbolicDist_triangle
        (φ^[n + 1] w).2 w.2 (φ^[n] w).2
      have hsp := TauCeti.hyperbolicDist_map_le (differentiableOn_iterate_toComplexFun φ n)
        (φ.mapsTo_toComplexFun.iterate n) (φ.mapsTo_toComplexFun w.2) w.2
      rw [← Function.iterate_succ_apply φ.toComplexFun n (w : ℂ),
        iterate_toComplexFun_eq (n + 1) w, iterate_toComplexFun_eq n w] at hsp
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ)) / (ε / 2))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlow := hlower n hn1
  have htri1 := TauCeti.hyperbolicDist_triangle (φ^[n] z).2 z.2 (φ^[n] w).2
  have htri2 := TauCeti.hyperbolicDist_triangle (φ^[n] w).2 z.2 w.2
  have hsp := TauCeti.hyperbolicDist_map_le (differentiableOn_iterate_toComplexFun φ n)
    (φ.mapsTo_toComplexFun.iterate n) z.2 w.2
  rw [iterate_toComplexFun_eq, iterate_toComplexFun_eq] at hsp
  have hupper_num : 2 * TauCeti.hyperbolicDist ((φ^[n] z : unitDisc) : ℂ) (z : ℂ) ≤
      4 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ) +
        (n : ℝ) * (2 * TauCeti.hyperbolicDist (φ.toComplexFun w) w) := by
    have hsym : TauCeti.hyperbolicDist (w : ℂ) (z : ℂ) = TauCeti.hyperbolicDist (z : ℂ) (w : ℂ) :=
      TauCeti.hyperbolicDist_comm _ _
    linarith [hstep_n n]
  have hupper_div : (2 * TauCeti.hyperbolicDist ((φ^[n] z : unitDisc) : ℂ) (z : ℂ)) / (n : ℝ) <
      -Real.log δ + ε := by
    have h4_lt : 4 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ) / (n : ℝ) < ε / 2 := by
      have hN_lt : (4 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ)) / (ε / 2) < (n : ℝ) :=
        hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hn)
      exact (div_lt_iff₀ hn_pos).mpr (by
        have := (div_lt_iff₀ (half_pos hε)).mp hN_lt
        linarith)
    calc (2 * TauCeti.hyperbolicDist ((φ^[n] z : unitDisc) : ℂ) (z : ℂ)) / (n : ℝ)
        ≤ (4 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ) +
            (n : ℝ) * (2 * TauCeti.hyperbolicDist (φ.toComplexFun w) w)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hupper_num hn_pos.le
      _ = 4 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ) / (n : ℝ) +
            2 * TauCeti.hyperbolicDist (φ.toComplexFun w) w := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
      _ < ε / 2 + (-Real.log δ + ε / 2) := add_lt_add h4_lt hstep_w
      _ = -Real.log δ + ε := by ring
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

end HolSelfMap

end Papers.arxiv_2311_04134

end
