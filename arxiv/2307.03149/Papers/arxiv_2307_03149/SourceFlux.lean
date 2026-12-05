module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Frolov, Samuel Leigh, Shadi
   Tahvildar-Zadeh, "Joint evolution of a Lorentz-covariant massless scalar field and its
   point-charge source in one space dimension", arXiv:2307.03149,
   https://arxiv.org/abs/2307.03149, DOI: https://doi.org/10.1063/5.0166527. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03149.SourceJump

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Sided Characteristic Profiles, Rankine–Hugoniot Jumps, Self-Force, and Tube Flux

Formalizes off-worldline regularity, Rankine–Hugoniot derivative jumps, the exact self-force
law, cap vanishing, and tubular energy-momentum conservation for `U = V + U_stat + W_source`
in Frolov, Leigh, and Tahvildar-Zadeh (arXiv:2307.03149), under standard Lean axioms.

## Source correspondence
* `FLTZ_joint_evol_final.tex`: Sections 2.2 and 3.1.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

section OneSidedChar
/-- Left-side 1D characteristic self-field profile `min 0 u + τ⁻¹(charPlusInv z (max 0 u))`. -/
def leftCharSelf (z : ℝ → ℝ × ℝ) (u : ℝ) : ℝ :=
  min 0 u + properTimeOfCoord z (charPlusInv z (max 0 u))
/-- Definitional unfolding of `leftCharSelf`. -/
theorem leftCharSelf_def (z : ℝ → ℝ × ℝ) (u : ℝ) :
    leftCharSelf z u = min 0 u + properTimeOfCoord z (charPlusInv z (max 0 u)) := by rfl
/-- Right-side 1D characteristic self-field profile `min 0 v + τ⁻¹(charMinusInv z (max 0 v))`. -/
def rightCharSelf (z : ℝ → ℝ × ℝ) (v : ℝ) : ℝ :=
  min 0 v + properTimeOfCoord z (charMinusInv z (max 0 v))
/-- Definitional unfolding of `rightCharSelf`. -/
theorem rightCharSelf_def (z : ℝ → ℝ × ℝ) (v : ℝ) :
    rightCharSelf z v = min 0 v + properTimeOfCoord z (charMinusInv z (max 0 v)) := by rfl

private def sideSign (b : Bool) : ℝ := if b then 1 else -1
private def sideChar (z : ℝ → ℝ × ℝ) (b : Bool) : ℝ → ℝ := if b then charPlus z else charMinus z
private def sideInv (z : ℝ → ℝ × ℝ) (b : Bool) : ℝ → ℝ :=
  if b then charPlusInv z else charMinusInv z
private def sideSelf (z : ℝ → ℝ × ℝ) (b : Bool) : ℝ → ℝ :=
  if b then leftCharSelf z else rightCharSelf z
private lemma sideSign_sq (b : Bool) : sideSign b ^ 2 = 1 := by cases b <;> norm_num [sideSign]
private lemma sideChar_def (z : ℝ → ℝ × ℝ) (b : Bool) (s : ℝ) :
    sideChar z b s = s + sideSign b * worldlineSpace z s := by
  cases b <;> simp [sideChar, sideSign, charPlus_def, charMinus_def, sub_eq_add_neg]
private lemma sideSelf_def (z : ℝ → ℝ × ℝ) (b : Bool) (u : ℝ) :
    sideSelf z b u = min 0 u + properTimeOfCoord z (sideInv z b (max 0 u)) := by cases b <;> rfl
private lemma sideInv_nonneg (z : ℝ → ℝ × ℝ) (b : Bool) (w : ℝ) : 0 ≤ sideInv z b w := by
  classical cases b <;> simp only [sideInv, Bool.false_eq_true, ↓reduceIte, charPlusInv_def,
    charMinusInv_def] <;> split_ifs with h <;>
    first | exact (Classical.choose_spec h).1 | exact le_rfl
private lemma contDiffOn_one_of_hasDerivAt {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ x ∈ s, HasDerivAt f (g x) x) (hg : ContinuousOn g s) : ContDiffOn ℝ 1 f s := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  exact fun x hx ↦ ⟨s, nhdsWithin_le_nhds (hs.mem_nhds hx), fun h ↦ absurd h (by simp),
    fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g y),
    fun y hy ↦ (hf y hy).hasFDerivAt.hasFDerivWithinAt, contDiffOn_zero.mpr (((
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn hg).congr fun _ _ ↦ rfl)⟩

section PrivOne
variable {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
include hz
private lemma strictMonoOn_sideChar (b : Bool) : StrictMonoOn (sideChar z b) (Ici 0) := by
  cases b <;> [exact strictMonoOn_charMinus hz; exact strictMonoOn_charPlus hz]
private lemma sideInv_char (b : Bool) {s : ℝ} (hs : 0 ≤ s) : sideInv z b (sideChar z b s) = s := by
  cases b <;> [exact charMinusInv_charMinus hz hs; exact charPlusInv_charPlus hz hs]
private lemma continuousOn_properTimeOfCoord_Ici : ContinuousOn (properTimeOfCoord z) (Ici 0) :=
  Metric.continuousOn_iff.mpr fun _ hx ε hε ↦ ⟨ε, hε, fun _ hy hd ↦
    (abs_properTimeOfCoord_sub_le hz hx hy).trans_lt (by simpa [Real.dist_eq])⟩
private lemma continuous_deriv_worldline : Continuous (deriv z) := by
  simpa only [fderiv_apply_one_eq_deriv] using
    (hz.1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := (1 : ℝ)))
section PrivOne0
variable (hz0 : (z 0).2 = 0)
include hz0
private lemma sideChar_zero (b : Bool) : sideChar z b 0 = 0 := by
  cases b <;> [exact charMinus_zero hz hz0; exact charPlus_zero hz hz0]
private lemma sideInv_mem_and_eq (b : Bool) {T w : ℝ} (hT : 0 ≤ T) (hw0 : 0 ≤ w)
    (hwT : w ≤ sideChar z b T) : sideInv z b w ∈ Icc 0 T ∧ sideChar z b (sideInv z b w) = w := by
  cases b
  · exact charMinusInv_mem_and_eq hz hz0 hT hw0 hwT
  · exact charPlusInv_mem_and_eq hz hz0 hT hw0 hwT
private lemma sideInv_zero (b : Bool) : sideInv z b 0 = 0 := by
  cases b <;> [exact charMinusInv_zero hz hz0; exact charPlusInv_zero hz hz0]
private lemma hasDerivAt_sideInv (b : Bool) {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (sideInv z b)
    ((1 + sideSign b * ((deriv z τ).2 / (deriv z τ).1))⁻¹) ((z τ).1 + sideSign b * (z τ).2) := by
  cases b
  · simpa only [sideInv, sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg,
      ← charMinus_def, ← worldlineSpace_worldline_fst hz hτ.le] using
      hasDerivAt_charMinusInv hz hz0 hτ
  · simpa only [sideInv, sideSign, ↓reduceIte, one_mul, ← charPlus_def,
      ← worldlineSpace_worldline_fst hz hτ.le] using hasDerivAt_charPlusInv hz hz0 hτ
private lemma statWave_add_sourceWave_side (a : ℝ) (b : Bool) {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1)
    (hy : sideSign b * x.2 ≤ sideSign b * worldlineSpace z x.1) : statWave a x +
      sourceWave a (worldlineSpace z) x = -(a / 2) * x.1 + (a / 2) * sideSelf z b
      (x.1 + sideSign b * x.2) := by
  have hle := abs_le.mp (by
    simpa [worldlineSpace_zero hz hz0, abs_of_nonneg hx₀] using
      abs_worldlineSpace_sub_le hz le_rfl hx₀ : |worldlineSpace z x.1| ≤ x.1)
  rcases le_or_gt 0 (x.1 + sideSign b * x.2) with h | h
  · have hcone : |x.2| ≤ x.1 := abs_le.mpr
      (by cases b <;> dsimp [sideSign] at hy h ⊢ <;> constructor <;> linarith)
    rw [statWave_eq_of_abs_le hx₀ hcone, sideSelf_def, min_eq_left h, max_eq_right h, zero_add]
    cases b <;> simp only [sideSign, sideInv, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul, ← sub_eq_add_neg] at h hy ⊢
    · rw [sourceWave_eq_charMinusInv a hz hz0 hx₀ (by linarith) h]
    · rw [sourceWave_eq_charPlusInv a hz hz0 hx₀ hy h]
  · have h2 : x.1 ≤ |x.2| ∧ |x.2| = -(sideSign b * x.2) := by
      cases b <;> dsimp [sideSign] at h ⊢
      · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by ring⟩
      · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by ring⟩
    rw [statWave_eq_of_le_abs hx₀ h2.1, h2.2, sourceWave_eq_zero_of_le_abs a hz hz0 hx₀ h2.1,
      sideSelf_def, min_eq_right h.le, max_eq_left h.le, sideInv_zero hz hz0,
      properTimeOfCoord_zero hz, add_zero]; ring
private lemma hasDerivAt_sideSelf_neg (b : Bool) {u : ℝ} (hu : u < 0) :
    HasDerivAt (sideSelf z b) 1 u := (hasDerivAt_id u).congr_of_eventuallyEq
  (eventually_of_mem (isOpen_Iio.mem_nhds hu) fun _ hw ↦ by
    simp [sideSelf_def, min_eq_right hw.le, max_eq_left hw.le, sideInv_zero hz hz0,
      properTimeOfCoord_zero hz])
private lemma hasDerivAt_sideSelf_pos (b : Bool) {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (sideSelf z b)
    ((deriv z τ).1 - sideSign b * (deriv z τ).2) ((z τ).1 + sideSign b * (z τ).2) := by
  have hlt := abs_lt.mp (abs_worldline_snd_lt_fst hz hz0 hτ)
  have hu : 0 < (z τ).1 + sideSign b * (z τ).2 := by cases b <;> dsimp [sideSign] <;> linarith
  have hfinv : sideInv z b ((z τ).1 + sideSign b * (z τ).2) = (z τ).1 := by
    rw [← worldlineSpace_worldline_fst hz hτ.le, ← sideChar_def,
      sideInv_char hz b (hτ.le.trans (le_worldline_fst hz hτ.le))]
  have hpt := hasDerivAt_properTimeOfCoord hz hτ; rw [← hfinv] at hpt
  have he : ((deriv z τ).1)⁻¹ * (1 + sideSign b * ((deriv z τ).2 / (deriv z τ).1))⁻¹ =
      (deriv z τ).1 - sideSign b * (deriv z τ).2 := by
    rw [show ((deriv z τ).1)⁻¹ * (1 + sideSign b * ((deriv z τ).2 / (deriv z τ).1))⁻¹ =
      ((deriv z τ).1 + sideSign b * (deriv z τ).2)⁻¹ from by field_simp [(hz.2.2 τ hτ.le).1.ne'] ]
    exact inv_eq_of_mul_eq_one_right (by
      linear_combination (hz.2.2 τ hτ.le).2 - (deriv z τ).2 ^ 2 * sideSign_sq b)
  exact ((hpt.comp _ (hasDerivAt_sideInv hz hz0 b hτ)).congr_deriv he).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hw ↦ by
      rw [Function.comp_apply, sideSelf_def, min_eq_left hw.le, max_eq_right hw.le, zero_add])
private lemma hasDerivAt_sideSelf_zero (hz_d0 : deriv z 0 = (1, 0)) (b : Bool) :
    HasDerivAt (sideSelf z b) 1 0 := by
  have h1 : HasDerivWithinAt (sideInv z b) 1 (Ici 0) 0 := by
    cases b; exacts [by simpa [sideInv, charMinus_zero hz hz0, hz_d0, hz.2.1] using
      hasDerivWithinAt_charMinusInv hz hz0 le_rfl,
      by simpa [sideInv, charPlus_zero hz hz0, hz_d0, hz.2.1] using
      hasDerivWithinAt_charPlusInv hz hz0 le_rfl]
  have h2 := hasDerivWithinAt_properTimeOfCoord hz le_rfl
  rw [hz.2.1, hz_d0, inv_one, ← sideInv_zero hz hz0 b] at h2
  have h0 : sideSelf z b 0 = 0 := by
    simp [sideSelf_def, sideInv_zero hz hz0 b, properTimeOfCoord_zero hz]
  refine hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := (0 : ℝ)) ▸
    ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).congr (fun _ hw ↦ by
      simp [sideSelf_def, min_eq_right hw, max_eq_left hw, sideInv_zero hz hz0 b,
        properTimeOfCoord_zero hz]) h0).union
    (((h2.comp (0 : ℝ) h1 fun w _ ↦ by
        change sideInv z b 0 ≤ sideInv z b w; rw [sideInv_zero hz hz0 b]
        exact sideInv_nonneg z b w).congr_deriv (mul_one _)).congr (fun _ hw ↦ by
      rw [Function.comp_apply, sideSelf_def, min_eq_left hw, max_eq_right hw, zero_add]) (by
        simp [h0, sideInv_zero hz hz0 b, properTimeOfCoord_zero hz])))
private lemma continuousOn_sideInv_Icc (b : Bool) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (sideInv z b) (Icc 0 (sideChar z b T)) := by
  have : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc 0 T ≃ Icc 0 (sideChar z b T) :=
    { toFun := fun x ↦ ⟨sideChar z b x.1,
        ⟨le_of_eq_of_le (sideChar_zero hz hz0 b).symm
           ((strictMonoOn_sideChar hz b).monotoneOn le_rfl x.2.1 x.2.1),
         (strictMonoOn_sideChar hz b).monotoneOn x.2.1 hT x.2.2⟩⟩
      invFun := fun y ↦ ⟨sideInv z b y.1, (sideInv_mem_and_eq hz hz0 b hT y.2.1 y.2.2).1⟩
      left_inv := fun x ↦ Subtype.ext (sideInv_char hz b x.2.1)
      right_inv := fun y ↦ Subtype.ext (sideInv_mem_and_eq hz hz0 b hT y.2.1 y.2.2).2 }
  have hfc : ContinuousOn (sideChar z b) (Ici 0) :=
    (continuousOn_id.add (continuousOn_const.mul ((hz.1.continuous.snd.comp_continuousOn
      (continuousOn_properTimeOfCoord_Ici hz)).congr fun _ _ ↦ worldlineSpace_def z _))).congr
      fun s _ ↦ sideChar_def z b s
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (Continuous.homeoOfEquivCompactToT2 (f := e)
    (((hfc.mono Icc_subset_Ici_self).comp_continuous continuous_subtype_val
      fun x ↦ x.2).subtype_mk _)).continuous_invFun
private lemma forwardChar_pos_witness (b : Bool) {T u : ℝ} (hT : 0 ≤ T) (hu0 : 0 < u)
    (huT : u ≤ sideChar z b T) : let τ := properTimeOfCoord z (sideInv z b u)
    0 < τ ∧ τ ≤ properTimeOfCoord z T ∧ (z τ).1 + sideSign b * (z τ).2 = u ∧
      min 0 u + properTimeOfCoord z (sideInv z b (max 0 u)) = τ := by
  obtain ⟨hs_mem, hs_eq⟩ := sideInv_mem_and_eq hz hz0 b hT hu0.le huT
  have hτ_nn := properTimeOfCoord_nonneg hz hs_mem.1
  refine ⟨lt_of_le_of_ne hτ_nn fun h0 ↦ by
      have h1 := worldline_fst_properTimeOfCoord hz hs_mem.1
      rw [← h0, hz.2.1] at h1; rw [← h1, sideChar_zero hz hz0] at hs_eq; linarith,
    by by_contra! hlt
       have h1 := strictMonoOn_worldline_fst hz (properTimeOfCoord_nonneg hz hT) hτ_nn hlt
       dsimp only at h1; rw [worldline_fst_properTimeOfCoord hz hT,
         worldline_fst_properTimeOfCoord hz hs_mem.1] at h1; linarith [hs_mem.2],
    by rw [← worldlineSpace_worldline_fst hz hτ_nn, ← sideChar_def,
         worldline_fst_properTimeOfCoord hz hs_mem.1, hs_eq],
    by rw [min_eq_left hu0.le, max_eq_right hu0.le, zero_add]⟩
private lemma hasDerivAt_sideSelf_of_le (hz_d0 : deriv z 0 = (1, 0)) (b : Bool) {T u : ℝ}
    (hT : 0 ≤ T) (huT : u ≤ sideChar z b T) :
    HasDerivAt (sideSelf z b) ((deriv z (properTimeOfCoord z (sideInv z b (max 0 u)))).1 -
      sideSign b * (deriv z (properTimeOfCoord z (sideInv z b (max 0 u)))).2) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [max_eq_left h.le, sideInv_zero hz hz0, properTimeOfCoord_zero hz, hz_d0]
    simpa only [mul_zero, sub_zero] using hasDerivAt_sideSelf_neg hz hz0 b h
  · rw [max_self, sideInv_zero hz hz0, properTimeOfCoord_zero hz, hz_d0]
    simpa only [mul_zero, sub_zero] using hasDerivAt_sideSelf_zero hz hz0 hz_d0 b
  · obtain ⟨hτ, _, heq, _⟩ := forwardChar_pos_witness hz hz0 b hT h huT
    rw [max_eq_right h.le]; have hd := hasDerivAt_sideSelf_pos hz hz0 b hτ; rwa [heq] at hd
private lemma continuousOn_tauInv_Iic (b : Bool) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun u ↦ properTimeOfCoord z (sideInv z b (max 0 u))) (Iic (sideChar z b T)) :=
  (continuousOn_properTimeOfCoord_Ici hz).comp ((continuousOn_sideInv_Icc hz hz0 b hT).comp
    (continuous_const.max continuous_id).continuousOn fun _ hu ↦ ⟨le_max_left _ _,
      max_le (sideChar_zero hz hz0 b ▸ (strictMonoOn_sideChar hz b).monotoneOn le_rfl hT hT) hu⟩)
    fun _ _ ↦ sideInv_nonneg _ _ _
private lemma contDiffOn_sideSelf_Iio (hz_d0 : deriv z 0 = (1, 0)) (b : Bool) {T : ℝ}
    (hT : 0 ≤ T) : ContDiffOn ℝ 1 (sideSelf z b) (Iio (sideChar z b T)) := by
  have hτ := (continuousOn_tauInv_Iic hz hz0 b hT).mono Iio_subset_Iic_self
  exact contDiffOn_one_of_hasDerivAt isOpen_Iio
    (fun _ hu ↦ hasDerivAt_sideSelf_of_le hz hz0 hz_d0 b hT hu.le)
    (((continuous_deriv_worldline hz).fst.comp_continuousOn hτ).sub
      (continuousOn_const.mul ((continuous_deriv_worldline hz).snd.comp_continuousOn hτ)))
private lemma contDiff_one_sideSelf (hz_d0 : deriv z 0 = (1, 0)) (b : Bool)
    (hbij : BijOn (sideChar z b) (Ici 0) (Ici 0)) : ContDiff ℝ 1 (sideSelf z b) :=
  contDiff_iff_contDiffAt.mpr fun u ↦ by
    obtain ⟨T, hT, _⟩ := hbij.surjOn (by positivity : (0 : ℝ) ≤ max 1 (u + 1))
    exact (contDiffOn_sideSelf_Iio hz hz0 hz_d0 b hT).contDiffAt (isOpen_Iio.mem_nhds
      (by change u < sideChar z b T; linarith [le_max_right (1 : ℝ) (u + 1)]))
end PrivOne0
end PrivOne

/-- One-sided left characteristic representation of `statWave + sourceWave` on `x¹ ≤ z¹(x⁰)`. -/
theorem statWave_add_sourceWave_eq_left (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) (hy : x.2 ≤ worldlineSpace z x.1) :
    statWave a x + sourceWave a (worldlineSpace z) x =
      -(a / 2) * x.1 + (a / 2) * leftCharSelf z (x.1 + x.2) := by
  simpa only [sideSelf, sideSign, ↓reduceIte, one_mul] using
    statWave_add_sourceWave_side hz hz0_snd a true hx₀ (by simpa [sideSign])
/-- One-sided right characteristic representation of `statWave + sourceWave` on `z¹(x⁰) ≤ x¹`. -/
theorem statWave_add_sourceWave_eq_right (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) (hy : worldlineSpace z x.1 ≤ x.2) :
    statWave a x + sourceWave a (worldlineSpace z) x =
      -(a / 2) * x.1 + (a / 2) * rightCharSelf z (x.1 - x.2) := by
  simpa only [sideSelf, sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
    using statWave_add_sourceWave_side hz hz0_snd a false hx₀ (by simp [sideSign, hy])
/-- Derivative of `leftCharSelf z` on `(-∞, 0)` equals `1`. -/
theorem hasDerivAt_leftCharSelf_neg {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {u : ℝ} (hu : u < 0) : HasDerivAt (leftCharSelf z) 1 u :=
  hasDerivAt_sideSelf_neg hz hz0_snd true hu
/-- Derivative of `rightCharSelf z` on `(-∞, 0)` equals `1`. -/
theorem hasDerivAt_rightCharSelf_neg {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {v : ℝ} (hv : v < 0) : HasDerivAt (rightCharSelf z) 1 v :=
  hasDerivAt_sideSelf_neg hz hz0_snd false hv
/-- Derivative of `leftCharSelf z` at `(z τ).1 + (z τ).2` for `τ > 0`. -/
theorem hasDerivAt_leftCharSelf_pos {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (leftCharSelf z) ((deriv z τ).1 - (deriv z τ).2) ((z τ).1 + (z τ).2) := by
  simpa only [sideSelf, sideSign, ↓reduceIte, one_mul] using
    hasDerivAt_sideSelf_pos hz hz0_snd true hτ
/-- Derivative of `rightCharSelf z` at `(z τ).1 - (z τ).2` for `τ > 0`. -/
theorem hasDerivAt_rightCharSelf_pos {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (rightCharSelf z) ((deriv z τ).1 + (deriv z τ).2) ((z τ).1 - (z τ).2) := by
  simpa only [sideSelf, sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg,
    sub_neg_eq_add] using hasDerivAt_sideSelf_pos hz hz0_snd false hτ
/-- At `u = 0`, `leftCharSelf z` has derivative `1` when `(z 0).2 = 0` and `deriv z 0 = (1, 0)`. -/
theorem hasDerivAt_leftCharSelf_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) : HasDerivAt (leftCharSelf z) 1 0 :=
  hasDerivAt_sideSelf_zero hz hz0_snd hz_d0 true
/-- At `v = 0`, `rightCharSelf z` has derivative `1` when `(z 0).2 = 0` and `deriv z 0 = (1, 0)`. -/
theorem hasDerivAt_rightCharSelf_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) : HasDerivAt (rightCharSelf z) 1 0 :=
  hasDerivAt_sideSelf_zero hz hz0_snd hz_d0 false
/-- `leftCharSelf z` is `C^1` on `(-∞, charPlus z T)` for `T ≥ 0`. -/
theorem contDiffOn_leftCharSelf_Iio {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) {T : ℝ} (hT : 0 ≤ T) :
    ContDiffOn ℝ 1 (leftCharSelf z) (Set.Iio (charPlus z T)) :=
  contDiffOn_sideSelf_Iio hz hz0_snd hz_d0 true hT
/-- `rightCharSelf z` is `C^1` on `(-∞, charMinus z T)` for `T ≥ 0`. -/
theorem contDiffOn_rightCharSelf_Iio {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) {T : ℝ} (hT : 0 ≤ T) :
    ContDiffOn ℝ 1 (rightCharSelf z) (Set.Iio (charMinus z T)) :=
  contDiffOn_sideSelf_Iio hz hz0_snd hz_d0 false hT
/-- Global `C^1` regularity of `leftCharSelf z` on `ℝ` under `|u¹/u⁰| ≤ θ < 1`. -/
theorem contDiff_one_leftCharSelf {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) {θ : ℝ} (hθ1 : θ < 1)
    (hθ : ∀ τ : ℝ, 0 ≤ τ → |(deriv z τ).2 / (deriv z τ).1| ≤ θ) :
    ContDiff ℝ 1 (leftCharSelf z) :=
  contDiff_one_sideSelf hz hz0_snd hz_d0 true (bijOn_charPlus hz hz0_snd hθ1 hθ)
/-- Global `C^1` regularity of `rightCharSelf z` on `ℝ` under `|u¹/u⁰| ≤ θ < 1`. -/
theorem contDiff_one_rightCharSelf {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) {θ : ℝ} (hθ1 : θ < 1)
    (hθ : ∀ τ : ℝ, 0 ≤ τ → |(deriv z τ).2 / (deriv z τ).1| ≤ θ) :
    ContDiff ℝ 1 (rightCharSelf z) :=
  contDiff_one_sideSelf hz hz0_snd hz_d0 false (bijOn_charMinus hz hz0_snd hθ1 hθ)
/-- If `V₀` is `C^1` and `V₁` is continuous on `ℝ`, then `freeWave V₀ V₁` is `C^1` on `ℝ × ℝ`. -/
theorem contDiff_one_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) :
    ContDiff ℝ 1 (freeWave V₀ V₁) := by
  let F u := ∫ s in (0 : ℝ)..u, V₁ s
  have hFd u : HasDerivAt F (V₁ u) u := (hV₁.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hFd u).differentiableAt, by simpa only [funext fun u ↦ (hFd u).deriv]⟩
  have heq : freeWave V₀ V₁ = fun x : ℝ × ℝ ↦ (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
      (1 / 2) * (F (x.2 + x.1) - F (x.2 - x.1)) := funext fun x ↦ by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hV₁.intervalIntegrable (μ := volume) 0 (x.2 - x.1))
      (hV₁.intervalIntegrable (μ := volume) (x.2 - x.1) (x.2 + x.1))
    rw [freeWave_def]; dsimp only [F]; linarith
  rw [heq]; exact (contDiff_const.mul ((hV₀.comp (contDiff_snd.add contDiff_fst)).add
    (hV₀.comp (contDiff_snd.sub contDiff_fst)))).add (contDiff_const.mul
      ((hF.comp (contDiff_snd.add contDiff_fst)).sub (hF.comp (contDiff_snd.sub contDiff_fst))))
end OneSidedChar

section OffWorldlineCone
private lemma fderiv_basis_eq_partial {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (1, 0) = partialTime f x ∧ fderiv ℝ f x (0, 1) = partialSpace f x :=
  ⟨by rw [partialTime_def]; exact (hf.hasFDerivAt.comp_hasDerivAt x.1
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv.symm,
   by rw [partialSpace_def]; exact (hf.hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv.symm⟩
private lemma hasDerivAt_partialTime {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t ↦ f (t, x.2)) (partialTime f x) x.1 := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  rwa [(fderiv_basis_eq_partial hf).1] at hd
private lemma hasDerivAt_partialSpace {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y ↦ f (x.1, y)) (partialSpace f x) x.2 := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  rwa [(fderiv_basis_eq_partial hf).2] at hd
private lemma jointField_eventuallyEq_side {a : ℝ} {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsProperTimeWorldline z) (hz0 : (z 0).2 = 0) (b : Bool) {x : ℝ × ℝ} (hx₀ : 0 < x.1)
    (hside : sideSign b * x.2 < sideSign b * worldlineSpace z x.1) :
    jointField a V₀ V₁ (worldlineSpace z) =ᶠ[𝓝 x] fun p : ℝ × ℝ ↦
      freeWave V₀ V₁ p - (a / 2) * p.1 + (a / 2) * sideSelf z b (p.1 + sideSign b * p.2) := by
  have hσ : |sideSign b| ≤ 1 := by cases b <;> norm_num [sideSign]
  let δ := (sideSign b * worldlineSpace z x.1 - sideSign b * x.2) / 3
  filter_upwards [Metric.ball_mem_nhds x (lt_min hx₀ (div_pos (sub_pos.mpr hside) three_pos))]
    with p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
  have hp1 : 0 < p.1 := by linarith [(abs_lt.mp hp.1).1, min_le_left x.1 δ]
  have h1 : |sideSign b * (worldlineSpace z p.1 - worldlineSpace z x.1)| ≤ |p.1 - x.1| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)).trans
      (by rw [one_mul]; exact abs_worldlineSpace_sub_le hz hx₀.le hp1.le)
  have h2 : |sideSign b * (p.2 - x.2)| < δ := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)).trans_lt
      (by rw [one_mul]; exact hp.2.trans_le (min_le_right _ _))
  have hle : sideSign b * p.2 ≤ sideSign b * worldlineSpace z p.1 := by
    have : δ = (sideSign b * worldlineSpace z x.1 - sideSign b * x.2) / 3 := rfl
    linarith [(abs_le.mp h1).1, (abs_lt.mp h2).2, hp.1.trans_le (min_le_right x.1 δ)]
  rw [jointField_def, add_assoc, statWave_add_sourceWave_side hz hz0 a b hp1.le hle]; ring
private lemma partial_eq_of_eventuallyEq_add_char {U : ℝ × ℝ → ℝ} {V₀ V₁ g : ℝ → ℝ}
    (σ : ℝ) {a g' : ℝ} {x : ℝ × ℝ} (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁)
    (heq : U =ᶠ[𝓝 x] fun p : ℝ × ℝ ↦
      freeWave V₀ V₁ p - (a / 2) * p.1 + (a / 2) * g (p.1 + σ * p.2))
    (hg : HasDerivAt g g' (x.1 + σ * x.2)) :
    partialTime U x = partialTime (freeWave V₀ V₁) x - (a / 2) + (a / 2) * g' ∧
      partialSpace U x = partialSpace (freeWave V₀ V₁) x + (a / 2) * (σ * g') := by
  have hV := (contDiff_one_freeWave hV₀ hV₁).differentiable one_ne_zero x
  exact ⟨by rw [partialTime_def]; exact (((((hasDerivAt_partialTime hV).sub
      ((hasDerivAt_id x.1).const_mul (a / 2))).add ((hg.comp x.1 ((hasDerivAt_id x.1).add_const
      _)).const_mul (a / 2))).congr_deriv (by ring)).congr_of_eventuallyEq
      (heq.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt)).deriv,
    by rw [partialSpace_def]; exact (((((hasDerivAt_partialSpace hV).sub
      (hasDerivAt_const x.2 ((a / 2) * x.1))).add ((hg.comp x.2 (((hasDerivAt_id x.2).const_mul
      σ).const_add x.1 |>.congr_deriv (by ring))).const_mul (a / 2))).congr_deriv (by ring)
      ).congr_of_eventuallyEq
      (heq.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt)).deriv⟩
private lemma partial_jointField_cone_side (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0 : (z 0).2 = 0)
    (b : Bool) {x : ℝ × ℝ} (hx₀ : 0 < x.1) (hcone : 0 < x.1 + sideSign b * x.2)
    (hside : sideSign b * x.2 < sideSign b * worldlineSpace z x.1) :
    let τ := properTimeOfCoord z (sideInv z b (x.1 + sideSign b * x.2))
    partialTime (jointField a V₀ V₁ (worldlineSpace z)) x = partialTime (freeWave V₀ V₁) x -
        a / 2 + (a / 2) * (fourVelocity z τ 0 - sideSign b * fourVelocity z τ 1) ∧
      partialSpace (jointField a V₀ V₁ (worldlineSpace z)) x = partialSpace (freeWave V₀ V₁) x +
        sideSign b * ((a / 2) * (fourVelocity z τ 0 - sideSign b * fourVelocity z τ 1)) := by
  obtain ⟨hτ, _, heq, _⟩ :=
    forwardChar_pos_witness hz hz0 b hx₀.le hcone (by rw [sideChar_def]; linarith)
  have hd := hasDerivAt_sideSelf_pos hz hz0 b hτ; rw [heq] at hd
  have hp := partial_eq_of_eventuallyEq_add_char (sideSign b) hV₀ hV₁ (a := a)
    (jointField_eventuallyEq_side hz hz0 b hx₀ hside) hd
  dsimp only; rw [fourVelocity_zero, fourVelocity_one]; exact ⟨hp.1, by rw [hp.2]; ring⟩
/-- Exact coordinate-time partial derivative `∂₀ U(x)` in `0 < x⁰`, `-x⁰ < x¹ < z¹(x⁰)`. -/
theorem partialTime_jointField_left_cone (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {x : ℝ × ℝ} (hx₀ : 0 < x.1) (hcone : -x.1 < x.2) (hleft : x.2 < worldlineSpace z x.1) :
    let τ := properTimeOfCoord z (charPlusInv z (x.1 + x.2))
    partialTime (jointField a V₀ V₁ (worldlineSpace z)) x = partialTime (freeWave V₀ V₁) x -
      (a / 2) + (a / 2) * (fourVelocity z τ 0 - fourVelocity z τ 1) := by
  simpa only [sideInv, sideSign, ↓reduceIte, one_mul] using (partial_jointField_cone_side a hV₀ hV₁
    hz hz0_snd true hx₀ (by dsimp [sideSign]; linarith) (by dsimp [sideSign]; linarith)).1
/-- Exact spatial partial derivative `∂₁ U(x)` in `0 < x⁰`, `-x⁰ < x¹ < z¹(x⁰)`. -/
theorem partialSpace_jointField_left_cone (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {x : ℝ × ℝ} (hx₀ : 0 < x.1) (hcone : -x.1 < x.2) (hleft : x.2 < worldlineSpace z x.1) :
    let τ := properTimeOfCoord z (charPlusInv z (x.1 + x.2))
    partialSpace (jointField a V₀ V₁ (worldlineSpace z)) x =
      partialSpace (freeWave V₀ V₁) x + (a / 2) * (fourVelocity z τ 0 - fourVelocity z τ 1) := by
  simpa only [sideInv, sideSign, ↓reduceIte, one_mul] using (partial_jointField_cone_side a hV₀ hV₁
    hz hz0_snd true hx₀ (by dsimp [sideSign]; linarith) (by dsimp [sideSign]; linarith)).2
/-- Exact coordinate-time partial derivative `∂₀ U(x)` in `0 < x⁰`, `z¹(x⁰) < x¹ < x⁰`. -/
theorem partialTime_jointField_right_cone (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {x : ℝ × ℝ} (hx₀ : 0 < x.1) (hright : worldlineSpace z x.1 < x.2) (hcone : x.2 < x.1) :
    let τ := properTimeOfCoord z (charMinusInv z (x.1 - x.2))
    partialTime (jointField a V₀ V₁ (worldlineSpace z)) x = partialTime (freeWave V₀ V₁) x -
      (a / 2) + (a / 2) * (fourVelocity z τ 0 + fourVelocity z τ 1) := by
  simpa only [sideInv, sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg,
    sub_neg_eq_add] using (partial_jointField_cone_side a hV₀ hV₁ hz hz0_snd false hx₀
      (by dsimp [sideSign]; linarith) (by dsimp [sideSign]; linarith)).1
/-- Exact spatial partial derivative `∂₁ U(x)` in `0 < x⁰`, `z¹(x⁰) < x¹ < x⁰`. -/
theorem partialSpace_jointField_right_cone (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {x : ℝ × ℝ} (hx₀ : 0 < x.1) (hright : worldlineSpace z x.1 < x.2) (hcone : x.2 < x.1) :
    let τ := properTimeOfCoord z (charMinusInv z (x.1 - x.2))
    partialSpace (jointField a V₀ V₁ (worldlineSpace z)) x =
      partialSpace (freeWave V₀ V₁) x - (a / 2) * (fourVelocity z τ 0 + fourVelocity z τ 1) := by
  simpa only [sideInv, sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg,
    sub_neg_eq_add] using (partial_jointField_cone_side a hV₀ hV₁ hz hz0_snd false hx₀
      (by dsimp [sideSign]; linarith) (by dsimp [sideSign]; linarith)).2
private lemma contDiffWithinAt_one_jointField_side (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0 : (z 0).2 = 0)
    (hz_d0 : deriv z 0 = (1, 0)) (b : Bool) {x : ℝ × ℝ} {s : Set (ℝ × ℝ)} (hx₀ : 0 < x.1)
    (hside : sideSign b * x.2 < sideSign b * worldlineSpace z x.1) :
    ContDiffWithinAt ℝ 1 (jointField a V₀ V₁ (worldlineSpace z)) s x := by
  have hlt :=
    strictMonoOn_sideChar hz b hx₀.le (show (0 : ℝ) ≤ x.1 + 1 by linarith) (lt_add_one x.1)
  have hcd := (contDiffOn_sideSelf_Iio hz hz0 hz_d0 b (by linarith)).contDiffAt (isOpen_Iio.mem_nhds
    ((show x.1 + sideSign b * x.2 < sideChar z b x.1 by rw [sideChar_def]; linarith).trans hlt))
  exact ((((contDiff_one_freeWave hV₀ hV₁).contDiffAt.sub (contDiffAt_const.mul contDiffAt_fst)).add
    (contDiffAt_const.mul (hcd.comp x (contDiffAt_fst.add
      (contDiffAt_const.mul contDiffAt_snd))))).congr_of_eventuallyEq
    (jointField_eventuallyEq_side hz hz0 b hx₀ hside)).contDiffWithinAt
/-- Off-worldline `C^1` regularity of `jointField` on `{0 < x⁰ ∧ x¹ < z¹(x⁰)}`. -/
theorem contDiffOn_one_jointField_left (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) :
    ContDiffOn ℝ 1 (jointField a V₀ V₁ (worldlineSpace z))
      {x : ℝ × ℝ | 0 < x.1 ∧ x.2 < worldlineSpace z x.1} := fun _ hx ↦
  contDiffWithinAt_one_jointField_side a hV₀ hV₁ hz hz0_snd hz_d0 true hx.1
    (by dsimp [sideSign]; linarith [hx.2])
/-- Off-worldline `C^1` regularity of `jointField` on `{0 < x⁰ ∧ z¹(x⁰) < x¹}`. -/
theorem contDiffOn_one_jointField_right (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) :
    ContDiffOn ℝ 1 (jointField a V₀ V₁ (worldlineSpace z))
      {x : ℝ × ℝ | 0 < x.1 ∧ worldlineSpace z x.1 < x.2} := fun _ hx ↦
  contDiffWithinAt_one_jointField_side a hV₀ hV₁ hz hz0_snd hz_d0 false hx.1
    (by dsimp [sideSign]; linarith [hx.2])
private lemma contDiffAt_two_sideSelf_Ioo {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0 : (z 0).2 = 0) (hz2 : ContDiffOn ℝ 2 z (Ioi 0)) (b : Bool) {T u₀ : ℝ} (hT : 0 ≤ T)
    (hu₀ : u₀ ∈ Ioo 0 (sideChar z b T)) : ContDiffAt ℝ 2 (sideSelf z b) u₀ := by
  have hderiv u (hu : u ∈ Ioo 0 (sideChar z b T)) : HasDerivAt (sideSelf z b)
      ((deriv z (properTimeOfCoord z (sideInv z b u))).1 -
        sideSign b * (deriv z (properTimeOfCoord z (sideInv z b u))).2) u := by
    obtain ⟨hτ, _, heq, _⟩ := forwardChar_pos_witness hz hz0 b hT hu.1 hu.2.le
    have hd := hasDerivAt_sideSelf_pos hz hz0 b hτ; rwa [heq] at hd
  have hτ_cont : ContinuousOn (fun u ↦ properTimeOfCoord z (sideInv z b u))
      (Ioo 0 (sideChar z b T)) := (continuousOn_properTimeOfCoord_Ici hz).comp
    ((continuousOn_sideInv_Icc hz hz0 b hT).mono Ioo_subset_Icc_self) fun _ _ ↦ sideInv_nonneg _ _ _
  have hcd1 : ContDiffAt ℝ 1 (sideSelf z b) u₀ := (contDiffOn_one_of_hasDerivAt isOpen_Ioo hderiv
    (((continuous_deriv_worldline hz).fst.comp_continuousOn hτ_cont).sub (continuousOn_const.mul
      ((continuous_deriv_worldline hz).snd.comp_continuousOn hτ_cont)))).contDiffAt
    (isOpen_Ioo.mem_nhds hu₀)
  obtain ⟨hτ₀_pos, _, _, h_eq⟩ := forwardChar_pos_witness hz hz0 b hT hu₀.1 hu₀.2.le
  rw [← sideSelf_def] at h_eq
  have hdz1 : ContDiffAt ℝ 1 (deriv z) (properTimeOfCoord z (sideInv z b u₀)) := by
    simpa only [funext fun _ ↦ fderiv_apply_one_eq_deriv] using
      ((hz2.contDiffAt (isOpen_Ioi.mem_nhds hτ₀_pos)).fderiv_right (m := 1) le_rfl).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
  have hcomp := ((h_eq ▸ hdz1).comp u₀ hcd1).fst.sub
    ((contDiffAt_const (c := sideSign b)).mul ((h_eq ▸ hdz1).comp u₀ hcd1).snd)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun u ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (((deriv z ∘ sideSelf z b) u).1 - sideSign b * ((deriv z ∘ sideSelf z b) u).2),
    ⟨Ioo 0 (sideChar z b T), isOpen_Ioo.mem_nhds hu₀, fun u hu ↦ by
      have hd := hderiv u hu; have he := (forwardChar_pos_witness hz hz0 b hT hu.1 hu.2.le).2.2.2
      rw [← sideSelf_def] at he; rw [← he] at hd; exact hd.hasFDerivAt⟩,
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.contDiffAt.comp u₀
      hcomp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)⟩
private lemma waveOp11_eq_zero_of_char {U : ℝ × ℝ → ℝ} {V₀ V₁ g : ℝ → ℝ} {a σ : ℝ} {x : ℝ × ℝ}
    (hV₀ : ContDiff ℝ 2 V₀) (hV₁ : ContDiff ℝ 1 V₁) (hσ : σ ^ 2 = 1)
    (heq : U =ᶠ[𝓝 x] fun p : ℝ × ℝ ↦
      freeWave V₀ V₁ p - (a / 2) * p.1 + (a / 2) * g (p.1 + σ * p.2))
    (hg : ContDiffAt ℝ 2 g (x.1 + σ * x.2)) : ContDiffAt ℝ 2 U x ∧ waveOp11 U x = 0 := by
  let W := freeWave V₀ V₁; have hW2 := contDiff_freeWave_two hV₀ hV₁
  have hU_cd2 : ContDiffAt ℝ 2 U x := ((hW2.contDiffAt.sub (contDiffAt_const.mul contDiffAt_fst)
    ).add (contDiffAt_const.mul (hg.comp x (contDiffAt_fst.add
      (contDiffAt_const.mul contDiffAt_snd))))).congr_of_eventuallyEq heq
  have hp_nhds : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ 2 g (p.1 + σ * p.2) :=
    (continuous_fst.add (continuous_const.mul continuous_snd)).continuousAt.eventually
      (hg.eventually (by simp))
  have hpart : (partialTime U =ᶠ[𝓝 x] fun p : ℝ × ℝ ↦
        partialTime W p - a / 2 + a / 2 * deriv g (p.1 + σ * p.2)) ∧
      (partialSpace U =ᶠ[𝓝 x] fun p : ℝ × ℝ ↦
        partialSpace W p + a / 2 * (σ * deriv g (p.1 + σ * p.2))) := by
    have hp := (eventually_eventually_nhds.mpr heq).mp (hp_nhds.mono fun _ hpg hpe ↦
      partial_eq_of_eventuallyEq_add_char σ (hV₀.of_le (by norm_num)) hV₁.continuous hpe
        (hpg.differentiableAt two_ne_zero).hasDerivAt)
    exact ⟨hp.mono fun _ h ↦ h.1, hp.mono fun _ h ↦ h.2⟩
  have hg'_diff : DifferentiableAt ℝ (deriv g) (x.1 + σ * x.2) := ((hg.fderiv_right (m := 1) le_rfl
    ).clm_apply (contDiffAt_const (c := (1 : ℝ))) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)).differentiableAt one_ne_zero
  have hWp (v : ℝ × ℝ) : DifferentiableAt ℝ (fun p ↦ fderiv ℝ W p v) x :=
    ((hW2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable one_ne_zero x
  have hW_pt : DifferentiableAt ℝ (partialTime W) x := (hWp (1, 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦
      (fderiv_basis_eq_partial (hW2.differentiable two_ne_zero p)).1.symm)
  have hW_ps : DifferentiableAt ℝ (partialSpace W) x := (hWp (0, 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦
      (fderiv_basis_eq_partial (hW2.differentiable two_ne_zero p)).2.symm)
  have hd_t : HasDerivAt (fun t ↦ partialTime U (t, x.2))
      (partialTime (partialTime W) x + (a / 2) * (deriv (deriv g) (x.1 + σ * x.2) * 1)) x.1 :=
    (((hasDerivAt_partialTime hW_pt).sub_const (a / 2)).add
      ((hg'_diff.hasDerivAt.comp x.1 ((hasDerivAt_id x.1).add_const _)).const_mul (a / 2))
      ).congr_of_eventuallyEq
      (hpart.1.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt)
  have hd_y : HasDerivAt (fun y ↦ partialSpace U (x.1, y)) (partialSpace (partialSpace W) x +
      (a / 2) * (σ * (deriv (deriv g) (x.1 + σ * x.2) * σ))) x.2 :=
    ((hasDerivAt_partialSpace hW_ps).add (((hg'_diff.hasDerivAt.comp
      x.2 (((hasDerivAt_id x.2).const_mul σ).const_add x.1 |>.congr_deriv (by ring))).const_mul σ
      ).const_mul (a / 2))).congr_of_eventuallyEq
      (hpart.2.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt)
  refine ⟨hU_cd2, ?_⟩; rw [waveOp11_def, hd_t.deriv, hd_y.deriv]
  have hw := waveOp11_freeWave hV₀ hV₁ x; rw [waveOp11_eq_partial] at hw
  linear_combination hw - (a / 2) * deriv (deriv g) (x.1 + σ * x.2) * hσ
/-- Off-worldline `C^2` regularity and classical wave equation `□ U = 0` inside `|x¹| < x⁰`. -/
theorem contDiffAt_jointField_off_worldline_cone (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 2 V₀)
    (hV₁ : ContDiff ℝ 1 V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz2 : ContDiffOn ℝ 2 z (Set.Ioi 0)) {x : ℝ × ℝ} (hx₀ : 0 < x.1)
    (hcone : |x.2| < x.1) (hne : x.2 ≠ worldlineSpace z x.1) :
    ContDiffAt ℝ 2 (jointField a V₀ V₁ (worldlineSpace z)) x ∧
      waveOp11 (jointField a V₀ V₁ (worldlineSpace z)) x = 0 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hcone
  have hside (b : Bool) (hc : 0 < x.1 + sideSign b * x.2)
      (hs : sideSign b * x.2 < sideSign b * worldlineSpace z x.1) :
      ContDiffAt ℝ 2 (jointField a V₀ V₁ (worldlineSpace z)) x ∧
        waveOp11 (jointField a V₀ V₁ (worldlineSpace z)) x = 0 := waveOp11_eq_zero_of_char hV₀
    hV₁ (sideSign_sq b) (jointField_eventuallyEq_side hz hz0_snd b hx₀ hs)
    (contDiffAt_two_sideSelf_Ioo hz hz0_snd hz2 b hx₀.le ⟨hc, by rw [sideChar_def]; linarith⟩)
  rcases lt_or_gt_of_ne hne with hL | hR
  · exact hside true (by dsimp [sideSign]; linarith) (by dsimp [sideSign]; linarith)
  · exact hside false (by dsimp [sideSign]; linarith) (by dsimp [sideSign]; linarith)
end OffWorldlineCone

section RankineHugoniot
private lemma continuous_partialTime_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) : Continuous (partialTime (freeWave V₀ V₁)) := by
  rw [funext (partialTime_freeWave (hV₀.differentiable one_ne_zero) hV₁)]
  have := hV₀.continuous_deriv_one; fun_prop
private lemma continuous_partialSpace_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) : Continuous (partialSpace (freeWave V₀ V₁)) := by
  rw [funext (partialSpace_freeWave (hV₀.differentiable one_ne_zero) hV₁)]
  have := hV₀.continuous_deriv_one; fun_prop
private lemma tendsto_partial_jointField_side (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0 : (z 0).2 = 0)
    (b : Bool) {τ : ℝ} (hτ : 0 < τ) :
    let d := fourVelocity z τ 0 - sideSign b * fourVelocity z τ 1
    Tendsto (fun δ ↦ partialTime (jointField a V₀ V₁ (worldlineSpace z))
        ((z τ).1, (z τ).2 - sideSign b * δ)) (𝓝[>] 0)
        (𝓝 (partialTime (freeWave V₀ V₁) (z τ) - a / 2 + a / 2 * d)) ∧
      Tendsto (fun δ ↦ partialSpace (jointField a V₀ V₁ (worldlineSpace z))
        ((z τ).1, (z τ).2 - sideSign b * δ)) (𝓝[>] 0)
        (𝓝 (partialSpace (freeWave V₀ V₁) (z τ) + sideSign b * (a / 2 * d))) := by
  have hx₀ := hτ.trans_le (le_worldline_fst hz hτ.le)
  have hlt := abs_lt.mp (abs_worldline_snd_lt_fst hz hz0 hτ)
  have hcone_pos : 0 < (z τ).1 + sideSign b * (z τ).2 := by
    cases b <;> dsimp [sideSign] <;> linarith
  have h1 : Tendsto (fun δ ↦ (z τ).1 + sideSign b * ((z τ).2 - sideSign b * δ)) (𝓝[>] 0)
      (𝓝 ((z τ).1 + sideSign b * (z τ).2)) := tendsto_nhdsWithin_of_tendsto_nhds (by
    simpa only [mul_zero, sub_zero] using (by fun_prop : Continuous fun δ : ℝ ↦
      (z τ).1 + sideSign b * ((z τ).2 - sideSign b * δ)).tendsto 0)
  have hinv_v : sideInv z b ((z τ).1 + sideSign b * (z τ).2) = (z τ).1 := by
    rw [← worldlineSpace_worldline_fst hz hτ.le, ← sideChar_def, sideInv_char hz b hx₀.le]
  have hpt := (hasDerivAt_properTimeOfCoord hz hτ).continuousAt.tendsto
  rw [properTimeOfCoord_worldline_fst hz hτ.le] at hpt
  have hτ_lim := hpt.comp ((hinv_v ▸ (hasDerivAt_sideInv hz hz0 b hτ).continuousAt.tendsto).comp h1)
  have hdz := (((continuous_deriv_worldline hz).fst.tendsto τ).comp hτ_lim).sub
    ((((continuous_deriv_worldline hz).snd.tendsto τ).comp hτ_lim).const_mul (sideSign b))
  have hfree {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      Tendsto (fun δ ↦ f ((z τ).1, (z τ).2 - sideSign b * δ)) (𝓝[>] 0) (𝓝 (f (z τ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [mul_zero, sub_zero, Prod.mk.eta] using
      (by fun_prop : Continuous fun δ : ℝ ↦ f ((z τ).1, (z τ).2 - sideSign b * δ)).tendsto 0)
  have hside := Eventually.mono (Ioo_mem_nhdsGT hcone_pos) fun δ hδ ↦
    partial_jointField_cone_side a hV₀ hV₁ hz hz0 b (x := ((z τ).1, (z τ).2 - sideSign b * δ))
      hx₀ (by rw [mul_sub, ← mul_assoc, ← sq, sideSign_sq, one_mul]; linarith [hδ.2])
      (by rw [worldlineSpace_worldline_fst hz hτ.le, mul_sub, ← mul_assoc, ← sq, sideSign_sq,
            one_mul]; linarith [hδ.1])
  dsimp only; rw [fourVelocity_zero, fourVelocity_one]
  exact ⟨(((hfree (continuous_partialTime_freeWave hV₀ hV₁)).sub_const (a / 2)).add
      (hdz.const_mul (a / 2))).congr' (hside.mono fun _ h ↦ h.1.symm),
    ((hfree (continuous_partialSpace_freeWave hV₀ hV₁)).add
      ((hdz.const_mul (a / 2)).const_mul (sideSign b))).congr' (hside.mono fun _ h ↦ h.2.symm)⟩
/-- Left-hand Rankine–Hugoniot limit of `∂₀ U` along `(z⁰(τ), z¹(τ) - δ)` as `δ → 0⁺`. -/
theorem tendsto_partialTime_jointField_left (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun δ ↦ partialTime (jointField a V₀ V₁ (worldlineSpace z)) ((z τ).1, (z τ).2 - δ))
      (𝓝[>] 0) (𝓝 (partialTime (freeWave V₀ V₁) (z τ) - (a / 2) +
        (a / 2) * (fourVelocity z τ 0 - fourVelocity z τ 1))) := by
  simpa only [sideSign, ↓reduceIte, one_mul] using
    (tendsto_partial_jointField_side a hV₀ hV₁ hz hz0_snd true hτ).1
/-- Right-hand Rankine–Hugoniot limit of `∂₀ U` along `(z⁰(τ), z¹(τ) + δ)` as `δ → 0⁺`. -/
theorem tendsto_partialTime_jointField_right (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun δ ↦ partialTime (jointField a V₀ V₁ (worldlineSpace z)) ((z τ).1, (z τ).2 + δ))
      (𝓝[>] 0) (𝓝 (partialTime (freeWave V₀ V₁) (z τ) - (a / 2) +
        (a / 2) * (fourVelocity z τ 0 + fourVelocity z τ 1))) := by
  simpa only [sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add] using
    (tendsto_partial_jointField_side a hV₀ hV₁ hz hz0_snd false hτ).1
/-- Left-hand Rankine–Hugoniot limit of `∂₁ U` along `(z⁰(τ), z¹(τ) - δ)` as `δ → 0⁺`. -/
theorem tendsto_partialSpace_jointField_left (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun δ ↦ partialSpace (jointField a V₀ V₁ (worldlineSpace z)) ((z τ).1, (z τ).2 - δ))
      (𝓝[>] 0) (𝓝 (partialSpace (freeWave V₀ V₁) (z τ) +
        (a / 2) * (fourVelocity z τ 0 - fourVelocity z τ 1))) := by
  simpa only [sideSign, ↓reduceIte, one_mul] using
    (tendsto_partial_jointField_side a hV₀ hV₁ hz hz0_snd true hτ).2
/-- Right-hand Rankine–Hugoniot limit of `∂₁ U` along `(z⁰(τ), z¹(τ) + δ)` as `δ → 0⁺`. -/
theorem tendsto_partialSpace_jointField_right (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun δ ↦ partialSpace (jointField a V₀ V₁ (worldlineSpace z)) ((z τ).1, (z τ).2 + δ))
      (𝓝[>] 0) (𝓝 (partialSpace (freeWave V₀ V₁) (z τ) -
        (a / 2) * (fourVelocity z τ 0 + fourVelocity z τ 1))) := by
  simpa only [sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg] using (tendsto_partial_jointField_side a hV₀ hV₁ hz hz0_snd false hτ).2
/-- Rankine–Hugoniot gradient jumps `[∂₀ U] = a u¹` and `[∂₁ U] = -a u⁰` across `z(τ)`. -/
theorem tendsto_jointField_grad_jumps (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    let U := jointField a V₀ V₁ (worldlineSpace z)
    Tendsto (fun δ ↦ partialTime U ((z τ).1, (z τ).2 + δ) - partialTime U ((z τ).1, (z τ).2 - δ))
        (𝓝[>] 0) (𝓝 (a * fourVelocity z τ 1)) ∧
      Tendsto (fun δ ↦ partialSpace U ((z τ).1, (z τ).2 + δ) -
          partialSpace U ((z τ).1, (z τ).2 - δ)) (𝓝[>] 0) (𝓝 (-a * fourVelocity z τ 0)) :=
  ⟨by convert (tendsto_partialTime_jointField_right a hV₀ hV₁ hz hz0_snd hτ).sub
        (tendsto_partialTime_jointField_left a hV₀ hV₁ hz hz0_snd hτ) using 2; ring,
   by convert (tendsto_partialSpace_jointField_right a hV₀ hV₁ hz hz0_snd hτ).sub
        (tendsto_partialSpace_jointField_left a hV₀ hV₁ hz hz0_snd hτ) using 2; ring⟩
private lemma tendsto_neg_normalScalarFlux_jump_aux (a : ℝ) {V₀ V₁ : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 < τ) (ν : Fin 2) :
    Tendsto (fun δ ↦ -(normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ δ -
        normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ (-δ))) (𝓝[>] 0)
      (𝓝 (-(normalScalarFluxFromGrad (fourVelocity z τ) (partialTime (freeWave V₀ V₁) (z τ) -
          a / 2 + a / 2 * (fourVelocity z τ 0 + fourVelocity z τ 1))
          (partialSpace (freeWave V₀ V₁) (z τ) -
            a / 2 * (fourVelocity z τ 0 + fourVelocity z τ 1)) ν -
        normalScalarFluxFromGrad (fourVelocity z τ) (partialTime (freeWave V₀ V₁) (z τ) - a / 2 +
          a / 2 * (fourVelocity z τ 0 - fourVelocity z τ 1)) (partialSpace (freeWave V₀ V₁) (z τ) +
            a / 2 * (fourVelocity z τ 0 - fourVelocity z τ 1)) ν))) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ normalScalarFluxFromGrad (fourVelocity z τ) p.1 p.2 ν) := by
    rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl <;>
      simp only [normalScalarFluxFromGrad_def, Fin.sum_univ_two, normalCovector_zero,
        normalCovector_one, scalarEnergyTensorFromGrad_zero_zero,
        scalarEnergyTensorFromGrad_zero_one, scalarEnergyTensorFromGrad_one_zero,
        scalarEnergyTensorFromGrad_one_one] <;> fun_prop
  simpa only [Function.comp_apply, ← sub_eq_add_neg, normalScalarFlux_eq_fromGrad] using
    (((hc.tendsto _).comp ((tendsto_partialTime_jointField_right a hV₀ hV₁ hz hz0_snd hτ
      ).prodMk_nhds (tendsto_partialSpace_jointField_right a hV₀ hV₁ hz hz0_snd hτ))).sub
    ((hc.tendsto _).comp ((tendsto_partialTime_jointField_left a hV₀ hV₁ hz hz0_snd hτ
      ).prodMk_nhds (tendsto_partialSpace_jointField_left a hV₀ hV₁ hz hz0_snd hτ)))).neg
/-- Closed-form spatial (`ν = 1`) self-force limit along `z(τ)` (`τ > 0`). -/
theorem tendsto_neg_normalScalarFlux_jump_one (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    let U := jointField a V₀ V₁ (worldlineSpace z)
    Tendsto (fun δ ↦ -(normalScalarFlux U z 1 τ δ - normalScalarFlux U z 1 τ (-δ))) (𝓝[>] 0)
      (𝓝 (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ))) := by
  have h := tendsto_neg_normalScalarFlux_jump_aux a hV₀ hV₁ hz hz0_snd hτ 1
  rwa [selfForce_one_eq_of_avg (a := a) (d1_V := partialSpace (freeWave V₀ V₁) (z τ))
    (hz.2.2 τ hτ.le).2 (by ring) (by ring) (by ring)] at h
/-- Closed-form temporal (`ν = 0`) energy-flux jump limit along `z(τ)` (`τ > 0`). -/
theorem tendsto_neg_normalScalarFlux_jump_zero (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    let U := jointField a V₀ V₁ (worldlineSpace z)
    Tendsto (fun δ ↦ -(normalScalarFlux U z 0 τ δ - normalScalarFlux U z 0 τ (-δ))) (𝓝[>] 0)
      (𝓝 (-(a ^ 2 / 2) * (fourVelocity z τ 0 - 1) - a * partialTime (freeWave V₀ V₁) (z τ))) := by
  have h := tendsto_neg_normalScalarFlux_jump_aux a hV₀ hV₁ hz hz0_snd hτ 0
  rw [neg_normalScalarFluxJump_zero (hz.2.2 τ hτ.le).2 (a := a) (by ring) (by ring)] at h
  convert h using 2; ring
end RankineHugoniot

section TubeFlux
private lemma partial_jointField_init_ne {a : ℝ} {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0 : (z 0).2 = 0)
    {y : ℝ} (hy : y ≠ 0) :
    partialTime (jointField a V₀ V₁ (worldlineSpace z)) (0, y) =
        partialTime (freeWave V₀ V₁) (0, y) ∧
      partialSpace (jointField a V₀ V₁ (worldlineSpace z)) (0, y) =
        partialSpace (freeWave V₀ V₁) (0, y) + if 0 < y then -(a / 2) else a / 2 := by
  set c : ℝ := if 0 < y then -(a / 2) else a / 2
  have hev : jointField a V₀ V₁ (worldlineSpace z) =ᶠ[𝓝 ((0 : ℝ), y)]
      fun p : ℝ × ℝ ↦ freeWave V₀ V₁ p + c * p.2 := by
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), y) (half_pos (abs_pos.mpr hy))] with p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp
    have hst : statWave a p = c * p.2 ∧ p.1 ≤ |p.2| := by
      rcases lt_or_gt_of_ne hy with h | h
      · have h1 : |p.1| < -p.2 := by rw [abs_of_neg h] at hp; linarith [(abs_lt.mp hp.2).2, hp.1]
        rw [statWave_def, abs_of_neg (by linarith [(abs_lt.mp h1).2]),
          abs_of_neg (by linarith [(abs_lt.mp h1).1]),
          show c = a / 2 from ite_eq_right_iff.mpr fun hg ↦ absurd hg h.not_gt]
        exact ⟨by ring, (abs_lt.mp h1).2.le.trans (neg_le_abs _)⟩
      · have h1 : |p.1| < p.2 := by rw [abs_of_pos h] at hp; linarith [(abs_lt.mp hp.2).1, hp.1]
        rw [statWave_def, abs_of_pos (by linarith [(abs_lt.mp h1).1]),
          abs_of_pos (by linarith [(abs_lt.mp h1).2]),
          show c = -(a / 2) from ite_eq_left_iff.mpr fun hg ↦ absurd h hg]
        exact ⟨by ring, (abs_lt.mp h1).2.le.trans (le_abs_self _)⟩
    rw [jointField_def, hst.1, le_or_gt p.1 0 |>.elim (sourceWave_eq_zero_of_nonpos_fst a _)
      fun h ↦ sourceWave_eq_zero_of_le_abs a hz hz0 h.le hst.2, add_zero]
  have hV := (contDiff_one_freeWave hV₀ hV₁).differentiable one_ne_zero (0, y)
  exact ⟨by rw [partialTime_def]; exact (((hasDerivAt_partialTime hV).add_const (c * y)
      ).congr_of_eventuallyEq
      (hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt)).deriv,
    by rw [partialSpace_def]; simpa [Function.comp_def] using (((hasDerivAt_partialSpace hV).add
      ((hasDerivAt_id y).const_mul c)).congr_of_eventuallyEq
      (hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt)).deriv⟩
private lemma tendsto_cap_of_continuous_sides {g fL fR : ℝ → ℝ} {c ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hL : ContinuousOn fL (Icc (c - ε₀) c)) (hR : ContinuousOn fR (Icc c (c + ε₀)))
    (hgL : ∀ y ∈ Ico (c - ε₀) c, g y = fL y) (hgR : ∀ y ∈ Ioc c (c + ε₀), g y = fR y) :
    Tendsto (fun ε ↦ ∫ x in (c - ε)..(c + ε), g x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨yL, _, hyL⟩ := isCompact_Icc.exists_isMaxOn ⟨c, by linarith, le_rfl⟩ hL.abs
  obtain ⟨yR, _, hyR⟩ := isCompact_Icc.exists_isMaxOn ⟨c, le_rfl, by linarith⟩ hR.abs
  set C := max |fL yL| |fR yR|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ (tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (continuous_const.mul continuous_id : Continuous fun x : ℝ ↦ 2 * C * x).tendsto
        0)))
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hbd : ∀ᵐ x ∂volume, x ∈ Ι (c - ε) (c + ε) → ‖g x‖ ≤ C := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ c} = 0)] with x hne hx
    rw [uIoc_of_le (by linarith [hε.1])] at hx; rw [Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hgL x ⟨by linarith [hx.1, hε.2], h⟩]
      exact (hyL ⟨by linarith [hx.1, hε.2], h.le⟩).trans (le_max_left _ _)
    · rw [hgR x ⟨h, by linarith [hx.2, hε.2]⟩]
      exact (hyR ⟨h.le, by linarith [hx.2, hε.2]⟩).trans (le_max_right _ _)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbd
  rwa [show |(c + ε) - (c - ε)| = 2 * ε by rw [abs_of_pos (by linarith [hε.1])]; ring,
    show C * (2 * ε) = 2 * C * ε by ring] at hn
private lemma continuousOn_set0 {d0 d1 : ℝ → ℝ} {s : Set ℝ} (h0 : ContinuousOn d0 s)
    (h1 : ContinuousOn d1 s) (ν : Fin 2) :
    ContinuousOn (fun y ↦ scalarEnergyTensorFromGrad (d0 y) (d1 y) 0 ν) s := by
  rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl
  · simp only [scalarEnergyTensorFromGrad_zero_zero]; exact ((h0.pow 2).add (h1.pow 2)).div_const 2
  · simp only [scalarEnergyTensorFromGrad_zero_one]; exact (h0.mul h1).neg
/-- Cap vanishing: `∫_{z¹(x₀)-ε}^{z¹(x₀)+ε} T_S^{0 ν}(x₀, x₁) dx₁ → 0` as `ε → 0⁺`. -/
theorem tendsto_cap_scalarEnergyTensor_zero (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (ν : Fin 2) :
    Tendsto (fun ε ↦ ∫ x₁ in (worldlineSpace z x₀ - ε)..(worldlineSpace z x₀ + ε),
        scalarEnergyTensor (jointField a V₀ V₁ (worldlineSpace z)) 0 ν (x₀, x₁))
      (𝓝[>] 0) (𝓝 0) := by
  let W := freeWave V₀ V₁
  have hpt : ContinuousOn (fun y ↦ partialTime W (x₀, y)) univ :=
    ((continuous_partialTime_freeWave hV₀ hV₁).comp (continuous_const.prodMk
      continuous_id)).continuousOn
  have hps : ContinuousOn (fun y ↦ partialSpace W (x₀, y)) univ :=
    ((continuous_partialSpace_freeWave hV₀ hV₁).comp (continuous_const.prodMk
      continuous_id)).continuousOn
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
  · rw [worldlineSpace_zero hz hz0_snd]
    let f s y := scalarEnergyTensorFromGrad (partialTime W (0, y)) (partialSpace W (0, y) + s) 0 ν
    refine tendsto_cap_of_continuous_sides (fL := f (a / 2)) (fR := f (-(a / 2))) one_pos
      (continuousOn_set0 (hpt.mono (subset_univ _))
        ((hps.mono (subset_univ _)).add continuousOn_const) ν)
      (continuousOn_set0 (hpt.mono (subset_univ _))
        ((hps.mono (subset_univ _)).add continuousOn_const) ν)
      (fun y hy ↦ by obtain ⟨ht, hs⟩ := partial_jointField_init_ne (a := a) hV₀ hV₁ hz hz0_snd
                       hy.2.ne
                     rw [scalarEnergyTensor_def, ht, hs,
                       ite_eq_right_iff.mpr fun h ↦ absurd h hy.2.not_gt])
      (fun y hy ↦ by obtain ⟨ht, hs⟩ := partial_jointField_init_ne (a := a) hV₀ hV₁ hz hz0_snd
                       hy.1.ne'
                     rw [scalarEnergyTensor_def, ht, hs,
                       ite_eq_left_iff.mpr fun h ↦ absurd hy.1 h])
  · let c := worldlineSpace z x₀; let ε₀ : ℝ := (x₀ - |c|) / 2
    have hε₀ : 0 < ε₀ := half_pos (sub_pos.mpr (abs_worldlineSpace_lt hz hz0_snd hx₀_pos))
    have hsub y (hy : y ∈ Icc (c - ε₀) (c + ε₀)) : |y| < x₀ := by
      have := abs_add_le c (y - c); rw [add_sub_cancel] at this
      have h2 : |y - c| ≤ ε₀ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hε₀_def : ε₀ = (x₀ - |c|) / 2 := rfl; linarith
    let dS b y := (deriv z (properTimeOfCoord z (sideInv z b (max 0 (x₀ + sideSign b * y))))).1 -
      sideSign b * (deriv z (properTimeOfCoord z (sideInv z b (max 0 (x₀ + sideSign b * y))))).2
    let fS b y := scalarEnergyTensorFromGrad (partialTime W (x₀, y) - a / 2 + a / 2 * dS b y)
      (partialSpace W (x₀, y) + sideSign b * (a / 2 * dS b y)) 0 ν
    have hfS b s (hs : ∀ y ∈ s, x₀ + sideSign b * y ≤ sideChar z b x₀) : ContinuousOn (fS b) s := by
      have hτ := (continuousOn_tauInv_Iic hz hz0_snd b hx₀_pos.le).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hs
      have hd : ContinuousOn (dS b) s :=
        ((continuous_deriv_worldline hz).fst.comp_continuousOn hτ).sub
          (continuousOn_const.mul ((continuous_deriv_worldline hz).snd.comp_continuousOn hτ))
      exact continuousOn_set0 (((hpt.mono (subset_univ _)).sub continuousOn_const).add
        (continuousOn_const.mul hd)) ((hps.mono (subset_univ _)).add
        (continuousOn_const.mul (continuousOn_const.mul hd))) ν
    have hside b y (hc : 0 < x₀ + sideSign b * y) (hs : sideSign b * y < sideSign b * c) :
        scalarEnergyTensor (jointField a V₀ V₁ (worldlineSpace z)) 0 ν (x₀, y) = fS b y := by
      obtain ⟨ht, hs'⟩ := partial_jointField_cone_side a hV₀ hV₁ hz hz0_snd b (x := (x₀, y))
        hx₀_pos hc hs
      rw [scalarEnergyTensor_def, ht, hs']; dsimp only [fS, dS]
      rw [fourVelocity_zero, fourVelocity_one, max_eq_right hc.le]
    refine tendsto_cap_of_continuous_sides hε₀
      (hfS true _ fun y hy ↦ by rw [sideChar_def]; dsimp [sideSign]; linarith [hy.2])
      (hfS false _ fun y hy ↦ by rw [sideChar_def]; dsimp [sideSign]; linarith [hy.1])
      (fun y hy ↦ hside true y
        (by have := abs_lt.mp (hsub y ⟨hy.1, hy.2.le.trans (by linarith)⟩)
            dsimp [sideSign]; linarith)
        (by dsimp [sideSign]; linarith [hy.2]))
      (fun y hy ↦ hside false y
        (by have := abs_lt.mp (hsub y ⟨(by linarith : c - ε₀ ≤ c).trans hy.1.le, hy.2⟩)
            dsimp [sideSign]; linarith) (by dsimp [sideSign]; linarith [hy.1]))
private def twTensor (α β : ℝ → ℝ) (μ ν : Fin 2) (x : ℝ × ℝ) : ℝ :=
  scalarEnergyTensorFromGrad (α (x.1 + x.2) + β (x.1 - x.2)) (α (x.1 + x.2) - β (x.1 - x.2)) μ ν
private def twNormalFlux (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (ν : Fin 2) (τ δ : ℝ) : ℝ :=
  normalScalarFluxFromGrad (fourVelocity z τ) (α ((z τ).1 + ((z τ).2 + δ)) +
    β ((z τ).1 - ((z τ).2 + δ))) (α ((z τ).1 + ((z τ).2 + δ)) - β ((z τ).1 - ((z τ).2 + δ))) ν
private lemma twTensor_zero_eq (α β : ℝ → ℝ) (ν : Fin 2) (x : ℝ × ℝ) :
    twTensor α β 0 ν x = (if ν = 0 then 1 else -1) * α (x.1 + x.2) ^ 2 + β (x.1 - x.2) ^ 2 := by
  rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl <;>
  · simp [twTensor, scalarEnergyTensorFromGrad_zero_zero, scalarEnergyTensorFromGrad_zero_one]
    ring
private lemma twNormalFlux_eq (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (ν : Fin 2) (τ δ : ℝ) :
    twNormalFlux α β z ν τ δ = -(if ν = 0 then 1 else -1) * ((deriv z τ).1 + (deriv z τ).2) *
        α ((z τ).1 + ((z τ).2 + δ)) ^ 2 +
      ((deriv z τ).1 - (deriv z τ).2) * β ((z τ).1 - ((z τ).2 + δ)) ^ 2 := by
  rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl <;>
  · simp [twNormalFlux, normalScalarFluxFromGrad_def, Fin.sum_univ_two, normalCovector_zero,
      normalCovector_one, fourVelocity_zero, fourVelocity_one, scalarEnergyTensorFromGrad_zero_zero,
      scalarEnergyTensorFromGrad_one_zero, scalarEnergyTensorFromGrad_zero_one,
      scalarEnergyTensorFromGrad_one_one]; ring
private lemma twTensor_continuous {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (ν : Fin 2) : Continuous (twTensor α β 0 ν) := by
  simp only [funext (twTensor_zero_eq α β ν)]; fun_prop
private lemma twNormalFlux_continuous {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (ν : Fin 2) :
    Continuous (fun p : ℝ × ℝ ↦ twNormalFlux α β z ν p.1 p.2) := by
  have := continuous_deriv_worldline hz; have := hz.1.continuous
  simp only [funext fun p : ℝ × ℝ ↦ twNormalFlux_eq α β z ν p.1 p.2]; fun_prop
private lemma strip_twFlux_eq_zero {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (ν : Fin 2) {τ₁ τ₂ δ₁ δ₂ : ℝ} :
    (∫ x₁ in ((z τ₂).2 + δ₁)..((z τ₂).2 + δ₂), twTensor α β 0 ν ((z τ₂).1, x₁)) -
      (∫ x₁ in ((z τ₁).2 + δ₁)..((z τ₁).2 + δ₂), twTensor α β 0 ν ((z τ₁).1, x₁)) +
      ∫ τ in τ₁..τ₂, (twNormalFlux α β z ν τ δ₂ - twNormalFlux α β z ν τ δ₁) = 0 := by
  let s : ℝ := if ν = 0 then 1 else -1
  let A u := ∫ r in (0 : ℝ)..u, α r ^ 2; let B v := ∫ r in (0 : ℝ)..v, β r ^ 2
  have hA u : HasDerivAt A (α u ^ 2) u := ((hα.pow 2).integral_hasStrictDerivAt 0 u).hasDerivAt
  have hB v : HasDerivAt B (β v ^ 2) v := ((hβ.pow 2).integral_hasStrictDerivAt 0 v).hasDerivAt
  let F τ y := s * A ((z τ).1 + y) - B ((z τ).1 - y)
  have hcap τ : (∫ x₁ in ((z τ).2 + δ₁)..((z τ).2 + δ₂), twTensor α β 0 ν ((z τ).1, x₁)) =
      F τ ((z τ).2 + δ₂) - F τ ((z τ).2 + δ₁) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ by
      rw [twTensor_zero_eq]; exact ((((hA _).comp y ((hasDerivAt_id y).const_add _)).const_mul s
        ).fun_sub ((hB _).comp y ((hasDerivAt_id y).const_sub _))).congr_deriv (by dsimp [s]; ring))
      (((twTensor_continuous hα hβ ν).comp (continuous_const.prodMk
        continuous_id)).intervalIntegrable _ _)
  have hQ : ∀ τ ∈ [[τ₁, τ₂]], HasDerivAt (fun t ↦ F t ((z t).2 + δ₂) - F t ((z t).2 + δ₁))
      (-(twNormalFlux α β z ν τ δ₂ - twNormalFlux α β z ν τ δ₁)) τ := fun τ _ ↦ by
    have hzd := (hz.1.differentiable one_ne_zero τ).hasDerivAt
    have hz1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hzd
    have hz2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hzd
    have ht δ : HasDerivAt (fun t ↦ F t ((z t).2 + δ)) (-twNormalFlux α β z ν τ δ) τ := by
      rw [twNormalFlux_eq]; exact ((((hA _).comp τ (hz1.fun_add (hz2.add_const δ))).const_mul s
        ).fun_sub ((hB _).comp τ (hz1.fun_sub (hz2.add_const δ)))).congr_deriv (by dsimp [s]; ring)
    exact ((ht δ₂).fun_sub (ht δ₁)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
    ((((twNormalFlux_continuous hα hβ hz ν).comp (continuous_id.prodMk continuous_const)).sub
      ((twNormalFlux_continuous hα hβ hz ν).comp (continuous_id.prodMk continuous_const))
      ).intervalIntegrable _ _).neg
  rw [intervalIntegral.integral_neg] at hftc; rw [hcap τ₂, hcap τ₁]; linarith
private def alpha0 (a : ℝ) (V₀ V₁ : ℝ → ℝ) (u : ℝ) : ℝ := (1 / 2) * (deriv V₀ u + V₁ u) - a / 4
private def beta0 (a : ℝ) (V₀ V₁ : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / 2) * (-deriv V₀ (-v) + V₁ (-v)) - a / 4
private def sideClamp (a : ℝ) (z : ℝ → ℝ × ℝ) (b : Bool) (T : ℝ) (g : ℝ → ℝ) (w : ℝ) : ℝ :=
  let d := deriv z (properTimeOfCoord z (sideInv z b (min (max 0 w) (sideChar z b T))))
  g w + (a / 2) * (d.1 - sideSign b * d.2)
private lemma continuous_sideClamp (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0 : (z 0).2 = 0) (b : Bool) {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : Continuous g) : Continuous (sideClamp a z b T g) := by
  have hfT : 0 ≤ sideChar z b T :=
    sideChar_zero hz hz0 b ▸ (strictMonoOn_sideChar hz b).monotoneOn le_rfl hT hT
  have hτ := (continuousOn_properTimeOfCoord_Ici hz).comp_continuous
    ((continuousOn_sideInv_Icc hz hz0 b hT).comp_continuous
      ((continuous_const.max continuous_id).min continuous_const)
      fun _ ↦ ⟨le_min (le_max_left _ _) hfT, min_le_right _ _⟩) fun _ ↦ sideInv_nonneg _ _ _
  exact hg.add (continuous_const.mul (((continuous_deriv_worldline hz).fst.comp hτ).sub
    (continuous_const.mul ((continuous_deriv_worldline hz).snd.comp hτ))))

section PrivFlux
variable (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁)
  {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0 : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0))
include a hV₀ hV₁ hz hz0 hz_d0
private lemma scalarEnergyTensor_jointField_eq_tw_side (b : Bool) {T t y : ℝ} (hT : 0 ≤ T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hside : sideSign b * y < sideSign b * worldlineSpace z t) :
    ∀ μ ν : Fin 2, scalarEnergyTensor (jointField a V₀ V₁ (worldlineSpace z)) μ ν (t, y) =
      twTensor (if b then sideClamp a z true T (alpha0 a V₀ V₁) else alpha0 a V₀ V₁)
        (if b then beta0 a V₀ V₁ else sideClamp a z false T (beta0 a V₀ V₁)) μ ν (t, y) := by
  have hfT : 0 ≤ sideChar z b T :=
    sideChar_zero hz hz0 b ▸ (strictMonoOn_sideChar hz b).monotoneOn le_rfl hT hT
  have hw_le : t + sideSign b * y ≤ sideChar z b T :=
    (show t + sideSign b * y ≤ sideChar z b t by rw [sideChar_def]; linarith).trans
      ((strictMonoOn_sideChar hz b).monotoneOn ht0 hT htT)
  have hmin : min (max 0 (t + sideSign b * y)) (sideChar z b T) = max 0 (t + sideSign b * y) :=
    min_eq_left (max_le hfT hw_le)
  let d := (deriv z (properTimeOfCoord z
    (sideInv z b (min (max 0 (t + sideSign b * y)) (sideChar z b T))))).1 -
    sideSign b * (deriv z (properTimeOfCoord z
      (sideInv z b (min (max 0 (t + sideSign b * y)) (sideChar z b T))))).2
  have hpart : partialTime (jointField a V₀ V₁ (worldlineSpace z)) (t, y) =
        partialTime (freeWave V₀ V₁) (t, y) - a / 2 + (a / 2) * d ∧
      partialSpace (jointField a V₀ V₁ (worldlineSpace z)) (t, y) =
        partialSpace (freeWave V₀ V₁) (t, y) + sideSign b * ((a / 2) * d) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [worldlineSpace_zero hz hz0] at hside; simp only [mul_zero] at hside
      obtain ⟨h1, h2⟩ := partial_jointField_init_ne (a := a) hV₀ hV₁ hz hz0 (y := y)
        (fun h ↦ by simp [h] at hside)
      have hif : (if 0 < y then -(a / 2) else a / 2) = sideSign b * (a / 2) := by
        cases b with
        | true => simp only [sideSign, ↓reduceIte, one_mul] at hside ⊢
                  exact ite_eq_right_iff.mpr fun h ↦ absurd h hside.not_gt
        | false => simp only [sideSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hside ⊢
                   exact ite_eq_left_iff.mpr fun h ↦ absurd h (by linarith)
      rw [h1, h2, hif]; dsimp only [d]; rw [hmin, zero_add, max_eq_left hside.le,
        sideInv_zero hz hz0, properTimeOfCoord_zero hz, hz_d0]
      simp only [mul_zero, sub_zero, mul_one, and_true]; ring
    · have hp := partial_eq_of_eventuallyEq_add_char (sideSign b) hV₀ hV₁ (a := a) (x := (t, y))
        (jointField_eventuallyEq_side hz hz0 b ht_pos hside)
        (hasDerivAt_sideSelf_of_le hz hz0 hz_d0 b hT (u := t + sideSign b * y) hw_le)
      dsimp only [d]; rw [hmin]; exact ⟨by linarith [hp.1], by rw [hp.2]; ring⟩
  intro μ ν
  rw [scalarEnergyTensor_def, hpart.1, hpart.2,
    partialTime_freeWave (hV₀.differentiable one_ne_zero) hV₁,
    partialSpace_freeWave (hV₀.differentiable one_ne_zero) hV₁]
  cases b <;>
  · simp only [twTensor, sideClamp, alpha0, beta0, sideSign, d, ↓reduceIte, Bool.false_eq_true,
      one_mul, neg_one_mul, ← sub_eq_add_neg]
    rw [add_comm t y, show -(t - y) = y - t by ring]
    exact congrArg₂ (fun u v ↦ scalarEnergyTensorFromGrad u v μ ν) (by ring) (by ring)
private lemma tw_flux_sides_data {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    let T := (z T₀).1
    Continuous (alpha0 a V₀ V₁) ∧ Continuous (beta0 a V₀ V₁) ∧
      Continuous (sideClamp a z true T (alpha0 a V₀ V₁)) ∧
      Continuous (sideClamp a z false T (beta0 a V₀ V₁)) ∧
      ∀ (ν : Fin 2) {τ δ : ℝ}, 0 ≤ τ → τ ≤ T₀ → 0 < δ →
        normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ δ =
          twNormalFlux (alpha0 a V₀ V₁) (sideClamp a z false T (beta0 a V₀ V₁)) z ν τ δ ∧
        normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ (-δ) =
          twNormalFlux (sideClamp a z true T (alpha0 a V₀ V₁)) (beta0 a V₀ V₁) z ν τ (-δ) := by
  have hT := hT₀.trans (le_worldline_fst hz hT₀)
  have hα0 : Continuous (alpha0 a V₀ V₁) :=
    (continuous_const.mul (hV₀.continuous_deriv_one.add hV₁)).sub continuous_const
  have hβ0 : Continuous (beta0 a V₀ V₁) := (continuous_const.mul
    ((hV₀.continuous_deriv_one.comp continuous_neg).neg.add (hV₁.comp continuous_neg))).sub
    continuous_const
  refine ⟨hα0, hβ0, continuous_sideClamp a hz hz0 true hT hα0,
    continuous_sideClamp a hz hz0 false hT hβ0, fun ν τ δ hτ0 hτT₀ hδ ↦ ?_⟩
  have hτT := (strictMonoOn_worldline_fst hz).monotoneOn hτ0 hT₀ hτT₀
  have ht0 := hτ0.trans (le_worldline_fst hz hτ0)
  have hR := scalarEnergyTensor_jointField_eq_tw_side a hV₀ hV₁ hz hz0 hz_d0 false hT ht0 hτT
    (y := (z τ).2 + δ) (by rw [worldlineSpace_worldline_fst hz hτ0]; dsimp [sideSign]; linarith)
  have hL := scalarEnergyTensor_jointField_eq_tw_side a hV₀ hV₁ hz hz0 hz_d0 true hT ht0 hτT
    (y := (z τ).2 + -δ) (by rw [worldlineSpace_worldline_fst hz hτ0]; dsimp [sideSign]; linarith)
  simp only [↓reduceIte, Bool.false_eq_true] at hR hL
  exact ⟨by simp only [normalScalarFlux_def, twNormalFlux, normalScalarFluxFromGrad_def,
      Fin.sum_univ_two, hR 0 ν, hR 1 ν]; rfl,
    by simp only [normalScalarFlux_def, twNormalFlux, normalScalarFluxFromGrad_def,
      Fin.sum_univ_two, hL 0 ν, hL 1 ν]; rfl⟩
private lemma tw_cap_piece (b : Bool) (ν : Fin 2) {T τ c d : ℝ} (hT : 0 ≤ T) (hτ0 : 0 ≤ τ)
    (hτT : (z τ).1 ≤ T) (hcd : c ≤ d) (hs : if b then d ≤ (z τ).2 else (z τ).2 ≤ c)
    (hα : Continuous (if b then sideClamp a z true T (alpha0 a V₀ V₁) else alpha0 a V₀ V₁))
    (hβ : Continuous (if b then beta0 a V₀ V₁ else sideClamp a z false T (beta0 a V₀ V₁))) :
    let α := if b then sideClamp a z true T (alpha0 a V₀ V₁) else alpha0 a V₀ V₁
    let β := if b then beta0 a V₀ V₁ else sideClamp a z false T (beta0 a V₀ V₁)
    IntervalIntegrable (fun x₁ ↦ scalarEnergyTensor (jointField a V₀ V₁ (worldlineSpace z)) 0 ν
      ((z τ).1, x₁)) volume c d ∧
      (∫ x₁ in c..d, scalarEnergyTensor (jointField a V₀ V₁ (worldlineSpace z)) 0 ν ((z τ).1, x₁)) =
        ∫ x₁ in c..d, twTensor α β 0 ν ((z τ).1, x₁) := by
  have hint := ((twTensor_continuous hα hβ ν).comp
    ((continuous_const (y := (z τ).1)).prodMk continuous_id)).intervalIntegrable (μ := volume) c d
  have hae : ∀ᵐ x₁ ∂volume, x₁ ∈ Ι c d → twTensor
      (if b then sideClamp a z true T (alpha0 a V₀ V₁) else alpha0 a V₀ V₁)
      (if b then beta0 a V₀ V₁ else sideClamp a z false T (beta0 a V₀ V₁)) 0 ν ((z τ).1, x₁) =
      scalarEnergyTensor (jointField a V₀ V₁ (worldlineSpace z)) 0 ν ((z τ).1, x₁) := by
    rw [uIoc_of_le hcd]
    filter_upwards [ae_iff.mpr (by simp : volume {x₁ : ℝ | ¬x₁ ≠ d} = 0)] with x₁ hne hx₁
    refine (scalarEnergyTensor_jointField_eq_tw_side a hV₀ hV₁ hz hz0 hz_d0 b hT
      (hτ0.trans (le_worldline_fst hz hτ0)) hτT (y := x₁) ?_ 0 ν).symm
    rw [worldlineSpace_worldline_fst hz hτ0]; cases b <;> dsimp [sideSign] at hs ⊢ <;>
      linarith [hx₁.1, lt_of_le_of_ne hx₁.2 hne]
  exact ⟨hint.congr_ae ((ae_restrict_iff' (μ := volume) measurableSet_uIoc).mpr hae),
    (intervalIntegral.integral_congr_ae hae).symm⟩
private lemma normalScalarFlux_tw_bound (ν : Fin 2) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ, (∀ ε ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun τ ↦
      normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ ε -
        normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ (-ε)) volume 0 T) ∧
      ∀ τ ∈ Icc 0 T, ∀ ε ∈ Ioc (0 : ℝ) 1,
        |normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ ε -
          normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ (-ε)| ≤ M := by
  obtain ⟨hα0, hβ0, hαL, hβR, hnf⟩ := tw_flux_sides_data a hV₀ hV₁ hz hz0 hz_d0 hT
  let G (p : ℝ × ℝ) := twNormalFlux (alpha0 a V₀ V₁) (sideClamp a z false (z T).1
    (beta0 a V₀ V₁)) z ν p.1 p.2 - twNormalFlux (sideClamp a z true (z T).1 (alpha0 a V₀ V₁))
    (beta0 a V₀ V₁) z ν p.1 (-p.2)
  have hG := (twNormalFlux_continuous hα0 hβR hz ν).sub
    ((twNormalFlux_continuous hαL hβ0 hz ν).comp (continuous_fst.prodMk continuous_snd.neg))
  obtain ⟨p₀, _, hp₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, hT⟩, ⟨le_rfl, zero_le_one⟩⟩ hG.abs.continuousOn
  have heq τ (hτ : τ ∈ Icc 0 T) ε (hε : ε ∈ Ioc (0 : ℝ) 1) :
      normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ ε -
        normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ (-ε) = G (τ, ε) :=
    congrArg₂ (· - ·) (hnf ν hτ.1 hτ.2 hε.1).1 (hnf ν hτ.1 hτ.2 hε.1).2
  refine ⟨|G p₀|, fun ε hε ↦ ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
      0 T).congr fun τ hτ ↦ (heq τ (uIcc_of_le hT ▸ uIoc_subset_uIcc hτ) ε hε).symm,
    fun τ hτ ε hε ↦ by rw [heq τ hτ ε hε]; exact hp₀ ⟨hτ, ⟨hε.1.le, hε.2⟩⟩⟩
end PrivFlux
/-- Exact radius independence of `scalarTubeFlux` for `jointField`. -/
theorem scalarTubeFlux_jointField_independent (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    (hz_d0 : deriv z 0 = (1, 0)) (ν : Fin 2) {τ₁ τ₂ ε₁ ε₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) :
    scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ₁ τ₂ ε₁ =
      scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ₁ τ₂ ε₂ := by
  let U := jointField a V₀ V₁ (worldlineSpace z); let T : ℝ := (z τ₂).1
  have hτ₂ := hτ₁.trans hτ₁₂; have hT : 0 ≤ T := hτ₂.trans (le_worldline_fst hz hτ₂)
  obtain ⟨hα0, hβ0, hαL, hβR, hnf⟩ := tw_flux_sides_data a hV₀ hV₁ hz hz0_snd hz_d0 hτ₂
  let αL := sideClamp a z true T (alpha0 a V₀ V₁); let βR := sideClamp a z false T (beta0 a V₀ V₁)
  have hcap {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : (z τ).1 ≤ T) :
      (∫ x₁ in ((z τ).2 - ε₂)..((z τ).2 + ε₂), scalarEnergyTensor U 0 ν ((z τ).1, x₁)) -
        (∫ x₁ in ((z τ).2 - ε₁)..((z τ).2 + ε₁), scalarEnergyTensor U 0 ν ((z τ).1, x₁)) =
      (∫ x₁ in ((z τ).2 + ε₁)..((z τ).2 + ε₂), twTensor (alpha0 a V₀ V₁) βR 0 ν ((z τ).1, x₁)) +
        ∫ x₁ in ((z τ).2 - ε₂)..((z τ).2 - ε₁), twTensor αL (beta0 a V₀ V₁) 0 ν ((z τ).1, x₁) := by
    have p1 := tw_cap_piece a hV₀ hV₁ hz hz0_snd hz_d0 true ν hT hτ0 hτT (c := (z τ).2 - ε₂)
      (d := (z τ).2 - ε₁) (by linarith) (show (z τ).2 - ε₁ ≤ (z τ).2 from by linarith) hαL hβ0
    have p2 := tw_cap_piece a hV₀ hV₁ hz hz0_snd hz_d0 true ν hT hτ0 hτT (c := (z τ).2 - ε₁)
      (d := (z τ).2) (by linarith) le_rfl hαL hβ0
    have p3 := tw_cap_piece a hV₀ hV₁ hz hz0_snd hz_d0 false ν hT hτ0 hτT (c := (z τ).2)
      (d := (z τ).2 + ε₁) (by linarith) le_rfl hα0 hβR
    have p4 := tw_cap_piece a hV₀ hV₁ hz hz0_snd hz_d0 false ν hT hτ0 hτT (c := (z τ).2 + ε₁)
      (d := (z τ).2 + ε₂) (by linarith) (show (z τ).2 ≤ (z τ).2 + ε₁ from by linarith) hα0 hβR
    have ha1 := intervalIntegral.integral_add_adjacent_intervals p1.1 (p2.1.trans p3.1)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (p1.1.trans (p2.1.trans p3.1)) p4.1
    rw [p1.2] at ha1; rw [p4.2] at ha2
    simp only [↓reduceIte, Bool.false_eq_true] at ha1 ha2; dsimp only [U, αL, βR]; linarith
  have hc₁ := hcap hτ₁ ((strictMonoOn_worldline_fst hz).monotoneOn hτ₁ hτ₂ hτ₁₂)
  have hc₂ := hcap hτ₂ le_rfl
  have hGR := strip_twFlux_eq_zero hα0 hβR hz ν (τ₁ := τ₁) (τ₂ := τ₂) (δ₁ := ε₁) (δ₂ := ε₂)
  have hGL := strip_twFlux_eq_zero hαL hβ0 hz ν (τ₁ := τ₁) (τ₂ := τ₂) (δ₁ := -ε₂) (δ₂ := -ε₁)
  simp only [← sub_eq_add_neg] at hGL
  have hlat {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) (δ : ℝ) :
      IntervalIntegrable (fun τ ↦ twNormalFlux α β z ν τ δ) volume τ₁ τ₂ :=
    ((twNormalFlux_continuous hα hβ hz ν).comp (continuous_id.prodMk continuous_const)
      ).intervalIntegrable _ _
  have hcongr {δ : ℝ} (hδ : 0 < δ) : (∫ τ in τ₁..τ₂,
      (normalScalarFlux U z ν τ δ - normalScalarFlux U z ν τ (-δ))) = ∫ τ in τ₁..τ₂,
      (twNormalFlux (alpha0 a V₀ V₁) βR z ν τ δ - twNormalFlux αL (beta0 a V₀ V₁) z ν τ (-δ)) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ' := uIcc_of_le hτ₁₂ ▸ hτ; have h := hnf ν (hτ₁.trans hτ'.1) hτ'.2 hδ; rw [h.1, h.2]
  rw [scalarTubeFlux_def, scalarTubeFlux_def, hcongr (hε₁.trans_le hε₁₂), hcongr hε₁,
    intervalIntegral.integral_sub (hlat hα0 hβR ε₂) (hlat hαL hβ0 (-ε₂)),
    intervalIntegral.integral_sub (hlat hα0 hβR ε₁) (hlat hαL hβ0 (-ε₁))]
  rw [intervalIntegral.integral_sub (hlat hα0 hβR ε₂) (hlat hα0 hβR ε₁)] at hGR
  rw [intervalIntegral.integral_sub (hlat hαL hβ0 (-ε₁)) (hlat hαL hβ0 (-ε₂))] at hGL
  linarith
private lemma scalarTubeFlux_jointField_eq_neg_integral_jump (a : ℝ) {V₀ V₁ : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0 : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) (ν : Fin 2) {τ₁ τ₂ ε : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hτ₁₂ : τ₁ ≤ τ₂) (hε : 0 < ε) {force : ℝ → ℝ} (hforce : ∀ τ > 0, Tendsto (fun δ ↦
      -(normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ δ -
        normalScalarFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ (-δ)))
      (𝓝[>] 0) (𝓝 (force τ))) :
    scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ₁ τ₂ ε =
      -∫ τ in τ₁..τ₂, force τ := by
  have hτ₂ := hτ₁.trans hτ₁₂
  obtain ⟨M, hint, hbd⟩ := normalScalarFlux_tw_bound a hV₀ hV₁ hz hz0 hz_d0 ν hτ₂
  have hsub : [[τ₁, τ₂]] ⊆ [[0, τ₂]] := by
    rw [uIcc_of_le hτ₁₂, uIcc_of_le hτ₂]; exact Icc_subset_Icc_left hτ₁
  have hlat := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
        rw [uIoc_of_le hτ₁₂]; exact (((hint δ hδ).neg).mono_set hsub).1.aestronglyMeasurable)
    (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
        exact Eventually.of_forall fun τ hτ ↦ by
          rw [uIoc_of_le hτ₁₂] at hτ; rw [Real.norm_eq_abs, abs_neg]
          exact hbd τ ⟨hτ₁.trans hτ.1.le, hτ.2⟩ δ hδ) intervalIntegrable_const
    (Eventually.of_forall fun τ hτ ↦ hforce τ (hτ₁.trans_lt (uIoc_of_le hτ₁₂ ▸ hτ).1))
  have hc1 := tendsto_cap_scalarEnergyTensor_zero a hV₀ hV₁ hz hz0
    (hτ₁.trans (le_worldline_fst hz hτ₁)) ν
  have hc2 := tendsto_cap_scalarEnergyTensor_zero a hV₀ hV₁ hz hz0
    (hτ₂.trans (le_worldline_fst hz hτ₂)) ν
  rw [worldlineSpace_worldline_fst hz hτ₁] at hc1; rw [worldlineSpace_worldline_fst hz hτ₂] at hc2
  have hlim : Tendsto (fun δ ↦ scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z ν τ₁ τ₂ δ)
      (𝓝[>] 0) (𝓝 (-∫ τ in τ₁..τ₂, force τ)) := by
    have h := (hc2.sub hc1).sub hlat; rw [sub_zero, zero_sub] at h
    refine h.congr fun δ ↦ ?_; rw [scalarTubeFlux_def, intervalIntegral.integral_neg]; ring
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hε)
    fun δ hδ ↦ (scalarTubeFlux_jointField_independent a hV₀ hV₁ hz hz0 hz_d0 ν hτ₁ hτ₁₂
      hδ.1 hδ.2.le).symm)) hlim
/-- Exact spatial (`ν = 1`) world-tube scalar flux identity for `jointField`. -/
theorem scalarTubeFlux_jointField_eq_integral_one (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    (hz_d0 : deriv z 0 = (1, 0)) {τ₁ τ₂ ε : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hε : 0 < ε) :
    scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z 1 τ₁ τ₂ ε = -∫ τ in τ₁..τ₂,
      (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ)) :=
  scalarTubeFlux_jointField_eq_neg_integral_jump a hV₀ hV₁ hz hz0_snd hz_d0 1 hτ₁ hτ₁₂ hε
    fun _ hτ ↦ tendsto_neg_normalScalarFlux_jump_one a hV₀ hV₁ hz hz0_snd hτ
/-- Exact temporal (`ν = 0`) world-tube scalar flux identity for `jointField`. -/
theorem scalarTubeFlux_jointField_eq_integral_zero (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    (hz_d0 : deriv z 0 = (1, 0)) {τ₁ τ₂ ε : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hε : 0 < ε) :
    scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z 0 τ₁ τ₂ ε = -∫ τ in τ₁..τ₂,
      (-(a ^ 2 / 2) * (fourVelocity z τ 0 - 1) - a * partialTime (freeWave V₀ V₁) (z τ)) :=
  scalarTubeFlux_jointField_eq_neg_integral_jump a hV₀ hV₁ hz hz0_snd hz_d0 0 hτ₁ hτ₁₂ hε
    fun _ hτ ↦ tendsto_neg_normalScalarFlux_jump_zero a hV₀ hV₁ hz hz0_snd hτ
/-- Combined exact world-tube scalar flux identities (`ν = 1` and `ν = 0`) for `jointField`. -/
theorem scalarTubeFlux_jointField_eq_integral (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    (hz_d0 : deriv z 0 = (1, 0)) {τ₁ τ₂ ε : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hε : 0 < ε) :
    scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z 1 τ₁ τ₂ ε = -∫ τ in τ₁..τ₂,
        (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ)) ∧
      scalarTubeFlux (jointField a V₀ V₁ (worldlineSpace z)) z 0 τ₁ τ₂ ε = -∫ τ in τ₁..τ₂,
        (-(a ^ 2 / 2) * (fourVelocity z τ 0 - 1) - a * partialTime (freeWave V₀ V₁) (z τ)) :=
  ⟨scalarTubeFlux_jointField_eq_integral_one a hV₀ hV₁ hz hz0_snd hz_d0 hτ₁ hτ₁₂ hε,
    scalarTubeFlux_jointField_eq_integral_zero a hV₀ hV₁ hz hz0_snd hz_d0 hτ₁ hτ₁₂ hε⟩
private lemma intervalIntegral_sub_of_hasDerivWithinAt {f f' : ℝ → ℝ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hτ₁₂ : τ₁ ≤ τ₂) (hf' : Continuous f') (hd : ∀ τ ≥ 0, HasDerivWithinAt f (f' τ) (Ici 0) τ) :
    ∫ τ in τ₁..τ₂, f' τ = f τ₂ - f τ₁ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ₁₂
    (fun τ hτ ↦ (hd τ (hτ₁.trans hτ.1)).continuousWithinAt.mono fun _ hs ↦ hτ₁.trans hs.1)
    (fun τ hτ ↦ (hd τ (hτ₁.trans hτ.1.le)).hasDerivAt (Ici_mem_nhds (hτ₁.trans_lt hτ.1)))
    (hf'.intervalIntegrable _ _)
/-- Spatial (`ν = 1`) tubular energy-momentum conservation from the self-force ODE. -/
theorem hasTubularEnergyMomentumConservation_jointField_one (a : ℝ) {V₀ V₁ : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) {p : ℝ → Fin 2 → ℝ}
    (hp : ∀ τ ≥ 0, HasDerivWithinAt (fun s ↦ p s 1) (-(a ^ 2 / 2) * fourVelocity z τ 1 +
      a * partialSpace (freeWave V₀ V₁) (z τ)) (Set.Ici 0) τ) :
    HasTubularEnergyMomentumConservation (jointField a V₀ V₁ (worldlineSpace z)) z p 1 :=
  fun _ _ _ hτ₁ hτ₁₂ hε ↦ by
    have hflux := scalarTubeFlux_jointField_eq_integral_one a hV₀ hV₁ hz hz0_snd hz_d0 hτ₁ hτ₁₂ hε
    have hc : Continuous (fun τ ↦ -(a ^ 2 / 2) * fourVelocity z τ 1 +
        a * partialSpace (freeWave V₀ V₁) (z τ)) := (continuous_const.mul
      (continuous_deriv_worldline hz).snd).add (continuous_const.mul
      ((continuous_partialSpace_freeWave hV₀ hV₁).comp hz.1.continuous))
    linarith [intervalIntegral_sub_of_hasDerivWithinAt hτ₁ hτ₁₂ hc hp]
/-- Temporal (`ν = 0`) tubular energy-momentum conservation from the energy-balance ODE. -/
theorem hasTubularEnergyMomentumConservation_jointField_zero (a : ℝ) {V₀ V₁ : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) (hz_d0 : deriv z 0 = (1, 0)) {p : ℝ → Fin 2 → ℝ}
    (hp : ∀ τ ≥ 0, HasDerivWithinAt (fun s ↦ p s 0) (-(a ^ 2 / 2) * (fourVelocity z τ 0 - 1) -
      a * partialTime (freeWave V₀ V₁) (z τ)) (Set.Ici 0) τ) :
    HasTubularEnergyMomentumConservation (jointField a V₀ V₁ (worldlineSpace z)) z p 0 :=
  fun _ _ _ hτ₁ hτ₁₂ hε ↦ by
    have hflux := scalarTubeFlux_jointField_eq_integral_zero a hV₀ hV₁ hz hz0_snd hz_d0 hτ₁ hτ₁₂ hε
    have hc : Continuous (fun τ ↦ -(a ^ 2 / 2) * (fourVelocity z τ 0 - 1) -
        a * partialTime (freeWave V₀ V₁) (z τ)) := (continuous_const.mul
      ((continuous_deriv_worldline hz).fst.sub continuous_const)).sub (continuous_const.mul
      ((continuous_partialTime_freeWave hV₀ hV₁).comp hz.1.continuous))
    linarith [intervalIntegral_sub_of_hasDerivWithinAt hτ₁ hτ₁₂ hc hp]
/-- Derivation of the closed-form self-force law from tubular conservation (`ν = 1`). -/
theorem forceLaw_jointField_of_tubularConservation (a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    (hz_d0 : deriv z 0 = (1, 0)) {p : ℝ → Fin 2 → ℝ}
    (hcons : HasTubularEnergyMomentumConservation (jointField a V₀ V₁ (worldlineSpace z)) z p 1) :
    (∀ τ ≥ 0, HasDerivWithinAt (fun s ↦ p s 1) (-(a ^ 2 / 2) * fourVelocity z τ 1 +
      a * partialSpace (freeWave V₀ V₁) (z τ)) (Set.Ici 0) τ) ∧
    (∀ τ > 0, HasDerivAt (fun s ↦ p s 1) (-(a ^ 2 / 2) * fourVelocity z τ 1 +
      a * partialSpace (freeWave V₀ V₁) (z τ)) τ) := by
  let jump τ := -(-(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ))
  have hb {T : ℝ} (hT : 0 < T) := normalScalarFlux_tw_bound a hV₀ hV₁ hz hz0_snd hz_d0 1 hT.le
  simpa only [jump, neg_neg] using forceLaw_of_tubularConservation (z := z) (p := p) (jump := jump)
    hz (fun _ hx₀ ↦ tendsto_cap_scalarEnergyTensor_zero a hV₀ hV₁ hz hz0_snd hx₀ 1) hcons
    (((continuous_const.mul (continuous_deriv_worldline hz).snd).add (continuous_const.mul
      ((continuous_partialSpace_freeWave hV₀ hV₁).comp hz.1.continuous))).neg.continuousOn)
    (fun _ hτ ↦ by simpa only [jump, neg_neg] using
      (tendsto_neg_normalScalarFlux_jump_one a hV₀ hV₁ hz hz0_snd hτ).neg)
    (fun _ hT ↦ ⟨1, one_pos, (hb hT).choose_spec.1⟩)
    (fun _ hT ↦ ⟨1, one_pos, (hb hT).choose, (hb hT).choose_spec.2⟩)
/-- Automatic temporal balance along `z(τ)` for `p = dynamicalMomentum` when `0 < m(τ)`. -/
theorem hasDerivWithinAt_dynamicalMomentum_zero_of_one (m_bare a : ℝ) {V₀ V₁ : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hm : 0 < dynamicalMassProper m_bare a (jointField a V₀ V₁ (worldlineSpace z)) z τ)
    (hp1 : HasDerivWithinAt (fun s ↦ dynamicalMomentum m_bare a
        (jointField a V₀ V₁ (worldlineSpace z)) z s 1) (-(a ^ 2 / 2) * fourVelocity z τ 1 +
      a * partialSpace (freeWave V₀ V₁) (z τ)) (Set.Ici 0) τ) :
    HasDerivWithinAt (fun s ↦ dynamicalMomentum m_bare a
        (jointField a V₀ V₁ (worldlineSpace z)) z s 0) (-(a ^ 2 / 2) * (fourVelocity z τ 0 - 1) -
      a * partialTime (freeWave V₀ V₁) (z τ)) (Set.Ici 0) τ := by
  let W := freeWave V₀ V₁; let U := jointField a V₀ V₁ (worldlineSpace z)
  let m := dynamicalMassProper m_bare a U z; let p1 s := dynamicalMomentum m_bare a U z s 1
  have hV := (contDiff_one_freeWave hV₀ hV₁).differentiable one_ne_zero
  have hz_diff := (hz.1.differentiable one_ne_zero τ).hasDerivAt
  have hV_comp : HasDerivAt (fun s ↦ W (z s))
      (partialTime W (z τ) * (deriv z τ).1 + partialSpace W (z τ) * (deriv z τ).2) τ := by
    obtain ⟨hpt, hps⟩ := fderiv_basis_eq_partial (hV (z τ))
    refine ((hV (z τ)).hasFDerivAt.comp_hasDerivAt τ hz_diff).congr_deriv ?_
    conv_lhs => rw [show deriv z τ = (deriv z τ).1 • ((1 : ℝ), (0 : ℝ)) +
      (deriv z τ).2 • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpt, hps]; ring
  have hU_on s (hs : s ∈ Ici (0 : ℝ)) : U (z s) = W (z s) - (a / 2) * (z s).1 + (a / 2) * s := by
    have hc : |(z s).2| ≤ (z s).1 := (eq_or_lt_of_le hs).elim
      (fun h ↦ by rw [← h, hz.2.1, hz0_snd, abs_zero])
      fun h ↦ (abs_worldline_snd_lt_fst hz hz0_snd h).le
    dsimp only [U, W]; rw [jointField_def, statWave_eq_of_abs_le (hs.trans (le_worldline_fst hz hs))
      hc, sourceWave_eval_worldline a hz hs]; ring
  have hm_deriv : HasDerivWithinAt m (-a * (partialTime W (z τ) * (deriv z τ).1 +
      partialSpace W (z τ) * (deriv z τ).2 - (a / 2) * (deriv z τ).1 + a / 2)) (Ici 0) τ := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hz_diff
    have hrhs := (hasDerivWithinAt_const τ (Ici 0) m_bare).fun_sub
      ((((hV_comp.hasDerivWithinAt.fun_sub (hf.hasDerivWithinAt.const_mul (a / 2))).fun_add
        ((hasDerivWithinAt_id τ (Ici 0)).const_mul (a / 2)))).const_mul a)
    refine (hrhs.congr ?_ ?_).congr_deriv (by simp only [ContinuousLinearMap.coe_fst']; ring)
    · intro s hs; dsimp only [m]; rw [dynamicalMassProper_def, hU_on s hs]; rfl
    · dsimp only [m]; rw [dynamicalMassProper_def, hU_on τ hτ]; rfl
  have hsq s (hs : s ∈ Ici (0 : ℝ)) : m s ^ 2 + p1 s ^ 2 = (m s * (deriv z s).1) ^ 2 := by
    dsimp only [p1]; rw [dynamicalMomentum_def, fourVelocity_one]
    linear_combination -(m s ^ 2) * (hz.2.2 s hs).2
  have hsqrt s (hs : s ∈ Ici (0 : ℝ)) (hms : 0 < m s) :
      dynamicalMomentum m_bare a U z s 0 = Real.sqrt (m s ^ 2 + p1 s ^ 2) := by
    rw [dynamicalMomentum_def, fourVelocity_zero, hsq s hs,
      Real.sqrt_sq (mul_nonneg hms.le (hz.2.2 s hs).1.le)]
  refine (((hm_deriv.fun_pow 2).fun_add ((hp1 : HasDerivWithinAt p1 _ (Ici 0) τ).fun_pow 2)).sqrt
    (by nlinarith [sq_pos_of_pos hm, sq_nonneg (p1 τ)])).congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin, hm_deriv.continuousWithinAt.eventually_mem
        (isOpen_Ioi.mem_nhds hm)] with s hs hms
      exact hsqrt s hs hms) (hsqrt τ hτ hm) |>.congr_deriv
    (by obtain ⟨hu0, hnorm⟩ := hz.2.2 τ hτ
        rw [hsq τ hτ, Real.sqrt_sq (mul_nonneg hm.le hu0.le), dynamicalMomentum_def,
          fourVelocity_zero, fourVelocity_one]
        have hm_ne : m τ ≠ 0 := hm.ne'; have hu0_ne : (deriv z τ).1 ≠ 0 := hu0.ne'
        field_simp [hm_ne, hu0_ne]; linear_combination 2 * a ^ 2 * m τ * hnorm)
/-- Global temporal (`ν = 0`) tubular conservation for `dynamicalMomentum`. -/
theorem hasTubularEnergyMomentumConservation_dynamicalMomentum_zero_of_one
    (m_bare a : ℝ) {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁)
    {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    (hz_d0 : deriv z 0 = (1, 0))
    (hm : ∀ τ ≥ 0, 0 < dynamicalMassProper m_bare a (jointField a V₀ V₁ (worldlineSpace z)) z τ)
    (hp1 : ∀ τ ≥ 0, HasDerivWithinAt
      (fun s ↦ dynamicalMomentum m_bare a (jointField a V₀ V₁ (worldlineSpace z)) z s 1)
      (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * partialSpace (freeWave V₀ V₁) (z τ))
      (Set.Ici 0) τ) :
    HasTubularEnergyMomentumConservation (jointField a V₀ V₁ (worldlineSpace z)) z
      (dynamicalMomentum m_bare a (jointField a V₀ V₁ (worldlineSpace z)) z) 0 :=
  hasTubularEnergyMomentumConservation_jointField_zero a hV₀ hV₁ hz hz0_snd hz_d0 fun τ hτ ↦
    hasDerivWithinAt_dynamicalMomentum_zero_of_one m_bare a hV₀ hV₁ hz hz0_snd hτ (hm τ hτ)
      (hp1 τ hτ)
end TubeFlux

end Papers.arxiv_2307_03149
end
end
