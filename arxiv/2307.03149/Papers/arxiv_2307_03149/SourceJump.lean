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

public import Papers.arxiv_2307_03149.WaveCauchy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Retarded Source Wave Characteristics, Inverses, Continuity, and Lipschitz Bounds

Formalizes characteristic travel-time coordinates, forward inverses, closed-form evaluation,
forward-half-plane continuity, global characteristic bijections, and global Lipschitz regularity
for `W_source` and `U = V + U_stat + W_source` in Sections 3.1–3.2 of Frolov, Leigh, and
Tahvildar-Zadeh, *Joint evolution of a Lorentz-covariant massless scalar field and its point-charge
source in one space dimension* (arXiv:2307.03149).

## Main declarations
* `charPlus`, `charMinus`, `charPlusInv`, `charMinusInv`, `charPlus_def`, `charMinus_def`,
  `charPlusInv_def`, `charMinusInv_def`.
* `properTimeOfCoord_zero`, `worldlineSpace_zero`, `charPlus_zero`, `charMinus_zero`,
  `abs_worldline_snd_lt_fst`, `abs_worldlineSpace_lt`, `strictMonoOn_charPlus`,
  `strictMonoOn_charMinus`, `abs_worldlineSpace_sub_le`, `hasDerivWithinAt_charPlus`,
  `hasDerivAt_charPlus`, `hasDerivWithinAt_charMinus`, `hasDerivAt_charMinus`.
* `charPlusInv_mem_and_eq`, `charMinusInv_mem_and_eq`, `charPlusInv_charPlus`,
  `charMinusInv_charMinus`, `charPlusInv_zero`, `charMinusInv_zero`,
  `hasDerivWithinAt_charPlusInv`, `hasDerivAt_charPlusInv`, `hasDerivWithinAt_charMinusInv`,
  `hasDerivAt_charMinusInv`.
* `sourceWave_eval_worldline`, `sourceWave_eq_zero_of_nonpos_fst`, `sourceWave_eq_zero_of_le_abs`,
  `existsUnique_charPlus_eq`, `sourceWave_eq_of_le_worldlineSpace`,
  `existsUnique_charMinus_eq`, `sourceWave_eq_of_worldlineSpace_le`,
  `sourceWave_eq_charPlusInv`, `sourceWave_eq_charMinusInv`, `continuousOn_sourceWave`,
  `continuousOn_jointField`.
* `bijOn_charPlus`, `bijOn_charMinus`, `exists_lipschitzOnWith_sourceWave`,
  `exists_lipschitzOnWith_jointField`.

## Source correspondence
* `FLTZ_joint_evol_final.tex`:
  Section 3.1, Section 3.2 (`\label{Duhamel}`, Porism after
  `\label{Global Int}`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal

section Characteristics
/-- Right-moving characteristic coordinate `s + z¹(s)` along `worldlineSpace z`. -/
def charPlus (z : ℝ → ℝ × ℝ) (s : ℝ) : ℝ := s + worldlineSpace z s
/-- Definitional unfolding of `charPlus`. -/
theorem charPlus_def (z : ℝ → ℝ × ℝ) (s : ℝ) : charPlus z s = s + worldlineSpace z s := by rfl
/-- Left-moving characteristic coordinate `s - z¹(s)` along `worldlineSpace z`. -/
def charMinus (z : ℝ → ℝ × ℝ) (s : ℝ) : ℝ := s - worldlineSpace z s
/-- Definitional unfolding of `charMinus`. -/
theorem charMinus_def (z : ℝ → ℝ × ℝ) (s : ℝ) : charMinus z s = s - worldlineSpace z s := by rfl
/-- Forward inverse of `charPlus z` on `[0, ∞)` (defaulting to `0` outside its range). -/
def charPlusInv (z : ℝ → ℝ × ℝ) (u : ℝ) : ℝ := by
  classical exact if h : ∃ s : ℝ, 0 ≤ s ∧ charPlus z s = u then Classical.choose h else 0
/-- Definitional unfolding of `charPlusInv`. -/
theorem charPlusInv_def (z : ℝ → ℝ × ℝ) (u : ℝ) : charPlusInv z u = by
    classical exact if h : ∃ s : ℝ, 0 ≤ s ∧ charPlus z s = u then Classical.choose h else 0 :=
  by rfl
/-- Forward inverse of `charMinus z` on `[0, ∞)` (defaulting to `0` outside its range). -/
def charMinusInv (z : ℝ → ℝ × ℝ) (v : ℝ) : ℝ := by
  classical exact if h : ∃ s : ℝ, 0 ≤ s ∧ charMinus z s = v then Classical.choose h else 0
/-- Definitional unfolding of `charMinusInv`. -/
theorem charMinusInv_def (z : ℝ → ℝ × ℝ) (v : ℝ) : charMinusInv z v = by
    classical exact if h : ∃ s : ℝ, 0 ≤ s ∧ charMinus z s = v then Classical.choose h else 0 :=
  by rfl

private lemma strictMonoOn_properCharSign {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℝ → ℝ × ℝ}
    (hz : IsProperTimeWorldline z) : StrictMonoOn (fun τ ↦ (z τ).1 + σ * (z τ).2) (Ici 0) := by
  have hd : ∀ τ, HasDerivAt (fun τ ↦ (z τ).1 + σ * (z τ).2)
      ((deriv z τ).1 + σ * (deriv z τ).2) τ := fun τ ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ
      (hz.1.differentiable one_ne_zero τ).hasDerivAt).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ
        (hz.1.differentiable one_ne_zero τ).hasDerivAt).const_mul σ)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [(hd s).deriv]; obtain ⟨hpos, _⟩ := hz.2.2 s (interior_subset hs)
  nlinarith [sq_abs (deriv z s).2, sq_abs σ, abs_mul σ (deriv z s).2,
    neg_le_abs (σ * (deriv z s).2), abs_nonneg (deriv z s).2]
private lemma strictMonoOn_properTimeOfCoord {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    StrictMonoOn (properTimeOfCoord z) (Ici 0) := fun _ hs₁ _ hs₂ hlt ↦ by
  by_contra! hle
  have h1 := (strictMonoOn_worldline_fst hz).monotoneOn
    (properTimeOfCoord_nonneg hz hs₂) (properTimeOfCoord_nonneg hz hs₁) hle
  rw [worldline_fst_properTimeOfCoord hz hs₂, worldline_fst_properTimeOfCoord hz hs₁] at h1
  linarith
private lemma continuousOn_properTimeOfCoord {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    ContinuousOn (properTimeOfCoord z) (Ici 0) :=
  Metric.continuousOn_iff.mpr fun _ hx ε hε ↦ ⟨ε, hε, fun _ hy hdist ↦ by
    rw [Real.dist_eq] at hdist ⊢; exact (abs_properTimeOfCoord_sub_le hz hx hy).trans_lt hdist⟩

/-- Evaluation `properTimeOfCoord z 0 = 0` for any proper-time worldline `z`. -/
theorem properTimeOfCoord_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    properTimeOfCoord z 0 = 0 := by
  simpa only [hz.2.1] using properTimeOfCoord_worldline_fst hz (le_refl 0)
/-- Evaluation `worldlineSpace z 0 = 0` when `(z 0).2 = 0`. -/
theorem worldlineSpace_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) : worldlineSpace z 0 = 0 := by
  rw [worldlineSpace_def, properTimeOfCoord_zero hz, hz0_snd]
/-- Evaluation `charPlus z 0 = 0` when `(z 0).2 = 0`. -/
theorem charPlus_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0) :
    charPlus z 0 = 0 := by rw [charPlus_def, worldlineSpace_zero hz hz0_snd, add_zero]
/-- Evaluation `charMinus z 0 = 0` when `(z 0).2 = 0`. -/
theorem charMinus_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0) :
    charMinus z 0 = 0 := by rw [charMinus_def, worldlineSpace_zero hz hz0_snd, sub_zero]

/-- Strict forward light-cone confinement `|z¹(τ)| < z⁰(τ)` for every `τ > 0` when `(z 0).2 = 0`. -/
theorem abs_worldline_snd_lt_fst {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 < τ) : |(z τ).2| < (z τ).1 := by
  have hp := strictMonoOn_properCharSign (σ := 1) (by norm_num) hz le_rfl hτ.le hτ
  have hm := strictMonoOn_properCharSign (σ := -1) (by norm_num) hz le_rfl hτ.le hτ
  simp only [hz.2.1, hz0_snd, mul_zero, add_zero, one_mul, neg_one_mul] at hp hm
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
/-- Strict forward light-cone confinement `|z¹(t)| < t` in coordinate time for every `t > 0`. -/
theorem abs_worldlineSpace_lt {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {t : ℝ} (ht : 0 < t) : |worldlineSpace z t| < t := by
  have hτ : 0 < properTimeOfCoord z t := by
    simpa only [properTimeOfCoord_zero hz] using strictMonoOn_properTimeOfCoord hz le_rfl ht.le ht
  simpa only [worldlineSpace_def, worldline_fst_properTimeOfCoord hz ht.le] using
    abs_worldline_snd_lt_fst hz hz0_snd hτ
private lemma strictMonoOn_charSign {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℝ → ℝ × ℝ}
    (hz : IsProperTimeWorldline z) {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → f s = s + σ * worldlineSpace z s) : StrictMonoOn f (Ici 0) :=
  fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    have h_eq : ∀ s, 0 ≤ s → f s =
        (z (properTimeOfCoord z s)).1 + σ * (z (properTimeOfCoord z s)).2 := fun s hs ↦ by
      simp [hf s hs, worldlineSpace_def, worldline_fst_properTimeOfCoord hz hs]
    rw [h_eq s₁ hs₁, h_eq s₂ hs₂]
    exact strictMonoOn_properCharSign hσ hz (properTimeOfCoord_nonneg hz hs₁)
      (properTimeOfCoord_nonneg hz hs₂) (strictMonoOn_properTimeOfCoord hz hs₁ hs₂ hlt)
/-- Strict monotonicity of `charPlus z` on `[0, ∞)`. -/
theorem strictMonoOn_charPlus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    StrictMonoOn (charPlus z) (Set.Ici 0) :=
  strictMonoOn_charSign (σ := 1) (by norm_num) hz fun _ _ ↦ by rw [charPlus_def, one_mul]
/-- Strict monotonicity of `charMinus z` on `[0, ∞)`. -/
theorem strictMonoOn_charMinus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    StrictMonoOn (charMinus z) (Set.Ici 0) :=
  strictMonoOn_charSign (σ := -1) (by norm_num) hz fun _ _ ↦ by
    rw [charMinus_def, neg_one_mul, sub_eq_add_neg]
/-- Subluminal `1`-Lipschitz displacement bound `|z¹(t₂) - z¹(t₁)| ≤ |t₂ - t₁|` on `[0, ∞)`. -/
theorem abs_worldlineSpace_sub_le {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |worldlineSpace z t₂ - worldlineSpace z t₁| ≤ |t₂ - t₁| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₂ t₁]; exact this ht₂ ht₁ (le_of_not_ge hle)
  have hp := (strictMonoOn_charPlus hz).monotoneOn ht₁ ht₂ hle
  have hm := (strictMonoOn_charMinus hz).monotoneOn ht₁ ht₂ hle
  simp only [charPlus_def, charMinus_def] at hp hm
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Right-sided derivative of `charPlus z` within `[0, ∞)` at `z⁰(τ)` (`τ ≥ 0`). -/
theorem hasDerivWithinAt_charPlus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    HasDerivWithinAt (charPlus z) (1 + (deriv z τ).2 / (deriv z τ).1) (Set.Ici 0) (z τ).1 :=
  (hasDerivWithinAt_id (z τ).1 (Ici 0)).add (hasDerivWithinAt_worldlineSpace hz hτ)
/-- Two-sided derivative of `charPlus z` at `z⁰(τ)` for `τ > 0`. -/
theorem hasDerivAt_charPlus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (charPlus z) (1 + (deriv z τ).2 / (deriv z τ).1) (z τ).1 :=
  (hasDerivAt_id (z τ).1).add (hasDerivAt_worldlineSpace hz hτ)
/-- Right-sided derivative of `charMinus z` within `[0, ∞)` at `z⁰(τ)` (`τ ≥ 0`). -/
theorem hasDerivWithinAt_charMinus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    HasDerivWithinAt (charMinus z) (1 - (deriv z τ).2 / (deriv z τ).1) (Set.Ici 0) (z τ).1 :=
  (hasDerivWithinAt_id (z τ).1 (Ici 0)).sub (hasDerivWithinAt_worldlineSpace hz hτ)
/-- Two-sided derivative of `charMinus z` at `z⁰(τ)` for `τ > 0`. -/
theorem hasDerivAt_charMinus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (charMinus z) (1 - (deriv z τ).2 / (deriv z τ).1) (z τ).1 :=
  (hasDerivAt_id (z τ).1).sub (hasDerivAt_worldlineSpace hz hτ)
private lemma continuousOn_charPlus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    ContinuousOn (charPlus z) (Ici 0) := (continuousOn_id.add
  (hz.1.continuous.snd.comp_continuousOn (continuousOn_properTimeOfCoord hz))).congr fun s _ ↦
    charPlus_def z s
private lemma continuousOn_charMinus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    ContinuousOn (charMinus z) (Ici 0) := (continuousOn_id.sub
  (hz.1.continuous.snd.comp_continuousOn (continuousOn_properTimeOfCoord hz))).congr fun s _ ↦
    charMinus_def z s
private lemma sqrt_worldlineSpace_deriv_eq {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {r : ℝ} (hr : 0 < r) : Real.sqrt (1 - deriv (worldlineSpace z) r ^ 2) =
      ((deriv z (properTimeOfCoord z r)).1)⁻¹ ∧
      HasDerivAt (properTimeOfCoord z) (((deriv z (properTimeOfCoord z r)).1)⁻¹) r := by
  let τ := properTimeOfCoord z r
  have hτ_pos : 0 < τ := by
    simpa only [properTimeOfCoord_zero hz] using strictMonoOn_properTimeOfCoord hz le_rfl hr.le hr
  have hzτ1 : (z τ).1 = r := worldline_fst_properTimeOfCoord hz hr.le
  have hdQ : deriv (worldlineSpace z) r = (deriv z τ).2 / (deriv z τ).1 := by
    have hd := hasDerivAt_worldlineSpace hz hτ_pos; rw [hzτ1] at hd; exact hd.deriv
  obtain ⟨hu0_pos, hnorm⟩ := hz.2.2 τ hτ_pos.le
  have hsqrt : Real.sqrt (1 - deriv (worldlineSpace z) r ^ 2) = ((deriv z τ).1)⁻¹ := by
    rw [hdQ, Real.sqrt_eq_iff_eq_sq (by rw [sub_nonneg, div_pow,
      div_le_one (sq_pos_of_pos hu0_pos)]; linarith) (inv_nonneg.mpr hu0_pos.le), inv_pow]
    field_simp [hu0_pos.ne']; linarith
  have hd_inv := hasDerivAt_properTimeOfCoord hz hτ_pos; rw [hzτ1] at hd_inv; exact ⟨hsqrt, hd_inv⟩
private lemma continuous_deriv_z {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    Continuous (deriv z) := by
  have hfd : Continuous fun τ : ℝ ↦ fderiv ℝ z τ 1 :=
    (hz.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simpa only [fderiv_apply_one_eq_deriv] using hfd
private lemma continuous_clampedTimeDerivInv {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    Continuous fun r : ℝ ↦ ((deriv z (properTimeOfCoord z (max r 0))).1)⁻¹ :=
  ((continuous_deriv_z hz).fst.comp ((continuousOn_properTimeOfCoord hz).comp_continuous
    (continuous_id.max continuous_const) fun r ↦ le_max_right r 0)).inv₀ fun r ↦
    (hz.2.2 _ (properTimeOfCoord_nonneg hz (le_max_right r 0))).1.ne'
private lemma integral_sqrt_worldlineSpace {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {s : ℝ} (hs : 0 ≤ s) : (∫ r in (0 : ℝ)..s, Real.sqrt (1 - deriv (worldlineSpace z) r ^ 2)) =
      properTimeOfCoord z s := by
  have hcongr : ∫ r in (0 : ℝ)..s, Real.sqrt (1 - deriv (worldlineSpace z) r ^ 2) =
      ∫ r in (0 : ℝ)..s, ((deriv z (properTimeOfCoord z (max r 0))).1)⁻¹ := by
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [max_eq_left hr.1.le, (sqrt_worldlineSpace_deriv_eq hz hr.1).1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    ((continuousOn_properTimeOfCoord hz).mono Icc_subset_Ici_self)
    (fun r hr ↦ by simpa only [max_eq_left hr.1.le] using (sqrt_worldlineSpace_deriv_eq hz hr.1).2)
    ((continuous_clampedTimeDerivInv hz).intervalIntegrable 0 s), properTimeOfCoord_zero hz,
    sub_zero]
/-- Exact evaluation `W_source(z(τ)) = (a / 2) τ` of the retarded source field along `z`. -/
theorem sourceWave_eval_worldline (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) : sourceWave a (worldlineSpace z) (z τ) = (a / 2) * τ := by
  have hx₀ : 0 ≤ (z τ).1 := hτ.trans (le_worldline_fst hz hτ)
  rw [show z τ = ((z τ).1, worldlineSpace z (z τ).1) from
      Prod.ext rfl (worldlineSpace_worldline_fst hz hτ).symm,
    sourceWave_worldline hx₀ fun r hr ↦ by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hr.2)] using abs_worldlineSpace_sub_le hz hr.1 hx₀,
    intervalIntegral.integral_const_mul, integral_sqrt_worldlineSpace hz hx₀,
    properTimeOfCoord_worldline_fst hz hτ]
/-- For `x⁰ ≤ 0`, `sourceWave a Q x = 0` identically for every trajectory `Q : ℝ → ℝ`. -/
theorem sourceWave_eq_zero_of_nonpos_fst (a : ℝ) (Q : ℝ → ℝ) {x : ℝ × ℝ} (hx : x.1 ≤ 0) :
    sourceWave a Q x = 0 := by
  rw [sourceWave_def, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx,
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_, neg_zero]
  simp only [indicator_of_notMem (fun h ↦ by linarith [ht.1, h.1, h.2] :
    Q t ∉ Icc (x.2 - (x.1 - t)) (x.2 + (x.1 - t))), mul_zero]
private lemma mem_cone_iff_char {z : ℝ → ℝ × ℝ} {t y r : ℝ} :
    worldlineSpace z r ∈ Icc (y - (t - r)) (y + (t - r)) ↔
      charMinus z r ≤ t - y ∧ charPlus z r ≤ t + y := by
  simp only [mem_Icc, charMinus_def, charPlus_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Outside the open forward light cone (`0 ≤ x⁰ ≤ |x¹|`), `sourceWave a (worldlineSpace z) x = 0`
when `(z 0).2 = 0`. -/
theorem sourceWave_eq_zero_of_le_abs (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) (hy : x.1 ≤ |x.2|) :
    sourceWave a (worldlineSpace z) x = 0 := by
  rw [sourceWave_def, intervalIntegral.integral_of_le hx₀]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
  have hnot : worldlineSpace z r ∉ Icc (x.2 - (x.1 - r)) (x.2 + (x.1 - r)) := by
    rw [mem_cone_iff_char]; rcases le_abs.mp hy with hy_pos | hy_neg
    · exact fun ⟨hm, _⟩ ↦ by
        linarith [charMinus_zero hz hz0_snd, strictMonoOn_charMinus hz le_rfl hr.1.le hr.1]
    · exact fun ⟨_, hp⟩ ↦ by
        linarith [charPlus_zero hz hz0_snd, strictMonoOn_charPlus hz le_rfl hr.1.le hr.1]
  simp only [indicator_of_notMem hnot, mul_zero]
private lemma sourceWave_eq_cutoff {a : ℝ} {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {t y s : ℝ} (hs : s ∈ Icc 0 t)
    (hmem_le : ∀ r ∈ Ioc 0 s, worldlineSpace z r ∈ Icc (y - (t - r)) (y + (t - r)))
    (hnot_gt : ∀ r ∈ Ioc s t, worldlineSpace z r ∉ Icc (y - (t - r)) (y + (t - r))) :
    sourceWave a (worldlineSpace z) (t, y) = (a / 2) * properTimeOfCoord z s := by
  let F : ℝ → ℝ := fun r ↦ (a / 2) * Real.sqrt (1 - deriv (worldlineSpace z) r ^ 2) *
    (Icc (y - (t - r)) (y + (t - r))).indicator (fun _ ↦ (1 : ℝ)) (worldlineSpace z r)
  have hint1 : IntervalIntegrable F volume 0 s :=
    (((continuous_clampedTimeDerivInv hz).const_mul (a / 2)).intervalIntegrable 0 s).congr_ae (by
      rw [uIoc_of_le hs.1]; exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
        simp only [F, max_eq_left hr.1.le, indicator_of_mem (hmem_le r hr), mul_one,
          (sqrt_worldlineSpace_deriv_eq hz hr.1).1])
  have hint2 : IntervalIntegrable F volume s t :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae (by
      rw [uIoc_of_le hs.2]; exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
        simp only [F, indicator_of_notMem (hnot_gt r hr), mul_zero])
  have h1 : ∫ r in (0 : ℝ)..s, F r = (a / 2) * properTimeOfCoord z s := by
    rw [← integral_sqrt_worldlineSpace hz hs.1, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [F, indicator_of_mem (hmem_le r hr), mul_one]
  have h2 : ∫ r in s..t, F r = 0 := by
    rw [intervalIntegral.integral_of_le hs.2]; exact setIntegral_eq_zero_of_forall_eq_zero
      fun r hr ↦ by simp only [F, indicator_of_notMem (hnot_gt r hr), mul_zero]
  rw [sourceWave_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2,
    add_zero]
private lemma existsUnique_forwardChar_eq {f : ℝ → ℝ} (hmono : StrictMonoOn f (Ici 0))
    (hcont : ContinuousOn f (Ici 0)) {t w : ℝ} (ht : 0 ≤ t) (h0 : f 0 ≤ w) (htw : w ≤ f t) :
    ∃! s : ℝ, s ∈ Set.Icc 0 t ∧ f s = w := by
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht (hcont.mono Icc_subset_Ici_self) ⟨h0, htw⟩
  exact ⟨s, ⟨hs, hseq⟩, fun _ ⟨hs', hs'eq⟩ ↦ hmono.injOn hs'.1 hs.1 (hs'eq.trans hseq.symm)⟩
/-- Unique right-moving emission time `s ∈ [0, t]` when `0 ≤ t`, `y ≤ z¹(t)`, and `0 ≤ t + y`. -/
theorem existsUnique_charPlus_eq {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {t y : ℝ} (ht : 0 ≤ t) (hy : y ≤ worldlineSpace z t)
    (hsum : 0 ≤ t + y) : ∃! s : ℝ, s ∈ Set.Icc 0 t ∧ charPlus z s = t + y :=
  existsUnique_forwardChar_eq (strictMonoOn_charPlus hz) (continuousOn_charPlus hz) ht
    (by simpa only [charPlus_zero hz hz0_snd] using hsum) (by rw [charPlus_def]; linarith)
/-- Closed-form `W_source(t, y) = (a / 2) τ⁻¹(s)` on `y ≤ z¹(t)` (`charPlus z s = t + y`). -/
theorem sourceWave_eq_of_le_worldlineSpace (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {t y s : ℝ} (hy : y ≤ worldlineSpace z t) (hs : s ∈ Set.Icc 0 t)
    (hchar : charPlus z s = t + y) :
    sourceWave a (worldlineSpace z) (t, y) = (a / 2) * properTimeOfCoord z s :=
  sourceWave_eq_cutoff hz hs
    (fun _ hr ↦ mem_cone_iff_char.mpr (hchar ▸ ⟨((strictMonoOn_charMinus hz).monotoneOn hr.1.le
      (hs.1.trans hs.2) (hr.2.trans hs.2)).trans (by rw [charMinus_def]; linarith),
      (strictMonoOn_charPlus hz).monotoneOn hr.1.le hs.1 hr.2⟩))
    (fun _ hr hm ↦ not_le_of_gt (strictMonoOn_charPlus hz hs.1 (hs.1.trans hr.1.le) hr.1)
      (hchar ▸ (mem_cone_iff_char.mp hm).2))
/-- Unique left-moving emission time `s ∈ [0, t]` when `0 ≤ t`, `z¹(t) ≤ y`, and `0 ≤ t - y`. -/
theorem existsUnique_charMinus_eq {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {t y : ℝ} (ht : 0 ≤ t) (hy : worldlineSpace z t ≤ y)
    (hdiff : 0 ≤ t - y) : ∃! s : ℝ, s ∈ Set.Icc 0 t ∧ charMinus z s = t - y :=
  existsUnique_forwardChar_eq (strictMonoOn_charMinus hz) (continuousOn_charMinus hz) ht
    (by simpa only [charMinus_zero hz hz0_snd] using hdiff) (by rw [charMinus_def]; linarith)
/-- Closed-form `W_source(t, y) = (a / 2) τ⁻¹(s)` on `z¹(t) ≤ y` (`charMinus z s = t - y`). -/
theorem sourceWave_eq_of_worldlineSpace_le (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {t y s : ℝ} (hy : worldlineSpace z t ≤ y) (hs : s ∈ Set.Icc 0 t)
    (hchar : charMinus z s = t - y) :
    sourceWave a (worldlineSpace z) (t, y) = (a / 2) * properTimeOfCoord z s :=
  sourceWave_eq_cutoff hz hs
    (fun _ hr ↦ mem_cone_iff_char.mpr (hchar ▸
      ⟨(strictMonoOn_charMinus hz).monotoneOn hr.1.le hs.1 hr.2,
      ((strictMonoOn_charPlus hz).monotoneOn hr.1.le (hs.1.trans hs.2) (hr.2.trans hs.2)).trans
        (by rw [charPlus_def]; linarith)⟩))
    (fun _ hr hm ↦ not_le_of_gt (strictMonoOn_charMinus hz hs.1 (hs.1.trans hr.1.le) hr.1)
      (hchar ▸ (mem_cone_iff_char.mp hm).1))
private lemma forwardInv_spec_of_le {f finv : ℝ → ℝ}
    (hfinv : ∀ w, finv w = by
      classical exact if h : ∃ s : ℝ, 0 ≤ s ∧ f s = w then Classical.choose h else 0)
    (hf0 : f 0 = 0) (hmono : StrictMonoOn f (Ici 0)) (hcont : ContinuousOn f (Ici 0))
    {T w : ℝ} (hT : 0 ≤ T) (hw0 : 0 ≤ w) (hwT : w ≤ f T) :
    finv w ∈ Icc 0 T ∧ f (finv w) = w := by
  classical
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hT (hcont.mono Icc_subset_Ici_self)
    ⟨by simpa only [hf0] using hw0, hwT⟩
  have hex : ∃ s : ℝ, 0 ≤ s ∧ f s = w := ⟨s, hs.1, hseq⟩
  have hch : 0 ≤ finv w ∧ f (finv w) = w := by
    rw [hfinv w]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  exact ⟨⟨hch.1, by by_contra! hgt; linarith [hmono hT hch.1 hgt, hch.2]⟩, hch.2⟩
private lemma forwardInv_apply {f finv : ℝ → ℝ}
    (hfinv : ∀ w, finv w = by
      classical exact if h : ∃ s : ℝ, 0 ≤ s ∧ f s = w then Classical.choose h else 0)
    (hmono : StrictMonoOn f (Ici 0)) {s : ℝ} (hs : 0 ≤ s) : finv (f s) = s := by
  classical
  have hex : ∃ r : ℝ, 0 ≤ r ∧ f r = f s := ⟨s, hs, rfl⟩
  have hch : 0 ≤ finv (f s) ∧ f (finv (f s)) = f s := by
    rw [hfinv (f s)]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  exact hmono.injOn hch.1 hs hch.2
private lemma abs_forwardInv_sub_le {f finv : ℝ → ℝ} {D : Set ℝ} {c w₁ w₂ : ℝ} (hc : 0 < c)
    (hmv : ∀ s₁ ∈ D, ∀ s₂ ∈ D, s₁ ≤ s₂ → c * (s₂ - s₁) ≤ f s₂ - f s₁)
    (hs₁ : finv w₁ ∈ D) (heq₁ : f (finv w₁) = w₁)
    (hs₂ : finv w₂ ∈ D) (heq₂ : f (finv w₂) = w₂) : |finv w₂ - finv w₁| ≤ c⁻¹ * |w₂ - w₁| := by
  rw [← div_eq_inv_mul, le_div_iff₀' hc]; rcases le_total (finv w₁) (finv w₂) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (heq₁ ▸ heq₂ ▸ hmv _ hs₁ _ hs₂ hle).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
    exact (heq₂ ▸ heq₁ ▸ hmv _ hs₂ _ hs₁ hle).trans (le_abs_self _)
private lemma sub_mul_le_char_both {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {D : Set ℝ} (hD_conv : Convex ℝ D) (hD_sub : D ⊆ Ici 0) {θ : ℝ}
    (hθ : ∀ s ∈ interior D, |(deriv z (properTimeOfCoord z s)).2 /
      (deriv z (properTimeOfCoord z s)).1| ≤ θ)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ D) (hs₂ : s₂ ∈ D) (hle : s₁ ≤ s₂) :
    (1 - θ) * (s₂ - s₁) ≤ charPlus z s₂ - charPlus z s₁ ∧
      (1 - θ) * (s₂ - s₁) ≤ charMinus z s₂ - charMinus z s₁ := by
  have hpos : ∀ s ∈ interior D, 0 < properTimeOfCoord z s := fun s hs ↦ by
    have hs_pos : 0 < s := by simpa [interior_Ici] using interior_mono hD_sub hs
    simpa only [properTimeOfCoord_zero hz] using
      strictMonoOn_properTimeOfCoord hz le_rfl hs_pos.le hs_pos
  have hd_p : ∀ s ∈ interior D, HasDerivAt (charPlus z)
      (1 + (deriv z (properTimeOfCoord z s)).2 / (deriv z (properTimeOfCoord z s)).1) s :=
    fun s hs ↦ by simpa only [worldline_fst_properTimeOfCoord hz (hD_sub (interior_subset hs))]
      using hasDerivAt_charPlus hz (hpos s hs)
  have hd_m : ∀ s ∈ interior D, HasDerivAt (charMinus z)
      (1 - (deriv z (properTimeOfCoord z s)).2 / (deriv z (properTimeOfCoord z s)).1) s :=
    fun s hs ↦ by simpa only [worldline_fst_properTimeOfCoord hz (hD_sub (interior_subset hs))]
      using hasDerivAt_charMinus hz (hpos s hs)
  exact ⟨Convex.mul_sub_le_image_sub_of_le_deriv hD_conv ((continuousOn_charPlus hz).mono hD_sub)
      (fun s hs ↦ (hd_p s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd_p s hs).deriv]; linarith [(abs_le.mp (hθ s hs)).1]) s₁ hs₁ s₂ hs₂ hle,
    Convex.mul_sub_le_image_sub_of_le_deriv hD_conv ((continuousOn_charMinus hz).mono hD_sub)
      (fun s hs ↦ (hd_m s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd_m s hs).deriv]; linarith [(abs_le.mp (hθ s hs)).2]) s₁ hs₁ s₂ hs₂ hle⟩
private lemma continuousOn_forwardInv_Icc {f finv : ℝ → ℝ} {T θ : ℝ} (hθ1 : θ < 1)
    (hspec : ∀ w, 0 ≤ w → w ≤ f T → finv w ∈ Icc 0 T ∧ f (finv w) = w)
    (hmv : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, s₁ ≤ s₂ → (1 - θ) * (s₂ - s₁) ≤ f s₂ - f s₁) :
    ContinuousOn finv (Icc 0 (f T)) :=
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ1
  Metric.continuousOn_iff.mpr fun _ hw₁ ε hε ↦ ⟨(1 - θ) * ε, mul_pos hpos hε,
    fun _ hw₂ hdist ↦ by
      obtain ⟨hs₁, heq₁⟩ := hspec _ hw₁.1 hw₁.2; obtain ⟨hs₂, heq₂⟩ := hspec _ hw₂.1 hw₂.2
      rw [Real.dist_eq] at hdist ⊢
      exact (abs_forwardInv_sub_le hpos hmv hs₁ heq₁ hs₂ heq₂).trans_lt
        ((inv_mul_lt_iff₀ hpos).mpr hdist)⟩
/-- Specification `charPlusInv z u ∈ [0, T]` and `charPlus z (charPlusInv z u) = u`. -/
theorem charPlusInv_mem_and_eq {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {T u : ℝ} (hT : 0 ≤ T) (hu0 : 0 ≤ u) (huT : u ≤ charPlus z T) :
    charPlusInv z u ∈ Set.Icc 0 T ∧ charPlus z (charPlusInv z u) = u :=
  forwardInv_spec_of_le (charPlusInv_def z) (charPlus_zero hz hz0_snd)
    (strictMonoOn_charPlus hz) (continuousOn_charPlus hz) hT hu0 huT
/-- Specification `charMinusInv z v ∈ [0, T]` and `charMinus z (charMinusInv z v) = v`. -/
theorem charMinusInv_mem_and_eq {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {T v : ℝ} (hT : 0 ≤ T) (hv0 : 0 ≤ v) (hvT : v ≤ charMinus z T) :
    charMinusInv z v ∈ Set.Icc 0 T ∧ charMinus z (charMinusInv z v) = v :=
  forwardInv_spec_of_le (charMinusInv_def z) (charMinus_zero hz hz0_snd)
    (strictMonoOn_charMinus hz) (continuousOn_charMinus hz) hT hv0 hvT
private lemma continuousOn_charInv_Icc {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (charPlusInv z) (Icc 0 (charPlus z T)) ∧
      ContinuousOn (charMinusInv z) (Icc 0 (charMinus z T)) := by
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, properTimeOfCoord_nonneg hz hT⟩
    ((ContinuousOn.div (s := Icc 0 (properTimeOfCoord z T)) (continuous_deriv_z hz).snd.continuousOn
      (continuous_deriv_z hz).fst.continuousOn fun τ hτ ↦ (hz.2.2 τ hτ.1).1.ne').abs)
  have hθ_int : ∀ s ∈ interior (Icc 0 T),
      |(deriv z (properTimeOfCoord z s)).2 / (deriv z (properTimeOfCoord z s)).1| ≤
        |(deriv z τ₀).2 / (deriv z τ₀).1| := fun s hs ↦
    isMaxOn_iff.mp hmax _ ⟨properTimeOfCoord_nonneg hz (interior_subset hs).1,
      (strictMonoOn_properTimeOfCoord hz).monotoneOn (interior_subset hs).1 hT
        (interior_subset hs).2⟩
  have hθ1 := abs_deriv_space_div_time_lt_one hz hτ₀.1
  exact ⟨continuousOn_forwardInv_Icc hθ1 (fun _ ↦ charPlusInv_mem_and_eq hz hz0_snd hT)
      (fun _ h₁ _ h₂ hle ↦ (sub_mul_le_char_both hz (convex_Icc 0 T) Icc_subset_Ici_self
        hθ_int h₁ h₂ hle).1),
    continuousOn_forwardInv_Icc hθ1 (fun _ ↦ charMinusInv_mem_and_eq hz hz0_snd hT)
      (fun _ h₁ _ h₂ hle ↦ (sub_mul_le_char_both hz (convex_Icc 0 T) Icc_subset_Ici_self
        hθ_int h₁ h₂ hle).2)⟩
/-- Left-inverse property `charPlusInv z (charPlus z s) = s` for every `s ≥ 0`. -/
theorem charPlusInv_charPlus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {s : ℝ} (hs : 0 ≤ s) : charPlusInv z (charPlus z s) = s :=
  forwardInv_apply (charPlusInv_def z) (strictMonoOn_charPlus hz) hs
/-- Left-inverse property `charMinusInv z (charMinus z s) = s` for every `s ≥ 0`. -/
theorem charMinusInv_charMinus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {s : ℝ} (hs : 0 ≤ s) : charMinusInv z (charMinus z s) = s :=
  forwardInv_apply (charMinusInv_def z) (strictMonoOn_charMinus hz) hs
/-- Evaluation `charPlusInv z 0 = 0` when `(z 0).2 = 0`. -/
theorem charPlusInv_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0) :
    charPlusInv z 0 = 0 := by
  simpa only [charPlus_zero hz hz0_snd] using charPlusInv_charPlus hz le_rfl
/-- Evaluation `charMinusInv z 0 = 0` when `(z 0).2 = 0`. -/
theorem charMinusInv_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0) :
    charMinusInv z 0 = 0 := by
  simpa only [charMinus_zero hz hz0_snd] using charMinusInv_charMinus hz le_rfl
private lemma deriv_char_ne_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    1 + (deriv z τ).2 / (deriv z τ).1 ≠ 0 ∧ 1 - (deriv z τ).2 / (deriv z τ).1 ≠ 0 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_deriv_space_div_time_lt_one hz hτ)
  exact ⟨by linarith, by linarith⟩
private lemma hasDerivWithinAt_forwardInv {f finv : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_mono : StrictMonoOn f (Ici 0))
    (hspec : ∀ T w, 0 ≤ T → 0 ≤ w → w ≤ f T → finv w ∈ Icc 0 T ∧ f (finv w) = w)
    (happly : ∀ s, 0 ≤ s → finv (f s) = s)
    (hcont_finv : ∀ T, 0 ≤ T → ContinuousOn finv (Icc 0 (f T)))
    {s d : ℝ} (hs : 0 ≤ s) (hd_ne : d ≠ 0) (hf_deriv : HasDerivWithinAt f d (Ici 0) s) :
    HasDerivWithinAt finv d⁻¹ (Ici 0) (f s) := by
  have hu0 : f s ∈ Ici 0 := by
    change 0 ≤ f s; simpa only [hf0] using hf_mono.monotoneOn le_rfl hs hs
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd_ne)
  have hf : HasFDerivWithinAt f (e : ℝ →L[ℝ] ℝ) (Ici 0) (finv (f s)) := by
    rw [happly s hs]
    exact hf_deriv.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [e])
  let T : ℝ := s + 1; have hT : 0 ≤ T := by dsimp [T]; linarith
  have huT_lt : f s < f T := hf_mono hs hT (by dsimp [T]; linarith)
  have hIcc_sub : Icc 0 (f T) ∈ 𝓝[Ici 0] (f s) :=
    mem_nhdsWithin.mpr ⟨Iio (f T), isOpen_Iio, huT_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h2, le_of_lt h1⟩⟩
  have hg_tend : Tendsto finv (𝓝[Ici 0] (f s)) (𝓝[Ici 0] (finv (f s))) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((hcont_finv T hT) _ ⟨hu0, huT_lt.le⟩).mono_of_mem_nhdsWithin hIcc_sub,
        eventually_of_mem hIcc_sub fun u hu ↦ (hspec T u hT hu.1 hu.2).1.1⟩
  simpa [e] using (HasFDerivWithinAt.of_local_left_inverse hg_tend hf hu0
    (eventually_of_mem hIcc_sub fun u hu ↦ (hspec T u hT hu.1 hu.2).2)).hasDerivWithinAt
/-- Right-sided derivative of `charPlusInv z` within `[0, ∞)` at `charPlus z (z⁰(τ))` (`τ ≥ 0`). -/
theorem hasDerivWithinAt_charPlusInv {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (charPlusInv z) ((1 + (deriv z τ).2 / (deriv z τ).1)⁻¹)
      (Set.Ici 0) (charPlus z (z τ).1) :=
  hasDerivWithinAt_forwardInv (charPlus_zero hz hz0_snd) (strictMonoOn_charPlus hz)
    (fun _ _ hT ↦ charPlusInv_mem_and_eq hz hz0_snd hT) (fun _ ↦ charPlusInv_charPlus hz)
    (fun _ hT ↦ (continuousOn_charInv_Icc hz hz0_snd hT).1)
    (hτ.trans (le_worldline_fst hz hτ)) (deriv_char_ne_zero hz hτ).1
    (hasDerivWithinAt_charPlus hz hτ)
/-- Two-sided derivative of `charPlusInv z` at `charPlus z (z⁰(τ))` for `τ > 0`. -/
theorem hasDerivAt_charPlusInv {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (charPlusInv z) ((1 + (deriv z τ).2 / (deriv z τ).1)⁻¹) (charPlus z (z τ).1) :=
  (hasDerivWithinAt_charPlusInv hz hz0_snd hτ.le).hasDerivAt (Ici_mem_nhds (by
    simpa only [charPlus_zero hz hz0_snd] using strictMonoOn_charPlus hz le_rfl
      (hτ.trans_le (le_worldline_fst hz hτ.le)).le (hτ.trans_le (le_worldline_fst hz hτ.le))))
/-- Right-sided derivative of `charMinusInv z` within `[0, ∞)` at `charMinus z (z⁰(τ))`. -/
theorem hasDerivWithinAt_charMinusInv {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (charMinusInv z) ((1 - (deriv z τ).2 / (deriv z τ).1)⁻¹)
      (Set.Ici 0) (charMinus z (z τ).1) :=
  hasDerivWithinAt_forwardInv (charMinus_zero hz hz0_snd) (strictMonoOn_charMinus hz)
    (fun _ _ hT ↦ charMinusInv_mem_and_eq hz hz0_snd hT) (fun _ ↦ charMinusInv_charMinus hz)
    (fun _ hT ↦ (continuousOn_charInv_Icc hz hz0_snd hT).2)
    (hτ.trans (le_worldline_fst hz hτ)) (deriv_char_ne_zero hz hτ).2
    (hasDerivWithinAt_charMinus hz hτ)
/-- Two-sided derivative of `charMinusInv z` at `charMinus z (z⁰(τ))` for `τ > 0`. -/
theorem hasDerivAt_charMinusInv {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (charMinusInv z) ((1 - (deriv z τ).2 / (deriv z τ).1)⁻¹)
      (charMinus z (z τ).1) :=
  (hasDerivWithinAt_charMinusInv hz hz0_snd hτ.le).hasDerivAt (Ici_mem_nhds (by
    simpa only [charMinus_zero hz hz0_snd] using strictMonoOn_charMinus hz le_rfl
      (hτ.trans_le (le_worldline_fst hz hτ.le)).le (hτ.trans_le (le_worldline_fst hz hτ.le))))
/-- Closed-form `W_source(x) = (a / 2) τ⁻¹(charPlusInv z (x⁰ + x¹))` when `x¹ ≤ z¹(x⁰)`. -/
theorem sourceWave_eq_charPlusInv (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) (hy : x.2 ≤ worldlineSpace z x.1)
    (hsum : 0 ≤ x.1 + x.2) : sourceWave a (worldlineSpace z) x =
      (a / 2) * properTimeOfCoord z (charPlusInv z (x.1 + x.2)) := by
  obtain ⟨hs_mem, hs_eq⟩ :=
    charPlusInv_mem_and_eq hz hz0_snd hx₀ hsum (by rw [charPlus_def]; linarith)
  simpa only [Prod.mk.eta] using
    sourceWave_eq_of_le_worldlineSpace a hz (t := x.1) (y := x.2) hy hs_mem hs_eq
/-- Closed-form `W_source(x) = (a / 2) τ⁻¹(charMinusInv z (x⁰ - x¹))` when `z¹(x⁰) ≤ x¹`. -/
theorem sourceWave_eq_charMinusInv (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) (hy : worldlineSpace z x.1 ≤ x.2)
    (hdiff : 0 ≤ x.1 - x.2) : sourceWave a (worldlineSpace z) x =
      (a / 2) * properTimeOfCoord z (charMinusInv z (x.1 - x.2)) := by
  obtain ⟨hs_mem, hs_eq⟩ :=
    charMinusInv_mem_and_eq hz hz0_snd hx₀ hdiff (by rw [charMinus_def]; linarith)
  simpa only [Prod.mk.eta] using
    sourceWave_eq_of_worldlineSpace_le a hz (t := x.1) (y := x.2) hy hs_mem hs_eq
private lemma charInv_le_other {g ginv : ℝ → ℝ} {t s v : ℝ} (hg_mono : StrictMonoOn g (Ici 0))
    (hs_mem : s ∈ Icc 0 t) (hm_nn : 0 ≤ ginv v) (hm_eq : g (ginv v) = v) (hgt_v : g t ≤ v) :
    s ≤ ginv v := by
  by_contra! hlt; linarith [hg_mono hm_nn hs_mem.1 hlt,
    hg_mono.monotoneOn hs_mem.1 (hs_mem.1.trans hs_mem.2) hs_mem.2, hm_eq, hgt_v]
private lemma sourceWave_eq_min_of_bounds {a : ℝ} {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {t y u v : ℝ} (ht : 0 ≤ t)
    (hcp_nn : 0 ≤ charPlusInv z u) (hcm_nn : 0 ≤ charMinusInv z v)
    (hpu_zero : t + y ≤ 0 → charPlusInv z u = 0) (hmv_zero : t - y ≤ 0 → charMinusInv z v = 0)
    (hpu_pos : 0 < t + y → y ≤ worldlineSpace z t → u = t + y)
    (hmv_pos : 0 < t - y → worldlineSpace z t ≤ y → v = t - y)
    (hm_eq : 0 < t + y → y ≤ worldlineSpace z t → charMinus z (charMinusInv z v) = v)
    (hm_ge : 0 < t + y → y ≤ worldlineSpace z t → charMinus z t ≤ v)
    (hp_eq : 0 < t - y → worldlineSpace z t ≤ y → charPlus z (charPlusInv z u) = u)
    (hp_ge : 0 < t - y → worldlineSpace z t ≤ y → charPlus z t ≤ u) :
    sourceWave a (worldlineSpace z) (t, y) =
      (a / 2) * properTimeOfCoord z (min (charPlusInv z u) (charMinusInv z v)) := by
  by_cases hsum : t + y ≤ 0
  · rw [sourceWave_eq_zero_of_le_abs a hz hz0_snd ht (by linarith [neg_le_abs y]),
      hpu_zero hsum, min_eq_left hcm_nn, properTimeOfCoord_zero hz, mul_zero]
  · push Not at hsum; by_cases hdiff : t - y ≤ 0
    · rw [sourceWave_eq_zero_of_le_abs a hz hz0_snd ht (by linarith [le_abs_self y]),
        hmv_zero hdiff, min_eq_right hcp_nn, properTimeOfCoord_zero hz, mul_zero]
    · push Not at hdiff; by_cases hy : y ≤ worldlineSpace z t
      · have hs_le := charInv_le_other (strictMonoOn_charMinus hz)
          (charPlusInv_mem_and_eq hz hz0_snd ht hsum.le (by rw [charPlus_def]; linarith)).1
          hcm_nn (hm_eq hsum hy) (hm_ge hsum hy)
        simpa only [hpu_pos hsum hy, min_eq_left hs_le] using
          sourceWave_eq_charPlusInv a hz hz0_snd (x := (t, y)) ht hy hsum.le
      · push Not at hy
        have hm_le := charInv_le_other (strictMonoOn_charPlus hz)
          (charMinusInv_mem_and_eq hz hz0_snd ht hdiff.le (by rw [charMinus_def]; linarith)).1
          hcp_nn (hp_eq hdiff hy.le) (hp_ge hdiff hy.le)
        simpa only [hmv_pos hdiff hy.le, min_eq_right hm_le] using
          sourceWave_eq_charMinusInv a hz hz0_snd (x := (t, y)) ht hy.le hdiff.le
private lemma sourceWave_eq_clamp_min {a : ℝ} {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {T : ℝ} (hT : 0 ≤ T) {t y : ℝ} (ht : t ∈ Icc 0 T) :
    sourceWave a (worldlineSpace z) (t, y) = (a / 2) * properTimeOfCoord z
      (min (charPlusInv z (min (max 0 (t + y)) (charPlus z T)))
        (charMinusInv z (min (max 0 (t - y)) (charMinus z T)))) := by
  have hcpT : 0 ≤ charPlus z T :=
    (charPlus_zero hz hz0_snd) ▸ (strictMonoOn_charPlus hz).monotoneOn le_rfl hT hT
  have hcmT : 0 ≤ charMinus z T :=
    (charMinus_zero hz hz0_snd) ▸ (strictMonoOn_charMinus hz).monotoneOn le_rfl hT hT
  have hu := charPlusInv_mem_and_eq hz hz0_snd hT (u := min (max 0 (t + y)) (charPlus z T))
    (le_min (le_max_left _ _) hcpT) (min_le_right _ _)
  have hv := charMinusInv_mem_and_eq hz hz0_snd hT (v := min (max 0 (t - y)) (charMinus z T))
    (le_min (le_max_left _ _) hcmT) (min_le_right _ _)
  refine sourceWave_eq_min_of_bounds hz hz0_snd ht.1 hu.1.1 hv.1.1
    (fun h ↦ by rw [max_eq_left h, min_eq_left hcpT, charPlusInv_zero hz hz0_snd])
    (fun h ↦ by rw [max_eq_left h, min_eq_left hcmT, charMinusInv_zero hz hz0_snd])
    (fun h _ ↦ by rw [max_eq_right h.le, min_eq_left]; exact (by rw [charPlus_def]; linarith :
      t + y ≤ charPlus z t).trans ((strictMonoOn_charPlus hz).monotoneOn ht.1 hT ht.2))
    (fun h _ ↦ by rw [max_eq_right h.le, min_eq_left]; exact (by rw [charMinus_def]; linarith :
      t - y ≤ charMinus z t).trans ((strictMonoOn_charMinus hz).monotoneOn ht.1 hT ht.2))
    (fun _ _ ↦ hv.2) (fun _ _ ↦ le_min ((by rw [charMinus_def]; linarith :
      charMinus z t ≤ t - y).trans (le_max_right _ _))
      ((strictMonoOn_charMinus hz).monotoneOn ht.1 hT ht.2))
    (fun _ _ ↦ hu.2) (fun _ _ ↦ le_min ((by rw [charPlus_def]; linarith :
      charPlus z t ≤ t + y).trans (le_max_right _ _))
      ((strictMonoOn_charPlus hz).monotoneOn ht.1 hT ht.2))
/-- Continuity of `sourceWave a (worldlineSpace z)` on `[0, ∞) × ℝ` when `(z 0).2 = 0`. -/
theorem continuousOn_sourceWave (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) :
    ContinuousOn (sourceWave a (worldlineSpace z)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  intro x₀ hx₀; let T : ℝ := x₀.1 + 1; have hx₀1 : 0 ≤ x₀.1 := hx₀.1
  have hT : 0 ≤ T := by dsimp [T]; linarith
  obtain ⟨hcp_Icc, hcm_Icc⟩ := continuousOn_charInv_Icc hz hz0_snd hT
  have hcpT : 0 ≤ charPlus z T :=
    (charPlus_zero hz hz0_snd) ▸ (strictMonoOn_charPlus hz).monotoneOn le_rfl hT hT
  have hcmT : 0 ≤ charMinus z T :=
    (charMinus_zero hz hz0_snd) ▸ (strictMonoOn_charMinus hz).monotoneOn le_rfl hT hT
  let M : ℝ × ℝ → ℝ := fun x ↦ min (charPlusInv z (min (max 0 (x.1 + x.2)) (charPlus z T)))
    (charMinusInv z (min (max 0 (x.1 - x.2)) (charMinus z T)))
  have hM_cont : Continuous M :=
    (hcp_Icc.comp_continuous ((continuous_const.max (continuous_fst.add continuous_snd)).min
      continuous_const) fun _ ↦ ⟨le_min (le_max_left _ _) hcpT, min_le_right _ _⟩).min
    (hcm_Icc.comp_continuous ((continuous_const.max (continuous_fst.sub continuous_snd)).min
      continuous_const) fun _ ↦ ⟨le_min (le_max_left _ _) hcmT, min_le_right _ _⟩)
  have hev : (fun x : ℝ × ℝ ↦ (a / 2) * properTimeOfCoord z (M x)) =ᶠ[𝓝[Ici 0 ×ˢ univ] x₀]
      sourceWave a (worldlineSpace z) := by
    have hlt : {x : ℝ × ℝ | x.1 < T} ∈ 𝓝 x₀ :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (by dsimp [T]; linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with x hx hlt'
    exact (sourceWave_eq_clamp_min hz hz0_snd hT ⟨hx.1, hlt'.le⟩).symm
  exact (continuous_const.mul ((continuousOn_properTimeOfCoord hz).comp_continuous hM_cont fun _ ↦
    le_min (charPlusInv_mem_and_eq hz hz0_snd hT (le_min (le_max_left _ _) hcpT)
      (min_le_right _ _)).1.1 (charMinusInv_mem_and_eq hz hz0_snd hT (le_min (le_max_left _ _)
      hcmT) (min_le_right _ _)).1.1)).continuousWithinAt.congr_of_eventuallyEq hev.symm
    (sourceWave_eq_clamp_min hz hz0_snd hT ⟨hx₀1, by dsimp [T]; linarith⟩)
/-- Continuity of `jointField a V₀ V₁ (worldlineSpace z)` on `[0, ∞) × ℝ` for continuous
`V₀, V₁` and `(z 0).2 = 0`. -/
theorem continuousOn_jointField (a : ℝ) {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hV₀ : Continuous V₀) (hV₁ : Continuous V₁) (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) :
    ContinuousOn (jointField a V₀ V₁ (worldlineSpace z)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  have hprim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hV₁.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  have hstat_cont : Continuous (statWave a) := by
    rw [funext (statWave_def a)]; exact continuous_const.mul
      ((continuous_snd.add continuous_fst).abs.add (continuous_snd.sub continuous_fst).abs)
  rw [funext (jointField_def a V₀ V₁ (worldlineSpace z)),
    show freeWave V₀ V₁ = fun x : ℝ × ℝ ↦ (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
      (1 / 2) * ((∫ s in (0 : ℝ)..(x.2 + x.1), V₁ s) - ∫ s in (0 : ℝ)..(x.2 - x.1), V₁ s) from
    funext fun x ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hV₁.intervalIntegrable (μ := volume) 0 (x.2 - x.1))
        (hV₁.intervalIntegrable (μ := volume) (x.2 - x.1) (x.2 + x.1))
      rw [freeWave_def]; linarith]
  have hfree_cont : Continuous (fun x : ℝ × ℝ ↦ (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
      (1 / 2) * ((∫ s in (0 : ℝ)..(x.2 + x.1), V₁ s) - ∫ s in (0 : ℝ)..(x.2 - x.1), V₁ s)) :=
    (continuous_const.mul ((hV₀.comp (continuous_snd.add continuous_fst)).add
      (hV₀.comp (continuous_snd.sub continuous_fst)))).add (continuous_const.mul
      ((hprim.comp (continuous_snd.add continuous_fst)).sub
        (hprim.comp (continuous_snd.sub continuous_fst))))
  exact ((hfree_cont.add hstat_cont).continuousOn).add (continuousOn_sourceWave a hz hz0_snd)
private lemma uniform_char_mv {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) {θ : ℝ}
    (hθ : ∀ τ : ℝ, 0 ≤ τ → |(deriv z τ).2 / (deriv z τ).1| ≤ θ)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hle : s₁ ≤ s₂) :
    (1 - θ) * (s₂ - s₁) ≤ charPlus z s₂ - charPlus z s₁ ∧
      (1 - θ) * (s₂ - s₁) ≤ charMinus z s₂ - charMinus z s₁ :=
  sub_mul_le_char_both hz (convex_Ici 0) Subset.rfl
    (fun _ hs ↦ hθ _ (properTimeOfCoord_nonneg hz (interior_subset hs))) hs₁ hs₂ hle
private lemma bijOn_forwardChar {f finv : ℝ → ℝ} {θ : ℝ} (hθ1 : θ < 1) (hf0 : f 0 = 0)
    (hf_mono : StrictMonoOn f (Ici 0)) (hf_mv : ∀ T, 0 ≤ T → (1 - θ) * (T - 0) ≤ f T - f 0)
    (hspec : ∀ T w, 0 ≤ T → 0 ≤ w → w ≤ f T → finv w ∈ Icc 0 T ∧ f (finv w) = w) :
    BijOn f (Ici 0) (Ici 0) := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ1
  refine ⟨fun s hs ↦ ?_, hf_mono.injOn, fun u hu ↦ ?_⟩
  · change 0 ≤ f s; simpa only [hf0] using hf_mono.monotoneOn le_rfl hs hs
  let T : ℝ := (1 - θ)⁻¹ * u; have hT : 0 ≤ T := mul_nonneg (inv_nonneg.mpr hpos.le) hu
  have hbound := hf_mv T hT
  have hT_eq : (1 - θ) * T = u := by dsimp [T]; rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hf0, sub_zero, sub_zero, hT_eq] at hbound
  exact ⟨finv u, (hspec T u hT hu hbound).1.1, (hspec T u hT hu hbound).2⟩
/-- Bijectivity of `charPlus z` from `[0, ∞)` onto `[0, ∞)` under `|u¹/u⁰| ≤ θ < 1`. -/
theorem bijOn_charPlus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {θ : ℝ} (hθ1 : θ < 1) (hθ : ∀ τ : ℝ, 0 ≤ τ → |(deriv z τ).2 / (deriv z τ).1| ≤ θ) :
    Set.BijOn (charPlus z) (Set.Ici 0) (Set.Ici 0) :=
  bijOn_forwardChar hθ1 (charPlus_zero hz hz0_snd) (strictMonoOn_charPlus hz)
    (fun _ hT ↦ (uniform_char_mv hz hθ le_rfl hT hT).1)
    (fun _ _ hT ↦ charPlusInv_mem_and_eq hz hz0_snd hT)
/-- Bijectivity of `charMinus z` from `[0, ∞)` onto `[0, ∞)` under `|u¹/u⁰| ≤ θ < 1`. -/
theorem bijOn_charMinus {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {θ : ℝ} (hθ1 : θ < 1) (hθ : ∀ τ : ℝ, 0 ≤ τ → |(deriv z τ).2 / (deriv z τ).1| ≤ θ) :
    Set.BijOn (charMinus z) (Set.Ici 0) (Set.Ici 0) :=
  bijOn_forwardChar hθ1 (charMinus_zero hz hz0_snd) (strictMonoOn_charMinus hz)
    (fun _ hT ↦ (uniform_char_mv hz hθ le_rfl hT hT).2)
    (fun _ _ hT ↦ charMinusInv_mem_and_eq hz hz0_snd hT)
private lemma bij_forwardInv_spec {f finv : ℝ → ℝ} (hbij : BijOn f (Ici 0) (Ici 0))
    (happly : ∀ s, 0 ≤ s → finv (f s) = s) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ finv w ∧ f (finv w) = w := by
  obtain ⟨s, hs, hseq⟩ := hbij.surjOn hw
  have hch := happly s hs; rw [hseq] at hch; exact ⟨hch ▸ hs, hch ▸ hseq⟩
/-- Global Lipschitz bound for `sourceWave a (worldlineSpace z)` on `[0, ∞) × ℝ` under
`|u¹/u⁰| ≤ θ < 1`. -/
theorem exists_lipschitzOnWith_sourceWave (a : ℝ) {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    (hz0_snd : (z 0).2 = 0) {θ : ℝ} (hθ1 : θ < 1)
    (hθ : ∀ τ : ℝ, 0 ≤ τ → |(deriv z τ).2 / (deriv z τ).1| ≤ θ) :
    ∃ K_w : ℝ≥0,
      LipschitzOnWith K_w (sourceWave a (worldlineSpace z)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hspec_p : ∀ u, 0 ≤ u → 0 ≤ charPlusInv z u ∧ charPlus z (charPlusInv z u) = u :=
    fun _ ↦ bij_forwardInv_spec (bijOn_charPlus hz hz0_snd hθ1 hθ) (fun _ ↦ charPlusInv_charPlus hz)
  have hspec_m : ∀ v, 0 ≤ v → 0 ≤ charMinusInv z v ∧ charMinus z (charMinusInv z v) = v := fun _ ↦
    bij_forwardInv_spec (bijOn_charMinus hz hz0_snd hθ1 hθ) (fun _ ↦ charMinusInv_charMinus hz)
  have h_global : ∀ x ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      sourceWave a (worldlineSpace z) x = (a / 2) * properTimeOfCoord z
        (min (charPlusInv z (max 0 (x.1 + x.2))) (charMinusInv z (max 0 (x.1 - x.2)))) :=
    fun x hx ↦ sourceWave_eq_min_of_bounds hz hz0_snd hx.1
      (hspec_p _ (le_max_left _ _)).1 (hspec_m _ (le_max_left _ _)).1
      (fun h ↦ by rw [max_eq_left h, charPlusInv_zero hz hz0_snd])
      (fun h ↦ by rw [max_eq_left h, charMinusInv_zero hz hz0_snd])
      (fun h _ ↦ max_eq_right h.le) (fun h _ ↦ max_eq_right h.le)
      (fun _ _ ↦ (hspec_m _ (le_max_left _ _)).2) (fun _ _ ↦
        (by rw [charMinus_def]; linarith : charMinus z x.1 ≤ x.1 - x.2).trans (le_max_right _ _))
      (fun _ _ ↦ (hspec_p _ (le_max_left _ _)).2) (fun _ _ ↦
        (by rw [charPlus_def]; linarith : charPlus z x.1 ≤ x.1 + x.2).trans (le_max_right _ _))
  refine ⟨(|a / 2| * (2 * (1 - θ)⁻¹)).toNNReal,
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [h_global x₁ hx₁, h_global x₂ hx₂, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _
    (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (inv_nonneg.mpr hpos.le)))]
  let m₁ := min (charPlusInv z (max 0 (x₁.1 + x₁.2))) (charMinusInv z (max 0 (x₁.1 - x₁.2)))
  let m₂ := min (charPlusInv z (max 0 (x₂.1 + x₂.2))) (charMinusInv z (max 0 (x₂.1 - x₂.2)))
  have hτ_le : |properTimeOfCoord z m₁ - properTimeOfCoord z m₂| ≤ |m₁ - m₂| := by
    rw [abs_sub_comm, abs_sub_comm m₁ m₂]
    exact abs_properTimeOfCoord_sub_le hz
      (le_min (hspec_p _ (le_max_left _ _)).1 (hspec_m _ (le_max_left _ _)).1)
      (le_min (hspec_p _ (le_max_left _ _)).1 (hspec_m _ (le_max_left _ _)).1)
  have hinv_le : ∀ {f finv : ℝ → ℝ} (w₁ w₂ : ℝ),
      (∀ s₁ ∈ Ici 0, ∀ s₂ ∈ Ici 0, s₁ ≤ s₂ → (1 - θ) * (s₂ - s₁) ≤ f s₂ - f s₁) →
      (∀ w, 0 ≤ w → 0 ≤ finv w ∧ f (finv w) = w) → |w₁ - w₂| ≤ 2 * dist x₁ x₂ →
      |finv (max 0 w₁) - finv (max 0 w₂)| ≤ (1 - θ)⁻¹ * (2 * dist x₁ x₂) :=
    fun w₁ w₂ hmv hs hw ↦
      (abs_forwardInv_sub_le (D := Ici 0) hpos hmv (hs _ (le_max_left _ _)).1
        (hs _ (le_max_left _ _)).2 (hs _ (le_max_left _ _)).1 (hs _ (le_max_left _ _)).2).trans
        (mul_le_mul_of_nonneg_left (((abs_max_sub_max_le_max 0 w₁ 0 w₂).trans_eq
          (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])).trans hw)
          (inv_nonneg.mpr hpos.le))
  have hdist2 : |x₁.1 - x₂.1| + |x₁.2 - x₂.2| ≤ 2 * dist x₁ x₂ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    linarith [le_max_left |x₁.1 - x₂.1| |x₁.2 - x₂.2|, le_max_right |x₁.1 - x₂.1| |x₁.2 - x₂.2|]
  have hm_le : |m₁ - m₂| ≤ (1 - θ)⁻¹ * (2 * dist x₁ x₂) := (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (hinv_le (x₁.1 + x₁.2) (x₂.1 + x₂.2)
        (fun _ h₁ _ h₂ hle ↦ (uniform_char_mv hz hθ h₁ h₂ hle).1) hspec_p (by
        rw [show x₁.1 + x₁.2 - (x₂.1 + x₂.2) = (x₁.1 - x₂.1) + (x₁.2 - x₂.2) by ring]
        exact (abs_add_le _ _).trans hdist2))
      (hinv_le (x₁.1 - x₁.2) (x₂.1 - x₂.2)
        (fun _ h₁ _ h₂ hle ↦ (uniform_char_mv hz hθ h₁ h₂ hle).2) hspec_m (by
        rw [show x₁.1 - x₁.2 - (x₂.1 - x₂.2) = (x₁.1 - x₂.1) - (x₁.2 - x₂.2) by ring]
        exact (abs_sub _ _).trans hdist2)))
  calc |a / 2| * |properTimeOfCoord z m₁ - properTimeOfCoord z m₂|
    _ ≤ |a / 2| * ((1 - θ)⁻¹ * (2 * dist x₁ x₂)) :=
        mul_le_mul_of_nonneg_left (hτ_le.trans hm_le) (abs_nonneg _)
    _ = |a / 2| * (2 * (1 - θ)⁻¹) * dist x₁ x₂ := by ring
/-- Global Lipschitz bound for `jointField a V₀ V₁ (worldlineSpace z)` on `[0, ∞) × ℝ`. -/
theorem exists_lipschitzOnWith_jointField (a : ℝ) {V₀ V₁ : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hV₀ : ContDiff ℝ 2 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ 1 V₁) (hsupp₁ : HasCompactSupport V₁)
    (hz : IsProperTimeWorldline z) (hz0_snd : (z 0).2 = 0)
    {θ : ℝ} (hθ1 : θ < 1) (hθ : ∀ τ : ℝ, 0 ≤ τ → |(deriv z τ).2 / (deriv z τ).1| ≤ θ) :
    ∃ K_U : ℝ≥0,
      LipschitzOnWith K_U (jointField a V₀ V₁ (worldlineSpace z))
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  obtain ⟨K_V, hK_V⟩ := exists_lipschitzWith_freeWave hV₀ hsupp₀ hV₁ hsupp₁
  obtain ⟨K_s, hK_s⟩ := exists_lipschitzWith_statWave a
  obtain ⟨K_w, hK_w⟩ := exists_lipschitzOnWith_sourceWave a hz hz0_snd hθ1 hθ
  rw [funext (jointField_def a V₀ V₁ (worldlineSpace z))]
  exact ⟨K_V + K_s + K_w, ((hK_V.lipschitzOnWith).add (hK_s.lipschitzOnWith)).add hK_w⟩
end Characteristics
end Papers.arxiv_2307_03149
end
end
