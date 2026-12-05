module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Maria I. Delova, "On
   Multidimensional Axisymmetric Oscillations of a Collisional Cold Plasma", arXiv:2301.00782,
   https://arxiv.org/abs/2301.00782. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2301_00782.Characteristics
public import Papers.arxiv_2301_00782.Defs
public import TauCeti.Analysis.ODE.InitialCondition

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Smooth 3D Characteristic Flow, Variational Radon System, and Global Existence

Smooth characteristic flow infrastructure for Olga S. Rozanova and Maria I. Delova,
*On Radially Symmetric Oscillations of a Collisional Cold Plasma* (`arXiv:2301.00782`).

## Main declarations

* **Half-line `C¹`/`C²` extensions**: `c1ExtendRight`, `c1ExtendRight_of_nonneg`,
  `hasDerivAt_c1ExtendRight`, `contDiff_one_c1ExtendRight`, `c2ExtendRight`,
  `c2ExtendRight_of_nonneg`, `hasDerivAt_c2ExtendRight`, `contDiff_two_c2ExtendRight`.
* **Smooth truncated 3D plasma field and global flow**: `plasmaBump`, `smoothPlasma3DField`,
  `smoothPlasma3DField_eq_of_sq_le`, `smoothPlasma3DField_eq_zero_of_sq_ge`,
  `contDiff_smoothPlasma3DField`, `exists_lipschitzWith_smoothPlasma3DField`,
  `exists_norm_bound_smoothPlasma3DField`, `smoothPlasmaFlow`, `smoothPlasmaFlow_zero`,
  `hasDerivAt_smoothPlasmaFlow`, `contDiff_smoothPlasmaFlow`, `smoothPlasmaFlow_isCharacteristicFG`,
  `isCharacteristicFG_eq_smoothPlasmaFlow`.
* **Variational ODE and Radon block linear bridge (`\eqref{LinQ4}`)**: `charState`, `charRadius`,
  `variationalVec`, `radonQ`, `radonP1`, `radonP2`, `hasDerivAt_charState_r`,
  `hasDerivAt_charRadius_r`, `hasDerivAt_charRadius_t`, `variational_isBlockLinearSolOn`,
  `blockLinear_unique_on_ordConnected`.
* **Global Lyapunov trapping (`d ≥ 2`) and uniform open-interval extension**:
  `exists_uniform_subball_of_lyapunov`, `exists_uniform_ball_of_lyapunov`,
  `extend_ball_and_radonQ_left`, `extend_ball_and_radonQ_right`.

## Axioms

All results in this module rely only on standard Lean axioms.
-/

public section

open Filter Set MeasureTheory
open scoped Matrix Topology NNReal

namespace Papers.arxiv_2301_00782

/-! ### Private Calculus and Linear-Bound Helpers -/

section PrivateHelpers

private theorem hasDerivAt_fst_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_snd_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivWithinAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun x ↦ (f x, g x)) (f', g') s t := by
  have h : (ContinuousLinearMap.toSpanSingleton ℝ f').prod
      (ContinuousLinearMap.toSpanSingleton ℝ g') =
      ContinuousLinearMap.toSpanSingleton ℝ (f', g') :=
    ContinuousLinearMap.ext fun _ ↦ by simp
  rw [HasDerivWithinAt, HasDerivAtFilter, ← h]
  exact HasFDerivAtFilter.prodMk hf hg

private theorem hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x ↦ (f x, g x)) (f', g') t := by
  rw [← hasDerivWithinAt_univ] at hf hg ⊢
  exact hasDerivWithinAt_prodMk hf hg

private theorem radonP_rhs_norm_le {d : ℕ} {ν Fv Gv CF CG y₁ y₂ M : ℝ}
    (hF : |Fv| ≤ CF) (hG : |Gv| ≤ CG) (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (hy₁ : |y₁| ≤ M) (hy₂ : |y₂| ≤ M) :
    |(-2 * Fv - ν) * y₁ - y₂| ≤ (2 * CF + |ν| + 1) * M ∧
    |(1 - (d : ℝ) * Gv) * y₁ - (d : ℝ) * Fv * y₂| ≤ (1 + (d : ℝ) * CG + (d : ℝ) * CF) * M := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hc1 : |-2 * Fv - ν| ≤ 2 * CF + |ν| := by
    have h1 : |-2 * Fv| = 2 * |Fv| := by rw [abs_mul, abs_neg, abs_of_pos two_pos]
    linarith [abs_sub (-2 * Fv) ν]
  have hc2 : |1 - (d : ℝ) * Gv| ≤ 1 + (d : ℝ) * CG := by
    have h1 : |(d : ℝ) * Gv| = (d : ℝ) * |Gv| := by rw [abs_mul, abs_of_nonneg hd0]
    have h2 : |(1 : ℝ)| = 1 := abs_one
    nlinarith [abs_sub (1 : ℝ) ((d : ℝ) * Gv)]
  have hc3 : |(d : ℝ) * Fv| ≤ (d : ℝ) * CF := by rw [abs_mul, abs_of_nonneg hd0]; gcongr
  refine ⟨?_, ?_⟩
  · have h1 := abs_sub ((-2 * Fv - ν) * y₁) y₂; rw [abs_mul] at h1
    have h2 := mul_le_mul hc1 hy₁ (abs_nonneg _) (by positivity); nlinarith
  · have h1 := abs_sub ((1 - (d : ℝ) * Gv) * y₁) ((d : ℝ) * Fv * y₂)
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul hc2 hy₁ (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul hc3 hy₂ (abs_nonneg _) (by positivity); nlinarith

end PrivateHelpers

/-! ### 1. Smooth `C¹` and `C²` Right-Half-Line Extensions -/

section HalfLineExtensions

/-- `C¹` extension of a function `f` with right-half-line derivative `f'` from `[0, ∞)` to `ℝ`
by its tangent line at `0`. -/
noncomputable def c1ExtendRight (f f' : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then f r else f 0 + f' 0 * r

@[simp, grind =]
theorem c1ExtendRight_apply (f f' : ℝ → ℝ) (r : ℝ) :
    c1ExtendRight f f' r = if 0 ≤ r then f r else f 0 + f' 0 * r := by rfl

theorem c1ExtendRight_of_nonneg {f f' : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    c1ExtendRight f f' r = f r := by simp [c1ExtendRight_apply, hr]

theorem hasDerivAt_c1ExtendRight {f f' : ℝ → ℝ}
    (hf : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Ici 0) r)
    (_hf' : ContinuousOn f' (Ici 0)) (r : ℝ) :
    HasDerivAt (c1ExtendRight f f') (if 0 ≤ r then f' r else f' 0) r := by
  have hlin : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ f 0 + f' 0 * x) (f' 0) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_mul (f' 0)).const_add (f 0)
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)]
    exact (hlin r).congr_of_eventuallyEq (eventually_nhds_iff.mpr
      ⟨Iio 0, fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs), isOpen_Iio, hr⟩)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hright : HasDerivWithinAt (c1ExtendRight f f') (f' 0) (Ici 0) 0 :=
      (hf 0 le_rfl).congr (fun s hs ↦ c1ExtendRight_of_nonneg hs) (c1ExtendRight_of_nonneg le_rfl)
    have hleft : HasDerivWithinAt (c1ExtendRight f f') (f' 0) (Iic 0) 0 := by
      refine (hlin 0).hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [c1ExtendRight_apply])
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp [c1ExtendRight_apply]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.le h]
    exact ((hf r hr.le).hasDerivAt (Ici_mem_nhds hr)).congr_of_eventuallyEq
      (eventually_nhds_iff.mpr ⟨Ioi 0, fun s hs ↦ c1ExtendRight_of_nonneg hs.le, isOpen_Ioi, hr⟩)

theorem contDiff_one_c1ExtendRight {f f' : ℝ → ℝ}
    (hf : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Ici 0) r)
    (hf' : ContinuousOn f' (Ici 0)) : ContDiff ℝ 1 (c1ExtendRight f f') := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_c1ExtendRight hf hf' r).differentiableAt, ?_⟩
  rw [show deriv (c1ExtendRight f f') = fun r ↦ f' (max r 0) by
    ext r; rw [(hasDerivAt_c1ExtendRight hf hf' r).deriv]; by_cases hr : 0 ≤ r <;>
      simp [hr, le_of_not_ge]]
  exact hf'.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0

/-- `C²` extension of a function `f` with right-half-line derivatives `f'`, `f''` from `[0, ∞)`
to `ℝ` by its second-order Taylor polynomial at `0`. -/
noncomputable def c2ExtendRight (f f' f'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then f r else f 0 + f' 0 * r + (1 / 2) * f'' 0 * r ^ 2

@[simp, grind =]
theorem c2ExtendRight_apply (f f' f'' : ℝ → ℝ) (r : ℝ) :
    c2ExtendRight f f' f'' r =
      if 0 ≤ r then f r else f 0 + f' 0 * r + (1 / 2) * f'' 0 * r ^ 2 := by rfl

theorem c2ExtendRight_of_nonneg {f f' f'' : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    c2ExtendRight f f' f'' r = f r := by simp [c2ExtendRight_apply, hr]

theorem hasDerivAt_c2ExtendRight {f f' f'' : ℝ → ℝ}
    (hf : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Ici 0) r) (r : ℝ) :
    HasDerivAt (c2ExtendRight f f' f'') (c1ExtendRight f' f'' r) r := by
  have hquad : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ f 0 + f' 0 * x + (1 / 2) * f'' 0 * x ^ 2)
        (f' 0 + f'' 0 * s) s := fun s ↦
    (((((hasDerivAt_id s).const_mul (f' 0)).const_add (f 0)).fun_add
      ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * f'' 0)))).congr_deriv (by ring)
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [c1ExtendRight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)]
    exact (hquad r).congr_of_eventuallyEq (eventually_nhds_iff.mpr
      ⟨Iio 0, fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs), isOpen_Iio, hr⟩)
  · rw [c1ExtendRight_of_nonneg le_rfl]
    have hright : HasDerivWithinAt (c2ExtendRight f f' f'') (f' 0) (Ici 0) 0 :=
      (hf 0 le_rfl).congr (fun s hs ↦ c2ExtendRight_of_nonneg hs) (c2ExtendRight_of_nonneg le_rfl)
    have hleft : HasDerivWithinAt (c2ExtendRight f f' f'') (f' 0) (Iic 0) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ f 0 + f' 0 * x + (1 / 2) * f'' 0 * x ^ 2) (f' 0) 0 := by
        simpa using hquad 0
      refine h0.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [c2ExtendRight_apply])
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp [c2ExtendRight_apply]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  · rw [c1ExtendRight_of_nonneg hr.le]
    exact ((hf r hr.le).hasDerivAt (Ici_mem_nhds hr)).congr_of_eventuallyEq
      (eventually_nhds_iff.mpr ⟨Ioi 0, fun s hs ↦ c2ExtendRight_of_nonneg hs.le, isOpen_Ioi, hr⟩)

theorem contDiff_two_c2ExtendRight {f f' f'' : ℝ → ℝ}
    (hf : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Ici 0) r)
    (hf' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt f' (f'' r) (Ici 0) r)
    (hf'' : ContinuousOn f'' (Ici 0)) : ContDiff ℝ 2 (c2ExtendRight f f' f'') := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_c2ExtendRight hf r).differentiableAt, by simp, ?_⟩
  rw [show deriv (c2ExtendRight f f' f'') = c1ExtendRight f' f'' by
    ext r; exact (hasDerivAt_c2ExtendRight hf r).deriv]
  exact contDiff_one_c1ExtendRight hf' hf''

end HalfLineExtensions

/-! ### 2. Smooth 3D Truncated Autonomous Plasma Field and Global `C^∞` Flow -/

section SmoothPlasmaFlow

/-- Smooth 1D cutoff bump function equal to `1` on `[-R^2, R^2]` and `0` outside
`(-(R + 1)^2, (R + 1)^2)`. -/
noncomputable def plasmaBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) where
  rIn := R ^ 2
  rOut := (R + 1) ^ 2
  rIn_pos := sq_pos_of_pos hR
  rIn_lt_rOut := by nlinarith

@[simp]
theorem plasmaBump_rIn (R : ℝ) (hR : 0 < R) : (plasmaBump R hR).rIn = R ^ 2 := by rfl

@[simp]
theorem plasmaBump_rOut (R : ℝ) (hR : 0 < R) : (plasmaBump R hR).rOut = (R + 1) ^ 2 := by rfl

/-- Smooth compactly-cutoff 3D autonomous characteristic vector field on `ℝ × ℝ × ℝ` representing
`(F, G, ∫₀ᵗ F) ↦ (-F^2 - G - ν F, F - d F G, F)` inside `{F^2 + G^2 ≤ R^2}`. -/
noncomputable def smoothPlasma3DField (d : ℕ) (ν R : ℝ) (hR : 0 < R) (w : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  plasmaBump R hR (w.1 ^ 2 + w.2.1 ^ 2) •
    (-w.1 ^ 2 - w.2.1 - ν * w.1, w.1 - (d : ℝ) * w.1 * w.2.1, w.1)

@[simp, grind =]
theorem smoothPlasma3DField_apply (d : ℕ) (ν R : ℝ) (hR : 0 < R) (w : ℝ × ℝ × ℝ) :
    smoothPlasma3DField d ν R hR w =
      plasmaBump R hR (w.1 ^ 2 + w.2.1 ^ 2) •
        (-w.1 ^ 2 - w.2.1 - ν * w.1, w.1 - (d : ℝ) * w.1 * w.2.1, w.1) := by rfl

theorem smoothPlasma3DField_eq_of_sq_le {d : ℕ} {ν R : ℝ} (hR : 0 < R) {w : ℝ × ℝ × ℝ}
    (hw : w.1 ^ 2 + w.2.1 ^ 2 ≤ R ^ 2) :
    smoothPlasma3DField d ν R hR w =
      (-w.1 ^ 2 - w.2.1 - ν * w.1, w.1 - (d : ℝ) * w.1 * w.2.1, w.1) := by
  have hmem : w.1 ^ 2 + w.2.1 ^ 2 ∈ Metric.closedBall (0 : ℝ) (plasmaBump R hR).rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), plasmaBump_rIn]; exact hw
  rw [smoothPlasma3DField_apply, (plasmaBump R hR).one_of_mem_closedBall hmem, one_smul]

theorem smoothPlasma3DField_eq_zero_of_sq_ge {d : ℕ} {ν R : ℝ} (hR : 0 < R) {w : ℝ × ℝ × ℝ}
    (hw : (R + 1) ^ 2 ≤ w.1 ^ 2 + w.2.1 ^ 2) :
    smoothPlasma3DField d ν R hR w = 0 := by
  have hdist : (plasmaBump R hR).rOut ≤ dist (w.1 ^ 2 + w.2.1 ^ 2) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      plasmaBump_rOut]; exact hw
  rw [smoothPlasma3DField_apply, (plasmaBump R hR).zero_of_le_dist hdist, zero_smul]

theorem contDiff_smoothPlasma3DField (d : ℕ) (ν R : ℝ) (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothPlasma3DField d ν R hR) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ ↦ w.1) := contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ ↦ w.2.1) := contDiff_fst.comp contDiff_snd
  exact ((plasmaBump R hR).contDiff.comp ((h1.pow 2).add (h2.pow 2))).smul
    (((((h1.pow 2).neg).sub h2).sub (contDiff_const.mul h1)).prodMk
      ((h1.sub ((contDiff_const.mul h1).mul h2)).prodMk h1))

private theorem sq_add_sq_ge_of_norm_ge {R : ℝ} (hR : 0 < R) {p : ℝ × ℝ}
    (hp : R + 1 ≤ ‖p‖) : (R + 1) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, le_max_iff] at hp
  rcases hp with h1 | h2
  · have : |p.1| = ‖p.1‖ := rfl; nlinarith [sq_abs p.1, sq_nonneg p.2]
  · have : |p.2| = ‖p.2‖ := rfl; nlinarith [sq_abs p.2, sq_nonneg p.1]

theorem exists_lipschitzWith_smoothPlasma3DField (d : ℕ) (ν R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ≥0, LipschitzWith K (smoothPlasma3DField d ν R hR) := by
  let v₂ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ smoothPlasma3DField d ν R hR (p.1, p.2, 0)
  have hv₂_cd : ContDiff ℝ (⊤ : ℕ∞) v₂ :=
    (contDiff_smoothPlasma3DField d ν R hR).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (R + 2)).exists_bound_of_continuousOn
    (hv₂_cd.continuous_fderiv (by decide)).continuousOn
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  have hv₂_lip : LipschitzWith K v₂ := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hv₂_cd.differentiable (by decide)) fun p ↦ ?_
    change ‖fderiv ℝ v₂ p‖ ≤ max C 0
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 2)
    · exact (hC p hp).trans (le_max_left _ _)
    · have hp_gt : R + 2 < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      have hev : v₂ =ᶠ[𝓝 p] 0 := eventually_nhds_iff.mpr
        ⟨{q : ℝ × ℝ | R + 1 < ‖q‖},
          fun q hq ↦ smoothPlasma3DField_eq_zero_of_sq_ge hR (sq_add_sq_ge_of_norm_ge hR hq.le),
          isOpen_lt continuous_const continuous_norm, show R + 1 < ‖p‖ by linarith⟩
      rw [hev.fderiv_eq]; simp
  have hproj : LipschitzWith 1 (fun w : ℝ × ℝ × ℝ ↦ (w.1, w.2.1)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
      exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  exact (hv₂_lip.comp hproj).weaken (by simp)

theorem exists_norm_bound_smoothPlasma3DField (d : ℕ) (ν R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ × ℝ × ℝ, ‖smoothPlasma3DField d ν R hR w‖ ≤ M := by
  let v₂ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ smoothPlasma3DField d ν R hR (p.1, p.2, 0)
  have hv₂_cont : Continuous v₂ :=
    (contDiff_smoothPlasma3DField d ν R hR).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (R + 1)).exists_bound_of_continuousOn
    hv₂_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w ↦ ?_⟩
  change ‖v₂ (w.1, w.2.1)‖ ≤ max C 0
  by_cases hp : (w.1, w.2.1) ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1)
  · exact (hC (w.1, w.2.1) hp).trans (le_max_left _ _)
  · have hp_ge : R + 1 ≤ ‖(w.1, w.2.1)‖ := by
      have : ¬ ‖(w.1, w.2.1)‖ ≤ R + 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      linarith
    rw [show v₂ (w.1, w.2.1) = 0 from
      smoothPlasma3DField_eq_zero_of_sq_ge hR (sq_add_sq_ge_of_norm_ge hR hp_ge), norm_zero]
    exact le_max_right _ _

/-- Global `C^∞` flow of the truncated 3D characteristic vector field `smoothPlasma3DField`. -/
noncomputable def smoothPlasmaFlow (d : ℕ) (ν R : ℝ) (hR : 0 < R) (z₀ : ℝ × ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  ODE.globalSolution (smoothPlasma3DField d ν R hR)
    (exists_lipschitzWith_smoothPlasma3DField d ν R hR).choose_spec z₀ t

theorem smoothPlasmaFlow_zero (d : ℕ) (ν R : ℝ) (hR : 0 < R) (z₀ : ℝ × ℝ × ℝ) :
    smoothPlasmaFlow d ν R hR z₀ 0 = z₀ := ODE.globalSolution_zero _ _ _

theorem hasDerivAt_smoothPlasmaFlow (d : ℕ) (ν R : ℝ) (hR : 0 < R) (z₀ : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (smoothPlasmaFlow d ν R hR z₀)
      (smoothPlasma3DField d ν R hR (smoothPlasmaFlow d ν R hR z₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ _ _

theorem contDiff_smoothPlasmaFlow (d : ℕ) (ν R : ℝ) (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ smoothPlasmaFlow d ν R hR p.1 p.2) := by
  have h := ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) (smoothPlasma3DField d ν R hR)
    (exists_lipschitzWith_smoothPlasma3DField d ν R hR).choose_spec
    (by simpa using contDiff_smoothPlasma3DField d ν R hR)
  rw [show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (⊤ : ℕ∞) by simp] at h
  exact h

theorem smoothPlasmaFlow_isCharacteristicFG {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {z₀ : ℝ × ℝ × ℝ} {J : Set ℝ}
    (hball : ∀ t ∈ J,
      (smoothPlasmaFlow d ν R hR z₀ t).1 ^ 2 +
        (smoothPlasmaFlow d ν R hR z₀ t).2.1 ^ 2 ≤ R ^ 2) :
    IsCharacteristicFG d ν
      (fun t ↦ (smoothPlasmaFlow d ν R hR z₀ t).1)
      (fun t ↦ (smoothPlasmaFlow d ν R hR z₀ t).2.1) J ∧
    ∀ t ∈ J,
      HasDerivWithinAt (fun s ↦ (smoothPlasmaFlow d ν R hR z₀ s).2.2)
        (smoothPlasmaFlow d ν R hR z₀ t).1 J t := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := hasDerivAt_smoothPlasmaFlow d ν R hR z₀ t
    rw [smoothPlasma3DField_eq_of_sq_le hR (hball t ht)] at hd
    exact ⟨(hasDerivAt_fst_comp hd).hasDerivWithinAt,
      (hasDerivAt_fst_comp (hasDerivAt_snd_comp hd)).hasDerivWithinAt⟩
  · have hd := hasDerivAt_smoothPlasmaFlow d ν R hR z₀ t
    rw [smoothPlasma3DField_eq_of_sq_le hR (hball t ht)] at hd
    exact (hasDerivAt_snd_comp (hasDerivAt_snd_comp hd)).hasDerivWithinAt

private theorem hasDerivWithinAt_primitive_on_Icc {F : ℝ → ℝ} {a b t₀ : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, F τ) (F t) (Icc a b) t := by
  intro t ht
  let Fext : ℝ → ℝ := fun s ↦ F (Set.projIcc a b hab s)
  have hFext : Continuous Fext :=
    hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  have hd : HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, Fext τ) (Fext t) (Icc a b) t :=
    (intervalIntegral.integral_hasDerivAt_right (hFext.intervalIntegrable _ _)
      hFext.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hFext.continuousAt).hasDerivWithinAt
  have heq : EqOn (fun x ↦ ∫ τ in t₀..x, F τ) (fun x ↦ ∫ τ in t₀..x, Fext τ) (Icc a b) := by
    intro x hx; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτab : τ ∈ Icc a b := by
      simpa only [min_self, max_self] using
        Icc_subset_Icc (min_le_min ht₀.1 hx.1) (max_le_max ht₀.2 hx.2) hτ
    simp [Fext, Set.projIcc_of_mem hab hτab]
  rw [← show Fext t = F t by simp [Fext, Set.projIcc_of_mem hab ht]]
  exact hd.congr heq (heq ht)

theorem isCharacteristicFG_eq_smoothPlasmaFlow {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F G : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hFG : IsCharacteristicFG d ν F G J)
    (hball : ∀ t ∈ J, F t ^ 2 + G t ^ 2 ≤ R ^ 2) :
    ∀ t ∈ J,
      F t = (smoothPlasmaFlow d ν R hR (F 0, G 0, 0) t).1 ∧
      G t = (smoothPlasmaFlow d ν R hR (F 0, G 0, 0) t).2.1 := by
  intro t ht
  set a := min (0 : ℝ) t; set b := max (0 : ℝ) t
  have hsub : Icc a b ⊆ J := by
    rcases le_total 0 t with h | h
    · simpa [a, b, h] using hJ.out h0 ht
    · simpa [a, b, h] using hJ.out ht h0
  have hintF := hasDerivWithinAt_primitive_on_Icc (min_le_max : a ≤ b)
    (fun s hs ↦ ((hFG s (hsub hs)).1.mono hsub).continuousWithinAt) ⟨min_le_left _ _,
      le_max_left _ _⟩
  let γ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (F s, G s, ∫ τ in (0 : ℝ)..s, F τ)
  let Φ : ℝ → ℝ × ℝ × ℝ := smoothPlasmaFlow d ν R hR (F 0, G 0, 0)
  have hK := (exists_lipschitzWith_smoothPlasma3DField d ν R hR).choose_spec
  have hdiff : ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ γ τ - Φ τ)
        (smoothPlasma3DField d ν R hR (γ s) - smoothPlasma3DField d ν R hR (Φ s))
        (Icc a b) s := fun s hs ↦ by
    have hγ : HasDerivWithinAt γ (smoothPlasma3DField d ν R hR (γ s)) (Icc a b) s := by
      rw [smoothPlasma3DField_eq_of_sq_le hR (hball s (hsub hs))]
      exact hasDerivWithinAt_prodMk ((hFG s (hsub hs)).1.mono hsub)
        (hasDerivWithinAt_prodMk ((hFG s (hsub hs)).2.mono hsub) (hintF s hs))
    exact hγ.sub (hasDerivAt_smoothPlasmaFlow d ν R hR (F 0, G 0, 0) s).hasDerivWithinAt
  have heq : γ t = Φ t := sub_eq_zero.mp
    (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hdiff
      (fun s _ ↦ by simpa only [dist_eq_norm] using hK.dist_le_mul (γ s) (Φ s))
      ⟨min_le_left _ _, le_max_left _ _⟩ (by simp [γ, Φ, smoothPlasmaFlow_zero])
      t ⟨min_le_right _ _, le_max_right _ _⟩)
  exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq⟩

end SmoothPlasmaFlow

/-! ### 3. Exact Variational ODE and Radon Block Linear System `\eqref{LinQ4}` -/

section VariationalRadonBridge

/-- Characteristic state `(F̃(t, r₀), G̃(t, r₀), ∫₀ᵗ F̃(τ, r₀) dτ)` along `smoothPlasmaFlow`. -/
noncomputable def charState (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ : ℝ → ℝ) (t r₀ : ℝ) :
    ℝ × ℝ × ℝ := smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) t

@[simp, grind =]
theorem charState_apply (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ : ℝ → ℝ) (t r₀ : ℝ) :
    charState d ν R hR F₀ G₀ t r₀ = smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) t := by rfl

/-- Characteristic radial coordinate `r(t, r₀) = r₀ * exp(∫₀ᵗ F̃(τ, r₀) dτ)`. -/
noncomputable def charRadius (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ : ℝ → ℝ) (t r₀ : ℝ) : ℝ :=
  r₀ * Real.exp (charState d ν R hR F₀ G₀ t r₀).2.2

@[simp, grind =]
theorem charRadius_apply (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ : ℝ → ℝ) (t r₀ : ℝ) :
    charRadius d ν R hR F₀ G₀ t r₀ =
      r₀ * Real.exp (charState d ν R hR F₀ G₀ t r₀).2.2 := by rfl

/-- Directional derivative of the 3D characteristic flow with respect to initial data in the
direction `(F₀'(r₀), G₀'(r₀), 0)`. -/
noncomputable def variationalVec (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ)
    (t r₀ : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (fun z ↦ smoothPlasmaFlow d ν R hR z t) (F₀ r₀, G₀ r₀, 0) (F₀' r₀, G₀' r₀, 0)

@[simp, grind =]
theorem variationalVec_apply (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) :
    variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀ =
      fderiv ℝ (fun z ↦ smoothPlasmaFlow d ν R hR z t) (F₀ r₀, G₀ r₀, 0) (F₀' r₀, G₀' r₀, 0) := by
  rfl

/-- Radon scalar Jacobian factor `Q(t, r₀) = 1 + r₀ ∂_{r₀}(∫₀ᵗ F̃)`. -/
noncomputable def radonQ (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) : ℝ :=
  1 + r₀ * (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀).2.2

@[simp, grind =]
theorem radonQ_apply (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) :
    radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ =
      1 + r₀ * (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀).2.2 := by rfl

/-- First Radon momentum component `P₁(t, r₀) = r₀ ∂_{r₀} F̃(t, r₀)`. -/
noncomputable def radonP1 (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) :
    ℝ := r₀ * (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀).1

@[simp, grind =]
theorem radonP1_apply (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) :
    radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀ =
      r₀ * (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀).1 := by rfl

/-- Second Radon momentum component `P₂(t, r₀) = r₀ ∂_{r₀} G̃(t, r₀)`. -/
noncomputable def radonP2 (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) :
    ℝ := r₀ * (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀).2.1

@[simp, grind =]
theorem radonP2_apply (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) :
    radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀ =
      r₀ * (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀).2.1 := by rfl

theorem variationalVec_zero (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (r₀ : ℝ) :
    variationalVec d ν R hR F₀ G₀ F₀' G₀' 0 r₀ = (F₀' r₀, G₀' r₀, 0) := by
  have hid : (fun z : ℝ × ℝ × ℝ ↦ smoothPlasmaFlow d ν R hR z 0) = id := by
    ext z <;> simp [smoothPlasmaFlow_zero]
  rw [variationalVec_apply, hid, fderiv_id]; rfl

theorem radonQ_zero (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (r₀ : ℝ) :
    radonQ d ν R hR F₀ G₀ F₀' G₀' 0 r₀ = 1 := by rw [radonQ_apply, variationalVec_zero]; simp

theorem radonP1_zero (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (r₀ : ℝ) :
    radonP1 d ν R hR F₀ G₀ F₀' G₀' 0 r₀ = r₀ * F₀' r₀ := by rw [radonP1_apply, variationalVec_zero]

theorem radonP2_zero (d : ℕ) (ν R : ℝ) (hR : 0 < R) (F₀ G₀ F₀' G₀' : ℝ → ℝ) (r₀ : ℝ) :
    radonP2 d ν R hR F₀ G₀ F₀' G₀' 0 r₀ = r₀ * G₀' r₀ := by rw [radonP2_apply, variationalVec_zero]

theorem hasDerivAt_charState_r {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ} {t r₀ : ℝ}
    (hF₀ : HasDerivAt F₀ (F₀' r₀) r₀) (hG₀ : HasDerivAt G₀ (G₀' r₀) r₀) :
    HasDerivAt (fun s ↦ charState d ν R hR F₀ G₀ t s)
      (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀) r₀ := by
  have hflow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ smoothPlasmaFlow d ν R hR z t) :=
    (contDiff_smoothPlasmaFlow d ν R hR).comp (contDiff_id.prodMk contDiff_const)
  exact (hflow_cd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r₀
    (hasDerivAt_prodMk hF₀ (hasDerivAt_prodMk hG₀ (hasDerivAt_const r₀ (0 : ℝ))))

theorem hasDerivAt_charRadius_r {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ} {t r₀ : ℝ}
    (hF₀ : HasDerivAt F₀ (F₀' r₀) r₀) (hG₀ : HasDerivAt G₀ (G₀' r₀) r₀) :
    HasDerivAt (fun s ↦ charRadius d ν R hR F₀ G₀ t s)
      (Real.exp (charState d ν R hR F₀ G₀ t r₀).2.2 *
        radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) r₀ := by
  have hcs : HasDerivAt (fun s ↦ charState d ν R hR F₀ G₀ t s)
      (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀) r₀ := hasDerivAt_charState_r hR hF₀ hG₀
  have h22 := hasDerivAt_snd_comp (hasDerivAt_snd_comp hcs)
  refine ((hasDerivAt_id r₀).mul h22.exp).congr_deriv ?_
  simp only [id_eq, radonQ_apply]; ring

theorem hasDerivAt_charRadius_t (d : ℕ) (ν R : ℝ) (hR : 0 < R)
    (F₀ G₀ : ℝ → ℝ) (t r₀ : ℝ) :
    HasDerivAt (fun τ ↦ charRadius d ν R hR F₀ G₀ τ r₀)
      ((smoothPlasma3DField d ν R hR (charState d ν R hR F₀ G₀ t r₀)).2.2 *
        charRadius d ν R hR F₀ G₀ t r₀) t := by
  have h22 := hasDerivAt_snd_comp (hasDerivAt_snd_comp
    (hasDerivAt_smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) t))
  refine (h22.exp.const_mul r₀).congr_deriv ?_
  simp only [charRadius_apply, charState_apply]; ring

theorem hasDerivAt_charRadius_t_of_sq_le {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F₀ G₀ : ℝ → ℝ} {t r₀ : ℝ}
    (hball : (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
      (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R ^ 2) :
    HasDerivAt (fun τ ↦ charRadius d ν R hR F₀ G₀ τ r₀)
      ((charState d ν R hR F₀ G₀ t r₀).1 * charRadius d ν R hR F₀ G₀ t r₀) t := by
  have h := hasDerivAt_charRadius_t d ν R hR F₀ G₀ t r₀
  rwa [smoothPlasma3DField_eq_of_sq_le hR hball] at h

private theorem hasDerivAt_variationalVec_global (d : ℕ) (ν R : ℝ) (hR : 0 < R)
    (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) :
    HasDerivAt (fun τ ↦ variationalVec d ν R hR F₀ G₀ F₀' G₀' τ r₀)
      (fderiv ℝ (smoothPlasma3DField d ν R hR) (charState d ν R hR F₀ G₀ t r₀)
        (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀)) t := by
  let z₀ : ℝ × ℝ × ℝ := (F₀ r₀, G₀ r₀, 0)
  let v : ℝ × ℝ × ℝ := (F₀' r₀, G₀' r₀, 0)
  let g : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ smoothPlasmaFlow d ν R hR (z₀ + p.1 • v) p.2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_smoothPlasmaFlow d ν R hR).comp
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  have hg_symm : IsSymmSndFDerivAt ℝ g (0, t) := hg_cd.contDiffAt.isSymmSndFDerivAt (by simp)
  have hfg_fd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (0, t)) (0, t) :=
    ((hg_cd.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by decide) _).hasFDerivAt
  have h1_eq : ∀ τ : ℝ, fderiv ℝ g (0, τ) (1, 0) =
      variationalVec d ν R hR F₀ G₀ F₀' G₀' τ r₀ := fun τ ↦ by
    have hcomp_s := (hg_cd.differentiable (by decide) (0, τ)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const 0 τ))
    have hflow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ smoothPlasmaFlow d ν R hR z τ) :=
      (contDiff_smoothPlasmaFlow d ν R hR).comp (contDiff_id.prodMk contDiff_const)
    have hfd : HasFDerivAt (fun z ↦ smoothPlasmaFlow d ν R hR z τ)
        (fderiv ℝ (fun z ↦ smoothPlasmaFlow d ν R hR z τ) z₀) (z₀ + (0 : ℝ) • v) := by
      simpa using (hflow_cd.differentiable (by decide) z₀).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ z₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
    have hcomp_z : HasDerivAt (fun s : ℝ ↦ g (s, τ))
        (variationalVec d ν R hR F₀ G₀ F₀' G₀' τ r₀) 0 := by
      simpa [Function.comp_def, g, z₀, v, variationalVec_apply] using
        hfd.comp_hasDerivAt 0 hline
    exact hcomp_s.unique hcomp_z
  have h2_eq : ∀ s : ℝ, fderiv ℝ g (s, t) (0, 1) = smoothPlasma3DField d ν R hR (g (s, t)) :=
    fun s ↦
      ((hg_cd.differentiable (by decide) (s, t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prodMk (hasDerivAt_const t s) (hasDerivAt_id t))).unique
        (hasDerivAt_smoothPlasmaFlow d ν R hR (z₀ + s • v) t)
  have hdt : HasDerivAt (fun τ ↦ variationalVec d ν R hR F₀ G₀ F₀' G₀' τ r₀)
      (fderiv ℝ (fderiv ℝ g) (0, t) (0, 1) (1, 0)) t := by
    have hpath := hfg_fd.comp_hasDerivAt t
      (hasDerivAt_prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply, h1_eq] using
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ) (1, 0)).hasFDerivAt.comp_hasDerivAt t hpath
  have hds1 : HasDerivAt (fun s ↦ smoothPlasma3DField d ν R hR (g (s, t)))
      (fderiv ℝ (fderiv ℝ g) (0, t) (1, 0) (0, 1)) 0 := by
    have hpath := hfg_fd.comp_hasDerivAt 0
      (hasDerivAt_prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const 0 t))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply, h2_eq] using
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ) (0, 1)).hasFDerivAt.comp_hasDerivAt 0 hpath
  have hds2 : HasDerivAt (fun s ↦ smoothPlasma3DField d ν R hR (g (s, t)))
      (fderiv ℝ (smoothPlasma3DField d ν R hR) (charState d ν R hR F₀ G₀ t r₀)
        (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀)) 0 := by
    have hv_fd : HasFDerivAt (smoothPlasma3DField d ν R hR)
        (fderiv ℝ (smoothPlasma3DField d ν R hR) (charState d ν R hR F₀ G₀ t r₀)) (g (0, t)) := by
      simpa [g, z₀] using
        ((contDiff_smoothPlasma3DField d ν R hR).differentiable (by decide)
          (charState d ν R hR F₀ G₀ t r₀)).hasFDerivAt
    have hgs : HasDerivAt (fun s : ℝ ↦ g (s, t))
        (variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀) 0 := by
      rw [← h1_eq t]
      exact (hg_cd.differentiable (by decide) (0, t)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const 0 t))
    exact hv_fd.comp_hasDerivAt 0 hgs
  rw [hg_symm.eq (0, 1) (1, 0), hds1.unique hds2] at hdt; exact hdt

private theorem fderiv_smoothPlasma3DField_of_sq_lt {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {w u : ℝ × ℝ × ℝ} (hw : w.1 ^ 2 + w.2.1 ^ 2 < R ^ 2) :
    fderiv ℝ (smoothPlasma3DField d ν R hR) w u =
      ((-2 * w.1 - ν) * u.1 - u.2.1,
        (1 - (d : ℝ) * w.2.1) * u.1 - (d : ℝ) * w.1 * u.2.1, u.1) := by
  let poly : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p ↦ (-p.1 ^ 2 - p.2.1 - ν * p.1, p.1 - (d : ℝ) * p.1 * p.2.1, p.1)
  have hev : smoothPlasma3DField d ν R hR =ᶠ[𝓝 w] poly := eventually_nhds_iff.mpr
    ⟨{p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 < R ^ 2},
      fun p hp ↦ smoothPlasma3DField_eq_of_sq_le hR hp.le,
      isOpen_lt ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))
        continuous_const, hw⟩
  rw [hev.fderiv_eq]
  have hpoly_cd : ContDiff ℝ 1 poly := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
    exact ((((h1.pow 2).neg).sub h2).sub (contDiff_const.mul h1)).prodMk
      ((h1.sub ((contDiff_const.mul h1).mul h2)).prodMk h1)
  have hline : HasDerivAt (fun s : ℝ ↦ poly (w + s • u)) (fderiv ℝ poly w u) 0 := by
    have hfd : HasFDerivAt poly (fderiv ℝ poly w) (w + (0 : ℝ) • u) := by
      simpa using (hpoly_cd.differentiable (by decide) w).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ ↦ w + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hl
  have h1 : HasDerivAt (fun s : ℝ ↦ w.1 + s * u.1) u.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add w.1
  have h2 : HasDerivAt (fun s : ℝ ↦ w.2.1 + s * u.2.1) u.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.1).const_add w.2.1
  have hc1 : HasDerivAt (fun s : ℝ ↦ -(w.1 + s * u.1) ^ 2 - (w.2.1 + s * u.2.1) -
      ν * (w.1 + s * u.1)) ((-2 * w.1 - ν) * u.1 - u.2.1) 0 :=
    ((((h1.pow 2).neg).fun_sub h2).fun_sub (h1.const_mul ν)).congr_deriv (by simp; ring)
  have hc2 : HasDerivAt (fun s : ℝ ↦ (w.1 + s * u.1) - (d : ℝ) * (w.1 + s * u.1) *
      (w.2.1 + s * u.2.1)) ((1 - (d : ℝ) * w.2.1) * u.1 - (d : ℝ) * w.1 * u.2.1) 0 :=
    (h1.fun_sub ((h1.const_mul (d : ℝ)).mul h2)).congr_deriv (by simp; ring)
  have hdirect : HasDerivAt (fun s : ℝ ↦ poly (w + s • u))
      ((-2 * w.1 - ν) * u.1 - u.2.1,
        (1 - (d : ℝ) * w.2.1) * u.1 - (d : ℝ) * w.1 * u.2.1, u.1) 0 := by
    simpa [poly, smul_eq_mul] using hasDerivAt_prodMk hc1 (hasDerivAt_prodMk hc2 h1)
  exact hline.unique hdirect

theorem variational_isBlockLinearSolOn {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ} {J : Set ℝ} {r₀ : ℝ}
    (hball : ∀ t ∈ J,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2) :
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ Matrix.of fun _ _ ↦ radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀
    let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
      uvMatrix (fun t ↦ radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀)
        (fun t ↦ radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀)
    Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow) (fun _ ↦ 0)
      (plasmaRiccatiM22 d ν (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).1)
        (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).2.1)) Q P J ∧
    Q 0 = 1 ∧
    P 0 = uvMatrix (fun _ ↦ r₀ * F₀' r₀) (fun _ ↦ r₀ * G₀' r₀) 0 := by
  intro Q P
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isBlockLinearSolOn_iff]; intro t ht
    have hv := hasDerivAt_variationalVec_global d ν R hR F₀ G₀ F₀' G₀' t r₀
    rw [fderiv_smoothPlasma3DField_of_sq_lt hR (hball t ht)] at hv
    refine ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_,
      Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      refine (((hasDerivAt_snd_comp (hasDerivAt_snd_comp hv)).const_mul r₀).const_add
        (1 : ℝ)).hasDerivWithinAt.congr_deriv ?_
      simp [P, radonP1_apply, Matrix.mul_apply]
    · fin_cases i <;> fin_cases j
      · refine ((hasDerivAt_fst_comp hv).const_mul r₀).hasDerivWithinAt.congr_deriv ?_
        simp [P, radonP1_apply, radonP2_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · refine ((hasDerivAt_fst_comp (hasDerivAt_snd_comp hv)).const_mul
          r₀).hasDerivWithinAt.congr_deriv ?_
        simp [P, radonP1_apply, radonP2_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext i j; fin_cases i; fin_cases j
    simp only [Q, Matrix.of_apply, radonQ_zero]; rfl
  · ext i j; fin_cases i <;> fin_cases j
    · simp only [P, uvMatrix_apply, radonP1_zero]; rfl
    · simp only [P, uvMatrix_apply, radonP2_zero]; rfl

theorem blockLinear_unique_on_ordConnected {d : ℕ} {ν : ℝ} {F G : ℝ → ℝ}
    {J : Set ℝ} (hJ : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hF : ContinuousOn F J) (hG : ContinuousOn G J)
    {Q₁ Q₂ : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P₁ P₂ : ℝ → Matrix (Fin 2) (Fin 1) ℝ}
    (h1 : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q₁ P₁ J)
    (h2 : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q₂ P₂ J)
    (hQ0 : Q₁ t₀ = Q₂ t₀) (hP0 : P₁ t₀ = P₂ t₀) :
    ∀ t ∈ J, Q₁ t = Q₂ t ∧ P₁ t = P₂ t := by
  intro t ht
  set a := min t₀ t; set b := max t₀ t
  have hsub : Icc a b ⊆ J := by
    rcases le_total t₀ t with h | h
    · simpa [a, b, h] using hJ.out ht₀ ht
    · simpa [a, b, h] using hJ.out ht ht₀
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.mono hsub)
  obtain ⟨CG, hCG⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG.mono hsub)
  set CF' := max CF 0; set CG' := max CG 0
  set K : ℝ := 2 + 2 * CF' + |ν| + (d : ℝ) * CG' + (d : ℝ) * CF'
  let X : ℝ → ℝ × ℝ × ℝ := fun s ↦ ((Q₁ s - Q₂ s) 0 0, (P₁ s - P₂ s) 0 0, (P₁ s - P₂ s) 1 0)
  let X' : ℝ → ℝ × ℝ × ℝ := fun s ↦
    ((X s).2.1, (-2 * F s - ν) * (X s).2.1 - (X s).2.2,
      (1 - (d : ℝ) * G s) * (X s).2.1 - (d : ℝ) * F s * (X s).2.2)
  have hX_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt X (X' s) (Icc a b) s := fun s hs ↦ by
    have h1s := Matrix.isBlockLinearSolOn_iff.mp h1 s (hsub hs)
    have h2s := Matrix.isBlockLinearSolOn_iff.mp h2 s (hsub hs)
    refine hasDerivWithinAt_prodMk
      ((((Matrix.hasDerivWithinAt_iff_entry.mp h1s.1 0 0).mono hsub).sub
        ((Matrix.hasDerivWithinAt_iff_entry.mp h2s.1 0 0).mono hsub)).congr_deriv
        (by simp [X, Matrix.mul_apply]))
      (hasDerivWithinAt_prodMk
        ((((Matrix.hasDerivWithinAt_iff_entry.mp h1s.2 0 0).mono hsub).sub
          ((Matrix.hasDerivWithinAt_iff_entry.mp h2s.2 0 0).mono hsub)).congr_deriv
          (by simp [X, Matrix.mul_apply, Fin.sum_univ_two]; ring))
        ((((Matrix.hasDerivWithinAt_iff_entry.mp h1s.2 1 0).mono hsub).sub
          ((Matrix.hasDerivWithinAt_iff_entry.mp h2s.2 1 0).mono hsub)).congr_deriv
          (by simp [X, Matrix.mul_apply, Fin.sum_univ_two]; ring)))
  have hX_bound : ∀ s ∈ Icc a b, ‖X' s‖ ≤ K * ‖X s‖ := fun s hs ↦ by
    have hCF0 : 0 ≤ CF' := le_max_right _ _; have hCG0 : 0 ≤ CG' := le_max_right _ _
    have h21 : |(X s).2.1| ≤ ‖X s‖ := (le_max_left _ _).trans (le_max_right _ _)
    have h22 : |(X s).2.2| ≤ ‖X s‖ := (le_max_right _ _).trans (le_max_right _ _)
    have ⟨hb2, hb3⟩ := radonP_rhs_norm_le (d := d) (ν := ν)
      ((hCF s hs).trans (le_max_left _ _)) ((hCG s hs).trans (le_max_left _ _))
      hCF0 hCG0 h21 h22
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hXnn : 0 ≤ ‖X s‖ := norm_nonneg (X s)
    rw [Prod.norm_def (X' s), Prod.norm_def (X' s).2]; simp only [Real.norm_eq_abs]
    have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith [abs_nonneg ν]
    refine max_le ?_ (max_le ?_ ?_)
    · change |(X s).2.1| ≤ K * ‖X s‖; nlinarith
    · exact hb2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hXnn)
    · exact hb3.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ν]) hXnn)
  have hXt := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hX_deriv hX_bound ⟨min_le_left _ _, le_max_left _ _⟩ (by simp [X, hQ0, hP0])
    t ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; exact sub_eq_zero.mp (congrArg Prod.fst hXt)
  · ext i j; fin_cases i <;> fin_cases j
    · exact sub_eq_zero.mp (congrArg (fun p ↦ p.2.1) hXt)
    · exact sub_eq_zero.mp (congrArg (fun p ↦ p.2.2) hXt)

end VariationalRadonBridge

/-! ### 4. Global Lyapunov Trapping (`d ≥ 2`) and Uniform Open-Interval Extension -/

section LyapunovGlobalAndExtension

private theorem log_add_inv_ge_aux {u : ℝ} (hu : 0 < u) :
    (1 / Real.sqrt u - 1) ^ 2 + 1 ≤ Real.log u + u⁻¹ := by
  have hlog1 : -Real.log (Real.sqrt u) ≤ (Real.sqrt u)⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu))
  have hlog2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [← Real.sq_sqrt hu.le, Real.log_pow]; norm_num
  have hinv2 : u⁻¹ = (Real.sqrt u)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hu.le]
  have hsq_id : (1 / Real.sqrt u - 1) ^ 2 + 1 =
      (Real.sqrt u)⁻¹ ^ 2 - 2 * (Real.sqrt u)⁻¹ + 2 := by rw [one_div]; ring
  linarith

private theorem lyapunovPhi_two_eq (G F : ℝ) :
    lyapunovPhi 2 G F =
      (2 * F ^ 2 + Real.log (1 - 2 * G) * (1 - 2 * G) + 1) / (2 * (1 - 2 * G)) := rfl

private theorem lyapunovPhi_ne_two_eq {d : ℕ} (hd : d ≠ 2) (G F : ℝ) :
    lyapunovPhi d G F =
      (((d : ℝ) - 2) * F ^ 2 - 2 * G + 1) /
        (((d : ℝ) - 2) * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd

private theorem lyapunovPhi_sublevel_box {d : ℕ} (hd : 2 ≤ d) (C : ℝ) :
    ∃ (GMin GMax FMax : ℝ), GMax < 1 / (d : ℝ) ∧ 0 ≤ FMax ∧
      ∀ {G F : ℝ}, G < 1 / (d : ℝ) → lyapunovPhi d G F ≤ C →
        GMin ≤ G ∧ G ≤ GMax ∧ F ^ 2 ≤ FMax ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (le_trans (by norm_num) hd)
  set C₁ := max C 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge
  by_cases hd2 : d = 2
  · subst hd2
    set uMax := Real.exp (2 * C₁); set rMax := 1 + Real.sqrt (2 * C₁ - 1); set uMin := (rMax ^ 2)⁻¹
    have huMin_pos : 0 < uMin := inv_pos.mpr (sq_pos_of_pos (by positivity : 0 < rMax))
    refine ⟨(1 - uMax) / 2, (1 - uMin) / 2, Real.sqrt (C₁ * uMax), by norm_num; linarith,
      Real.sqrt_nonneg _, fun {G F} hG hphi ↦ ?_⟩
    have hu : 0 < 1 - 2 * G := by norm_num at hG; linarith
    have hphi1 : lyapunovPhi 2 G F ≤ C₁ := hphi.trans (le_max_left _ _)
    rw [show lyapunovPhi 2 G F =
        F ^ 2 / (1 - 2 * G) + (1 / 2) * (Real.log (1 - 2 * G) + (1 - 2 * G)⁻¹) by
      rw [lyapunovPhi_two_eq]; field_simp [hu.ne']; ring] at hphi1
    have hlog := log_add_inv_ge_aux hu
    have hFdiv_nn : 0 ≤ F ^ 2 / (1 - 2 * G) := div_nonneg (sq_nonneg _) hu.le
    have hFdiv_le : F ^ 2 / (1 - 2 * G) ≤ C₁ := by
      linarith [sq_nonneg (1 / Real.sqrt (1 - 2 * G) - 1)]
    have hu_le : 1 - 2 * G ≤ uMax := (Real.log_le_iff_le_exp hu).mp (by linarith [inv_pos.mpr hu])
    have habs_le : 1 / Real.sqrt (1 - 2 * G) - 1 ≤ Real.sqrt (2 * C₁ - 1) :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
        (Real.sqrt_le_sqrt (by linarith)))
    have hinv_le : (Real.sqrt (1 - 2 * G))⁻¹ ≤ rMax := by
      rw [one_div] at habs_le; simp only [rMax]; linarith
    have hsq_inv : (1 - 2 * G)⁻¹ ≤ rMax ^ 2 := by
      have hsq' : (Real.sqrt (1 - 2 * G))⁻¹ ^ 2 ≤ rMax ^ 2 := by
        nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (1 - 2 * G))]
      rwa [inv_pow, Real.sq_sqrt hu.le] at hsq'
    have hu_ge : uMin ≤ 1 - 2 * G := by simpa only [uMin] using inv_le_of_inv_le₀ hu hsq_inv
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    calc F ^ 2 = (F ^ 2 / (1 - 2 * G)) * (1 - 2 * G) := (div_mul_cancel₀ _ hu.ne').symm
      _ ≤ C₁ * uMax := mul_le_mul hFdiv_le hu_le hu.le hC₁_pos.le
  · have hd_gt2 : 2 < d := Nat.lt_of_le_of_ne hd (Ne.symm hd2)
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := sub_pos.mpr (Nat.ofNat_lt_cast.mpr hd_gt2)
    set C' := ((d : ℝ) - 2) * C₁
    set uMax := ((d : ℝ) / 2 * C') ^ ((d : ℝ) / ((d : ℝ) - 2))
    set uMin := (1 / ((d : ℝ) * C₁)) ^ ((d : ℝ) / 2)
    have huMin_pos : 0 < uMin := Real.rpow_pos_of_pos (by positivity) _
    have huMax_pos : 0 < uMax := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨(1 - uMax) / (d : ℝ), (1 - uMin) / (d : ℝ),
      Real.sqrt (C₁ * uMax ^ ((2 : ℝ) / (d : ℝ))),
      by rw [div_lt_div_iff_of_pos_right hd_pos]; linarith, Real.sqrt_nonneg _,
      fun {G F} hG hphi ↦ ?_⟩
    have hu : 0 < 1 - (d : ℝ) * G := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hG)
    have hpow_pos : 0 < (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hu _
    have hmain : ((d : ℝ) - 2) * F ^ 2 - 2 * G + 1 ≤
        C' * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ)) := by
      have hphi1 : lyapunovPhi d G F ≤ C₁ := hphi.trans (le_max_left _ _)
      rw [lyapunovPhi_ne_two_eq hd2] at hphi1
      have := (div_le_iff₀ (mul_pos hd2_pos hpow_pos)).mp hphi1; simp only [C']; linarith
    have h12G : (2 / (d : ℝ)) * (1 - (d : ℝ) * G) + ((d : ℝ) - 2) / (d : ℝ) = 1 - 2 * G := by
      field_simp [hd_pos.ne']; ring
    have hF2_nn : 0 ≤ ((d : ℝ) - 2) * F ^ 2 := mul_nonneg hd2_pos.le (sq_nonneg _)
    have hu_rpow_le : (1 - (d : ℝ) * G) ^ (((d : ℝ) - 2) / (d : ℝ)) ≤ (d : ℝ) / 2 * C' := by
      have hsplit : (1 - (d : ℝ) * G) ^ (((d : ℝ) - 2) / (d : ℝ)) *
          (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ)) = 1 - (d : ℝ) * G := by
        rw [← Real.rpow_add hu, show ((d : ℝ) - 2) / (d : ℝ) + (2 : ℝ) / (d : ℝ) = 1 by
          field_simp [hd_pos.ne']; ring, Real.rpow_one]
      have h1 : ((2 / (d : ℝ)) * (1 - (d : ℝ) * G) ^ (((d : ℝ) - 2) / (d : ℝ))) *
          (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ)) ≤
          C' * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ)) := by
        rw [mul_assoc, hsplit]; linarith [div_pos hd2_pos hd_pos]
      have h2 := le_of_mul_le_mul_right h1 hpow_pos
      calc (1 - (d : ℝ) * G) ^ (((d : ℝ) - 2) / (d : ℝ))
          = (d : ℝ) / 2 * ((2 / (d : ℝ)) * (1 - (d : ℝ) * G) ^ (((d : ℝ) - 2) / (d : ℝ))) := by
              field_simp [hd_pos.ne']
        _ ≤ (d : ℝ) / 2 * C' := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hu_le : 1 - (d : ℝ) * G ≤ uMax := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hu _).le hu_rpow_le
        (div_nonneg hd_pos.le hd2_pos.le)
      rwa [← Real.rpow_mul hu.le, show (((d : ℝ) - 2) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) - 2)) = 1 by
        field_simp [hd_pos.ne', hd2_pos.ne'], Real.rpow_one] at h1
    have hu_ge : uMin ≤ 1 - (d : ℝ) * G := by
      have h1 : ((d : ℝ) - 2) * (1 / (d : ℝ)) ≤
          ((d : ℝ) - 2) * (C₁ * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ))) := by
        rw [mul_one_div]; simp only [C', mul_assoc] at hmain
        linarith [mul_pos (by positivity : (0 : ℝ) < 2 / (d : ℝ)) hu]
      have h2 : 1 / ((d : ℝ) * C₁) ≤ (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ)) := by
        rw [div_le_iff₀ (mul_pos hd_pos hC₁_pos)]
        linarith [(div_le_iff₀ hd_pos).mp (le_of_mul_le_mul_left h1 hd2_pos)]
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
      rwa [← Real.rpow_mul hu.le, show ((2 : ℝ) / (d : ℝ)) * ((d : ℝ) / 2) = 1 by
        field_simp [hd_pos.ne'], Real.rpow_one] at h3
    refine ⟨by rw [div_le_iff₀ hd_pos]; linarith, by rw [le_div_iff₀ hd_pos]; linarith, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    have h1 : ((d : ℝ) - 2) * F ^ 2 ≤
        ((d : ℝ) - 2) * (C₁ * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ))) := by
      simp only [C', mul_assoc] at hmain
      linarith [show 0 < (2 / (d : ℝ)) * (1 - (d : ℝ) * G) + ((d : ℝ) - 2) / (d : ℝ) by positivity]
    exact (le_of_mul_le_mul_left h1 hd2_pos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le hu_le (by positivity)) hC₁_pos.le)

/-- Uniform sub-ball Lyapunov trapping theorem for `d ≥ 2`: every characteristic starting in
`[-B, B] × [-B, GBar]` (`GBar < 1 / d`) stays globally inside a strict sub-ball `R₀ < R` and
strictly inside `{G < 1 / d}` for all `t ≥ 0`. -/
theorem exists_uniform_subball_of_lyapunov {d : ℕ} (hd : 2 ≤ d) {ν B GBar : ℝ}
    (hν : 0 < ν) (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) :
    ∃ (R : ℝ) (hR : 0 < R) (R₀ : ℝ), 0 ≤ R₀ ∧ R₀ < R ∧
      ∀ {f₀ g₀ : ℝ}, |f₀| ≤ B → |g₀| ≤ B → g₀ ≤ GBar →
        (∀ t ∈ Ici (0 : ℝ),
          (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).1 ^ 2 +
            (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).2.1 ^ 2 ≤ R₀ ^ 2 ∧
          (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).2.1 < 1 / (d : ℝ)) ∧
        IsCharacteristicFG d ν
          (fun t ↦ (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).1)
          (fun t ↦ (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).2.1) (Ici 0) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  by_cases hbox : -B ≤ min B GBar
  · let K : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc (-B) (min B GBar)
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lyapunovPhi d p.2 p.1) K := by
      have hu_pos : ∀ p ∈ K, 0 < 1 - (d : ℝ) * p.2 := fun p hp ↦
        sub_pos.mpr ((lt_div_iff₀' hd_pos).mp (hp.2.2.trans_lt ((min_le_right _ _).trans_lt hGBar)))
      by_cases hd2 : d = 2
      · subst hd2
        rw [show (fun p : ℝ × ℝ ↦ lyapunovPhi 2 p.2 p.1) = fun p ↦
            (2 * p.1 ^ 2 + Real.log (1 - 2 * p.2) * (1 - 2 * p.2) + 1) / (2 * (1 - 2 * p.2)) by
          ext p; exact lyapunovPhi_two_eq p.2 p.1]
        have hu2 : ∀ p ∈ K, 1 - 2 * p.2 ≠ 0 := fun p hp ↦ by
          have := hu_pos p hp; norm_num at this; linarith
        refine ContinuousOn.div ?_
          (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul
            continuous_snd.continuousOn)))
          fun p hp ↦ mul_ne_zero two_ne_zero (hu2 p hp)
        exact ((continuousOn_const.mul (continuous_fst.continuousOn.pow 2)).add
          (((continuousOn_const.sub (continuousOn_const.mul continuous_snd.continuousOn)).log
            hu2).mul
            (continuousOn_const.sub (continuousOn_const.mul continuous_snd.continuousOn)))).add
          continuousOn_const
      · rw [show (fun p : ℝ × ℝ ↦ lyapunovPhi d p.2 p.1) = fun p ↦
            (((d : ℝ) - 2) * p.1 ^ 2 - 2 * p.2 + 1) /
              (((d : ℝ) - 2) * (1 - (d : ℝ) * p.2) ^ ((2 : ℝ) / (d : ℝ))) by
          ext p; exact lyapunovPhi_ne_two_eq hd2 p.2 p.1]
        have hd2_ne : (d : ℝ) - 2 ≠ 0 := fun h ↦ hd2 (Nat.cast_injective (sub_eq_zero.mp h))
        have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ 1 - (d : ℝ) * p.2) K :=
          continuousOn_const.sub (continuousOn_const.mul continuous_snd.continuousOn)
        refine ContinuousOn.div
          (((continuousOn_const.mul (continuous_fst.continuousOn.pow 2)).sub
            (continuousOn_const.mul continuous_snd.continuousOn)).add continuousOn_const)
          (continuousOn_const.mul (hu_cont.rpow_const fun p hp ↦ Or.inl (hu_pos p hp).ne'))
          fun p hp ↦ mul_ne_zero hd2_ne (Real.rpow_pos_of_pos (hu_pos p hp) _).ne'
    obtain ⟨pMax, _, hpMax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (⟨(0, -B), ⟨by linarith, hB⟩, ⟨le_rfl, hbox⟩⟩ : K.Nonempty) hK_cont
    set CMax := lyapunovPhi d pMax.2 pMax.1
    obtain ⟨GMin, GMax, FMax, hGMax, _, hsubbox⟩ := lyapunovPhi_sublevel_box hd CMax
    set GStar := max |GMin| |GMax|; set R₀ := Real.sqrt (FMax ^ 2 + GStar ^ 2); set R := R₀ + 1
    have hR_pos : 0 < R := by linarith [Real.sqrt_nonneg (FMax ^ 2 + GStar ^ 2)]
    set G_mid := (GMax + 1 / (d : ℝ)) / 2
    have hGMax_lt_mid : GMax < G_mid := by simp only [G_mid]; linarith
    have hGmid_lt : G_mid < 1 / (d : ℝ) := by simp only [G_mid]; linarith
    refine ⟨R, hR_pos, R₀, Real.sqrt_nonneg _, by linarith, fun {f₀ g₀} hf₀ hg₀ hg₀_bar ↦ ?_⟩
    let Φ : ℝ → ℝ × ℝ × ℝ := smoothPlasmaFlow d ν R hR_pos (f₀, g₀, 0)
    let F : ℝ → ℝ := fun t ↦ (Φ t).1; let G : ℝ → ℝ := fun t ↦ (Φ t).2.1
    have hphi0 : lyapunovPhi d g₀ f₀ ≤ CMax := by
      simpa [CMax] using hpMax (show (f₀, g₀) ∈ K from
        ⟨abs_le.mp hf₀, (abs_le.mp hg₀).1, le_min (abs_le.mp hg₀).2 hg₀_bar⟩)
    have hbox0 := hsubbox (hg₀_bar.trans_lt hGBar) hphi0
    have hsq_of_box : ∀ {gv fv : ℝ}, GMin ≤ gv → gv ≤ GMax → fv ^ 2 ≤ FMax ^ 2 →
        fv ^ 2 + gv ^ 2 ≤ R₀ ^ 2 := fun {gv fv} h1 h2 h3 ↦ by
      have hgabs : |gv| ≤ GStar := abs_le.mpr
        ⟨(neg_le.mp ((neg_le_abs GMin).trans (le_max_left _ _))).trans h1,
          h2.trans ((le_abs_self GMax).trans (le_max_right _ _))⟩
      have hgsq : gv ^ 2 ≤ GStar ^ 2 := by
        rw [← sq_abs gv]; exact sq_le_sq' (by linarith [abs_nonneg gv]) hgabs
      rw [Real.sq_sqrt (by positivity)]; linarith
    have hF0 : F 0 = f₀ := by simp [F, Φ, smoothPlasmaFlow_zero]
    have hG0 : G 0 = g₀ := by simp [G, Φ, smoothPlasmaFlow_zero]
    have hstay : ∀ t ∈ Ici (0 : ℝ), F t ^ 2 + G t ^ 2 < R ^ 2 ∧ G t < G_mid := by
      by_contra hnot; push Not at hnot; obtain ⟨T, hT0, hTbad⟩ := hnot
      have hΦ_cont : Continuous Φ := (contDiff_smoothPlasmaFlow d ν R hR_pos).continuous.comp
        (continuous_const.prodMk continuous_id)
      have hF_cont : Continuous F := continuous_fst.comp hΦ_cont
      have hG_cont : Continuous G := (continuous_fst.comp continuous_snd).comp hΦ_cont
      let S₀ : Set ℝ := Icc 0 T ∩ ({t | R ^ 2 ≤ F t ^ 2 + G t ^ 2} ∪ {t | G_mid ≤ G t})
      have hS₀_closed : IsClosed S₀ := isClosed_Icc.inter
        ((isClosed_le continuous_const ((hF_cont.pow 2).add (hG_cont.pow 2))).union
          (isClosed_le continuous_const hG_cont))
      have hS₀_ne : S₀.Nonempty := ⟨T, ⟨hT0, le_rfl⟩,
        by by_cases h1 : R ^ 2 ≤ F T ^ 2 + G T ^ 2
           · exact Or.inl h1
           · exact Or.inr (hTbad (lt_of_not_ge h1))⟩
      have hS₀_bdd : BddBelow S₀ := ⟨0, fun _ hx ↦ hx.1.1⟩
      set t_star := sInf S₀
      have ht_star_mem : t_star ∈ S₀ := hS₀_closed.csInf_mem hS₀_ne hS₀_bdd
      have hR_lt : R₀ ^ 2 < R ^ 2 := by
        dsimp only [R]; nlinarith [Real.sqrt_nonneg (FMax ^ 2 + GStar ^ 2)]
      have ht_pos : 0 < t_star := lt_of_le_of_ne ht_star_mem.1.1 fun h ↦ by
        have hbad0 := (h ▸ ht_star_mem).2
        simp only [mem_union, mem_ofPred_eq, hF0, hG0] at hbad0
        have := hsq_of_box hbox0.1 hbox0.2.1 hbox0.2.2
        rcases hbad0 with h1 | h2 <;> nlinarith
      have hIco : ∀ s ∈ Ico 0 t_star, F s ^ 2 + G s ^ 2 ≤ R ^ 2 ∧ G s ≤ G_mid := fun s hs ↦ by
        have hs_not : s ∉ S₀ := fun hmem ↦ not_le_of_gt hs.2 (csInf_le hS₀_bdd hmem)
        have hm : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht_star_mem.1.2⟩
        by_contra hbad; push Not at hbad
        rcases le_or_gt (R ^ 2) (F s ^ 2 + G s ^ 2) with h1 | h1
        · exact hs_not ⟨hm, Or.inl h1⟩
        · exact hs_not ⟨hm, Or.inr (hbad h1.le).le⟩
      have hIcc_le : ∀ s ∈ Icc 0 t_star, F s ^ 2 + G s ^ 2 ≤ R ^ 2 ∧ G s ≤ G_mid := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have hne : NeBot (𝓝[Ico 0 t_star] t_star) := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico ht_pos.ne]; exact right_mem_Icc.mpr ht_pos.le)
          exact ⟨le_of_tendsto (((hF_cont.pow 2).add (hG_cont.pow 2)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx ↦ (hIco x hx).1),
            le_of_tendsto (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun x hx ↦ (hIco x hx).2)⟩
        · exact hIco s ⟨hs.1, hlt⟩
      have hFG_star := (smoothPlasmaFlow_isCharacteristicFG hR_pos fun s hs ↦ (hIcc_le s hs).1).1
      have hG_star : ∀ s ∈ Icc 0 t_star, G s < 1 / (d : ℝ) :=
        fun s hs ↦ (hIcc_le s hs).2.trans_lt hGmid_lt
      have h1 := antitoneOn_lyapunovPhi hd1 hν.le ordConnected_Icc hFG_star hG_star
        ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      dsimp only at h1; rw [smoothPlasmaFlow_zero] at h1
      have hbox_s := hsubbox (hG_star t_star ⟨ht_pos.le, le_rfl⟩) (h1.trans hphi0)
      have hsq_s := hsq_of_box hbox_s.1 hbox_s.2.1 hbox_s.2.2
      rcases ht_star_mem.2 with h1' | h2'
      · change R ^ 2 ≤ F t_star ^ 2 + G t_star ^ 2 at h1'
        dsimp only [F, Φ] at h1'; linarith
      · change G_mid ≤ G t_star at h2'; linarith
    have hFG_all := (smoothPlasmaFlow_isCharacteristicFG hR_pos fun t ht ↦ (hstay t ht).1.le).1
    have hG_all : ∀ t ∈ Ici (0 : ℝ), G t < 1 / (d : ℝ) :=
      fun t ht ↦ (hstay t ht).2.trans hGmid_lt
    have hanti := antitoneOn_lyapunovPhi hd1 hν.le ordConnected_Ici hFG_all hG_all
    refine ⟨fun t ht ↦ ?_, hFG_all⟩
    have h1 := hanti (le_rfl : (0 : ℝ) ≤ 0) ht ht
    dsimp only at h1; rw [smoothPlasmaFlow_zero] at h1
    have hbt := hsubbox (hG_all t ht) (h1.trans hphi0)
    exact ⟨hsq_of_box hbt.1 hbt.2.1 hbt.2.2, hG_all t ht⟩
  · refine ⟨1, zero_lt_one, 0, le_rfl, zero_lt_one, fun {f₀ g₀} _ hg₀ hg₀_bar ↦ ?_⟩
    exact absurd ((abs_le.mp hg₀).1.trans (le_min (abs_le.mp hg₀).2 hg₀_bar)) hbox

theorem exists_uniform_ball_of_lyapunov {d : ℕ} (hd : 2 ≤ d) {ν B GBar : ℝ}
    (hν : 0 < ν) (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) :
    ∃ (R : ℝ) (hR : 0 < R), ∀ {f₀ g₀ : ℝ}, |f₀| ≤ B → |g₀| ≤ B → g₀ ≤ GBar →
      (∀ t ∈ Ici (0 : ℝ),
        (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).1 ^ 2 +
          (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).2.1 ^ 2 < R ^ 2 ∧
        (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).2.1 < 1 / (d : ℝ)) ∧
      IsCharacteristicFG d ν
        (fun t ↦ (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).1)
        (fun t ↦ (smoothPlasmaFlow d ν R hR (f₀, g₀, 0) t).2.1) (Ici 0) := by
  obtain ⟨R, hR, R₀, hR₀, hR₀R, hmain⟩ := exists_uniform_subball_of_lyapunov hd hν hB hGBar
  refine ⟨R, hR, fun hf₀ hg₀ hg₀_bar ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hmain hf₀ hg₀ hg₀_bar
  exact ⟨fun t ht ↦ ⟨(h1 t ht).1.trans_lt (by nlinarith), (h1 t ht).2⟩, h2⟩

private theorem norm_radonP_le_gronwall {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ} {a b r₀ : ℝ}
    (hball : ∀ t ∈ Icc a b,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2) :
    let CM : ℝ := max (2 * R + |ν| + 1) (1 + 2 * (d : ℝ) * R)
    ∀ t ∈ Icc a b,
      ‖(radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀, radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀)‖ ≤
        ‖(radonP1 d ν R hR F₀ G₀ F₀' G₀' a r₀, radonP2 d ν R hR F₀ G₀ F₀' G₀' a r₀)‖ *
          Real.exp (CM * (t - a)) ∧
      ‖(radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀, radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀)‖ ≤
        ‖(radonP1 d ν R hR F₀ G₀ F₀' G₀' b r₀, radonP2 d ν R hR F₀ G₀ F₀' G₀' b r₀)‖ *
          Real.exp (CM * (b - t)) := by
  intro CM
  let p : ℝ → ℝ × ℝ := fun t ↦
    (radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀, radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀)
  let p' : ℝ → ℝ × ℝ := fun t ↦
    ((-2 * (charState d ν R hR F₀ G₀ t r₀).1 - ν) * (p t).1 - (p t).2,
      (1 - (d : ℝ) * (charState d ν R hR F₀ G₀ t r₀).2.1) * (p t).1 -
        (d : ℝ) * (charState d ν R hR F₀ G₀ t r₀).1 * (p t).2)
  have hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (p' t) t := fun t ht ↦ by
    have hv := hasDerivAt_variationalVec_global d ν R hR F₀ G₀ F₀' G₀' t r₀
    rw [fderiv_smoothPlasma3DField_of_sq_lt hR (hball t ht)] at hv
    exact hasDerivAt_prodMk
      (((hasDerivAt_fst_comp hv).const_mul r₀).congr_deriv
        (by simp only [p, radonP1_apply, radonP2_apply]; ring))
      (((hasDerivAt_fst_comp (hasDerivAt_snd_comp hv)).const_mul r₀).congr_deriv
        (by simp only [p, radonP1_apply, radonP2_apply]; ring))
  have hp_bound : ∀ t ∈ Icc a b, ‖p' t‖ ≤ CM * ‖p t‖ := fun t ht ↦ by
    have hsq := (hball t ht).le
    have hF : |(charState d ν R hR F₀ G₀ t r₀).1| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq'
      (by nlinarith [sq_nonneg (charState d ν R hR F₀ G₀ t r₀).2.1]) hR.le)
    have hG : |(charState d ν R hR F₀ G₀ t r₀).2.1| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq'
      (by nlinarith [sq_nonneg (charState d ν R hR F₀ G₀ t r₀).1]) hR.le)
    have h1 : |(p t).1| ≤ ‖p t‖ := le_max_left _ _
    have h2 : |(p t).2| ≤ ‖p t‖ := le_max_right _ _
    have ⟨hb1, hb2⟩ := radonP_rhs_norm_le (d := d) (ν := ν) hF hG hR.le hR.le h1 h2
    have hp_nn : 0 ≤ ‖p t‖ := norm_nonneg (p t)
    rw [Prod.norm_def (p' t)]; simp only [Real.norm_eq_abs]
    refine max_le
      (hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_nn))
      (hb2.trans (mul_le_mul_of_nonneg_right ?_ hp_nn))
    have := le_max_right (2 * R + |ν| + 1) (1 + 2 * (d : ℝ) * R); linarith
  refine fun t ht ↦ ⟨?_, ?_⟩
  · have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := p) (f' := p') (δ := ‖p a‖) (K := CM) (ε := 0) (a := a) (b := b)
      (fun s hs ↦ (hp_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hp_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl
      (fun s hs ↦ by simpa using hp_bound s (Ico_subset_Icc_self hs)) t ht
    simpa only [gronwallBound_ε0] using h
  · let q : ℝ → ℝ × ℝ := fun s ↦ p (b - s)
    have hq_deriv : ∀ s ∈ Icc 0 (b - a), HasDerivAt q (-p' (b - s)) s := fun s hs ↦ by
      have hmem : b - s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hlin : HasDerivAt (fun x : ℝ ↦ b - x) (-1) s :=
        ((hasDerivAt_const s b).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)
      simpa [Function.comp_def, q] using (hp_deriv (b - s) hmem).scomp s hlin
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := q) (f' := fun s ↦ -p' (b - s)) (δ := ‖p b‖) (K := CM) (ε := 0) (a := 0) (b := b - a)
      (fun s hs ↦ (hq_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hq_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [q])
      (fun s hs ↦ by
        have hmem : b - s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa [q, norm_neg] using hp_bound (b - s) hmem)
      (b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [q, sub_sub_cancel, sub_zero, gronwallBound_ε0] using h

private theorem extend_ball_and_radonQ_around {d : ℕ} {ν R R₀ BP t₀ cQ : ℝ} (hR : 0 < R)
    (hR₀ : 0 ≤ R₀) (hR₀R : R₀ < R) (hBP : 0 ≤ BP) (hcQ : 0 < cQ)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ}
    (hball₀ : ∀ r₀ ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t₀ r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t₀ r₀).2.1 ^ 2 ≤ R₀ ^ 2)
    (hQ₀ : ∀ r₀ ∈ Ici (0 : ℝ), cQ ≤ radonQ d ν R hR F₀ G₀ F₀' G₀' t₀ r₀)
    (hP₀ : ∀ r₀ ∈ Ici (0 : ℝ),
      |radonP1 d ν R hR F₀ G₀ F₀' G₀' t₀ r₀| ≤ BP ∧
      |radonP2 d ν R hR F₀ G₀ F₀' G₀' t₀ r₀| ≤ BP) :
    ∃ δ > 0, ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 ∧
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ := by
  obtain ⟨Mv, hMv_nn, hMv⟩ := exists_norm_bound_smoothPlasma3DField d ν R hR
  set δ₁ := min 1 ((R ^ 2 - R₀ ^ 2) / (2 * (4 * R₀ * Mv + 2 * Mv ^ 2 + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (div_pos (by nlinarith) (by positivity))
  have hball_δ₁ : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 := fun r₀ hr₀ t ht ↦ by
    have hdist : ‖charState d ν R hR F₀ G₀ t r₀ - charState d ν R hR F₀ G₀ t₀ r₀‖ ≤
        Mv * |t - t₀| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ charState d ν R hR F₀ G₀ τ r₀)
        (f' := fun τ ↦ smoothPlasma3DField d ν R hR (charState d ν R hR F₀ G₀ τ r₀))
        (fun τ _ ↦ (hasDerivAt_smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) τ).hasDerivWithinAt)
        (fun τ _ ↦ hMv _) convex_univ (mem_univ t₀) (mem_univ t)
    have ht_le : |t - t₀| ≤ δ₁ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_le1 : |t - t₀| ≤ 1 := ht_le.trans (min_le_left _ _)
    have hFd : |(charState d ν R hR F₀ G₀ t r₀).1 - (charState d ν R hR F₀ G₀ t₀ r₀).1| ≤
        Mv * |t - t₀| := (le_max_left _ _).trans hdist
    have hGd : |(charState d ν R hR F₀ G₀ t r₀).2.1 - (charState d ν R hR F₀ G₀ t₀ r₀).2.1| ≤
        Mv * |t - t₀| := ((le_max_left _ _).trans (le_max_right _ _)).trans hdist
    have hsq0 := hball₀ r₀ hr₀
    have hF0 : |(charState d ν R hR F₀ G₀ t₀ r₀).1| ≤ R₀ := abs_le.mpr (abs_le_of_sq_le_sq'
      (by nlinarith [sq_nonneg (charState d ν R hR F₀ G₀ t₀ r₀).2.1]) hR₀)
    have hG0 : |(charState d ν R hR F₀ G₀ t₀ r₀).2.1| ≤ R₀ := abs_le.mpr (abs_le_of_sq_le_sq'
      (by nlinarith [sq_nonneg (charState d ν R hR F₀ G₀ t₀ r₀).1]) hR₀)
    have hstep : (4 * R₀ * Mv + 2 * Mv ^ 2) * |t - t₀| < R ^ 2 - R₀ ^ 2 := by
      have hden : 0 < 4 * R₀ * Mv + 2 * Mv ^ 2 + 1 := by positivity
      calc (4 * R₀ * Mv + 2 * Mv ^ 2) * |t - t₀|
          ≤ (4 * R₀ * Mv + 2 * Mv ^ 2 + 1) *
              ((R ^ 2 - R₀ ^ 2) / (2 * (4 * R₀ * Mv + 2 * Mv ^ 2 + 1))) :=
            mul_le_mul (by linarith) (ht_le.trans (min_le_right _ _)) (abs_nonneg _) hden.le
        _ = (R ^ 2 - R₀ ^ 2) / 2 := by field_simp [hden.ne']
        _ < R ^ 2 - R₀ ^ 2 := by nlinarith
    have hFa : |(charState d ν R hR F₀ G₀ t r₀).1| ≤
        |(charState d ν R hR F₀ G₀ t₀ r₀).1| + Mv * |t - t₀| := by
      have := abs_add_le ((charState d ν R hR F₀ G₀ t r₀).1 - (charState d ν R hR F₀ G₀ t₀ r₀).1)
        (charState d ν R hR F₀ G₀ t₀ r₀).1; rw [sub_add_cancel] at this; linarith
    have hGa : |(charState d ν R hR F₀ G₀ t r₀).2.1| ≤
        |(charState d ν R hR F₀ G₀ t₀ r₀).2.1| + Mv * |t - t₀| := by
      have := abs_add_le ((charState d ν R hR F₀ G₀ t r₀).2.1 -
        (charState d ν R hR F₀ G₀ t₀ r₀).2.1)
        (charState d ν R hR F₀ G₀ t₀ r₀).2.1; rw [sub_add_cancel] at this; linarith
    have hsq_t : (Mv * |t - t₀|) ^ 2 ≤ Mv ^ 2 * |t - t₀| := by
      have ht2 : |t - t₀| ^ 2 ≤ |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
      nlinarith [sq_nonneg Mv]
    rw [← sq_abs (charState d ν R hR F₀ G₀ t r₀).1, ← sq_abs (charState d ν R hR F₀ G₀ t r₀).2.1]
    rw [← sq_abs (charState d ν R hR F₀ G₀ t₀ r₀).1,
      ← sq_abs (charState d ν R hR F₀ G₀ t₀ r₀).2.1] at hsq0
    nlinarith [abs_nonneg (charState d ν R hR F₀ G₀ t r₀).1,
      abs_nonneg (charState d ν R hR F₀ G₀ t r₀).2.1,
      abs_nonneg (charState d ν R hR F₀ G₀ t₀ r₀).1,
      abs_nonneg (charState d ν R hR F₀ G₀ t₀ r₀).2.1, mul_nonneg hMv_nn (abs_nonneg (t - t₀))]
  set CM : ℝ := max (2 * R + |ν| + 1) (1 + 2 * (d : ℝ) * R)
  have hCM_nn : 0 ≤ CM := le_trans (by positivity) (le_max_left _ _)
  set CP : ℝ := BP * Real.exp (CM * δ₁)
  set δ := min δ₁ (cQ / (2 * (CP + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos hcQ (by positivity))
  refine ⟨δ, hδ_pos, fun r₀ hr₀ t ht ↦ ?_⟩
  have hsub_δ : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (t₀ - δ₁) (t₀ + δ₁) :=
    Icc_subset_Icc (by linarith [min_le_left δ₁ (cQ / (2 * (CP + 1)))])
      (by linarith [min_le_left δ₁ (cQ / (2 * (CP + 1)))])
  refine ⟨hball_δ₁ r₀ hr₀ t (hsub_δ ht), ?_⟩
  have hP_bdd : ∀ s ∈ Icc (t₀ - δ₁) (t₀ + δ₁),
      |radonP1 d ν R hR F₀ G₀ F₀' G₀' s r₀| ≤ CP := fun s hs ↦ by
    have hP0_n : ‖(radonP1 d ν R hR F₀ G₀ F₀' G₀' t₀ r₀,
        radonP2 d ν R hR F₀ G₀ F₀' G₀' t₀ r₀)‖ ≤ BP := max_le (hP₀ r₀ hr₀).1 (hP₀ r₀ hr₀).2
    rcases le_total t₀ s with hts | hst
    · have hgr := (norm_radonP_le_gronwall hR (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀')
        (a := t₀) (b := t₀ + δ₁) (r₀ := r₀)
        (fun τ hτ ↦ hball_δ₁ r₀ hr₀ τ ⟨by linarith [hτ.1], hτ.2⟩) s ⟨hts, hs.2⟩).1
      exact ((le_max_left _ _).trans hgr).trans
        (mul_le_mul hP0_n (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (Real.exp_pos _).le hBP)
    · have hgr := (norm_radonP_le_gronwall hR (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀')
        (a := t₀ - δ₁) (b := t₀) (r₀ := r₀)
        (fun τ hτ ↦ hball_δ₁ r₀ hr₀ τ ⟨hτ.1, by linarith [hτ.2]⟩) s ⟨hs.1, hst⟩).2
      exact ((le_max_left _ _).trans hgr).trans
        (mul_le_mul hP0_n (Real.exp_le_exp.mpr (by nlinarith [hs.1])) (Real.exp_pos _).le hBP)
  have hQ_deriv : ∀ s ∈ Icc (t₀ - δ₁) (t₀ + δ₁),
      HasDerivWithinAt (fun τ ↦ radonQ d ν R hR F₀ G₀ F₀' G₀' τ r₀)
        (radonP1 d ν R hR F₀ G₀ F₀' G₀' s r₀) (Icc (t₀ - δ₁) (t₀ + δ₁)) s := fun s hs ↦ by
    have hv := hasDerivAt_variationalVec_global d ν R hR F₀ G₀ F₀' G₀' s r₀
    rw [fderiv_smoothPlasma3DField_of_sq_lt hR (hball_δ₁ r₀ hr₀ s hs)] at hv
    refine (((hasDerivAt_snd_comp (hasDerivAt_snd_comp hv)).const_mul r₀).const_add
      (1 : ℝ)).hasDerivWithinAt.congr_deriv (by simp [radonP1_apply])
  have hQ_diff : |radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ - radonQ d ν R hR F₀ G₀ F₀' G₀' t₀ r₀| ≤
      CP * |t - t₀| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hQ_deriv hP_bdd (convex_Icc _ _) ⟨by linarith, by linarith⟩ (hsub_δ ht)
  have hstepQ : CP * |t - t₀| < cQ := by
    have ht_le : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hden : 0 < CP + 1 := by positivity
    calc CP * |t - t₀| ≤ (CP + 1) * (cQ / (2 * (CP + 1))) :=
          mul_le_mul (by linarith) (ht_le.trans (min_le_right _ _)) (abs_nonneg _) hden.le
      _ = cQ / 2 := by field_simp [hden.ne']
      _ < cQ := by linarith
  linarith [(abs_le.mp hQ_diff).1, hQ₀ r₀ hr₀]

/-- Uniform small-time backward extension past `t = 0` preserving both the strict ball bound
`F̃^2 + G̃^2 < R^2` and strict positivity `radonQ > 0`. -/
theorem extend_ball_and_radonQ_left {d : ℕ} {ν R R₀ B : ℝ} (hR : 0 < R)
    (hR₀ : 0 ≤ R₀) (hR₀R : R₀ < R) (hB : 0 ≤ B)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ}
    (hball₀ : ∀ r₀ ∈ Ici (0 : ℝ), F₀ r₀ ^ 2 + G₀ r₀ ^ 2 ≤ R₀ ^ 2)
    (hderiv₀ : ∀ r₀ ∈ Ici (0 : ℝ), |r₀ * F₀' r₀| ≤ B ∧ |r₀ * G₀' r₀| ≤ B) :
    ∃ δ > 0, ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Icc (-δ) 0,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 ∧
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ := by
  obtain ⟨δ, hδ, hmain⟩ := extend_ball_and_radonQ_around (d := d) (ν := ν) (t₀ := 0) (cQ := 1)
    (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀') hR hR₀ hR₀R hB zero_lt_one
    (fun r₀ hr₀ ↦ by simpa [charState_apply, smoothPlasmaFlow_zero] using hball₀ r₀ hr₀)
    (fun r₀ _ ↦ by rw [radonQ_zero])
    (fun r₀ hr₀ ↦ by rw [radonP1_zero, radonP2_zero]; exact hderiv₀ r₀ hr₀)
  exact ⟨δ, hδ, fun r₀ hr₀ t ht ↦ hmain r₀ hr₀ t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- Uniform small-time forward extension past `t = T` preserving both the strict ball bound
`F̃^2 + G̃^2 < R^2` and strict positivity `radonQ > 0`. -/
theorem extend_ball_and_radonQ_right {d : ℕ} {ν R R₀ B T cQ : ℝ} (hR : 0 < R)
    (hR₀ : 0 ≤ R₀) (hR₀R : R₀ < R) (hB : 0 ≤ B) (hT : 0 ≤ T) (hcQ : 0 < cQ)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ}
    (hball : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Icc 0 T,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R₀ ^ 2)
    (hQ : ∀ r₀ ∈ Ici (0 : ℝ), cQ ≤ radonQ d ν R hR F₀ G₀ F₀' G₀' T r₀)
    (hderiv₀ : ∀ r₀ ∈ Ici (0 : ℝ), |r₀ * F₀' r₀| ≤ B ∧ |r₀ * G₀' r₀| ≤ B) :
    ∃ δ > 0, ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Icc T (T + δ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 ∧
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ := by
  set CM : ℝ := max (2 * R + |ν| + 1) (1 + 2 * (d : ℝ) * R)
  set BP : ℝ := B * Real.exp (CM * T)
  have hPT : ∀ r₀ ∈ Ici (0 : ℝ),
      |radonP1 d ν R hR F₀ G₀ F₀' G₀' T r₀| ≤ BP ∧
      |radonP2 d ν R hR F₀ G₀ F₀' G₀' T r₀| ≤ BP := fun r₀ hr₀ ↦ by
    have hgr := (norm_radonP_le_gronwall hR (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀')
      (a := 0) (b := T) (r₀ := r₀)
      (fun t ht ↦ (hball r₀ hr₀ t ht).trans_lt (by nlinarith)) T ⟨hT, le_rfl⟩).1
    have hP0 : ‖(radonP1 d ν R hR F₀ G₀ F₀' G₀' 0 r₀,
        radonP2 d ν R hR F₀ G₀ F₀' G₀' 0 r₀)‖ ≤ B := by
      rw [radonP1_zero, radonP2_zero, Prod.norm_def]
      exact max_le (hderiv₀ r₀ hr₀).1 (hderiv₀ r₀ hr₀).2
    have hnormT : ‖(radonP1 d ν R hR F₀ G₀ F₀' G₀' T r₀,
        radonP2 d ν R hR F₀ G₀ F₀' G₀' T r₀)‖ ≤ BP := by
      rw [sub_zero] at hgr
      exact hgr.trans (mul_le_mul_of_nonneg_right hP0 (Real.exp_pos _).le)
    exact ⟨(le_max_left _ _).trans hnormT, (le_max_right _ _).trans hnormT⟩
  obtain ⟨δ, hδ, hmain⟩ := extend_ball_and_radonQ_around (d := d) (ν := ν) (t₀ := T) (cQ := cQ)
    (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀') hR hR₀ hR₀R (by positivity) hcQ
    (fun r₀ hr₀ ↦ hball r₀ hr₀ T ⟨hT, le_rfl⟩) hQ hPT
  exact ⟨δ, hδ, fun r₀ hr₀ t ht ↦ hmain r₀ hr₀ t ⟨by linarith [ht.1], ht.2⟩⟩

end LyapunovGlobalAndExtension

end Papers.arxiv_2301_00782

end
