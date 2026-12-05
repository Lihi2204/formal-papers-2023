module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v1), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.ThreeArgMinmod
public import PaperLib.NumericalAnalysis.FiniteVolume.VanAlbadaLimiterExt
public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitTVD
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Slope Limiters, MUSCL Reconstruction, and van Albada Estimates

Formalizes the slope limiters, piecewise-linear MUSCL reconstruction, and analytical properties of
the smooth van Albada limiter from Sections 1, 3, and 3.2 of Lu and Tadmor (arXiv:2304.00437v1):

1. **Minmod and $\mathrm{minmod}_\theta$ limiters**: sign-formula characterizations of `minmod`
and `minmodTheta`
   (bridged to `NumericalAnalysis.FiniteVolume.minmod3`), symmetries, contraction bounds, and
   $(1 + \sqrt{2}) / 2 \in [1, 2]$.
2. **Piecewise-linear MUSCL reconstruction**: cell-wise polynomials `musclLinearPoly`,
   global interpolant `musclPiecewiseLinear`, cell-average conservation, cell-wise and global
   `eVariationOn` identities (`eVariationOn_musclPiecewiseLinear_cell`,
   `eVariationOn_musclPiecewiseLinear_univ`, `eVariationOn_musclPiecewiseLinear_minmod_eq`,
   `eVariationOn_musclPiecewiseLinear_minmod_le`), interface reconstructions bridged to
   `genMusclRightMinus` / `genMusclLeftPlus`, and TV preservation.
3. **Smooth van Albada limiter**:
   transparent recalls of `vanAlbadaEps`, `vanAlbada`, and their regularity and Lipschitz bounds
   from `PaperLib.NumericalAnalysis.FiniteVolume.VanAlbadaLimiter`, plus global $C^n$ smoothness
   `contDiff_vanAlbadaEps`, interval enclosure `vanAlbadaEps_mem_uIcc`, `vanAlbadaSlope` on
   $\mathbb{Z}$, and `vanAlbadaSlopePeriodic` on `Fin N`.
4. **Sharp van Albada slope-ratio and slope-difference bounds**: interval enclosure $[(1 -
\sqrt{2})/2,
   (1 + \sqrt{2})/2]$, adjacent slope-difference bound $\sqrt{2}$ on $\mathbb{Z}$ and `Fin N`, and
   sharpness witnesses.

## Main declarations

- `Papers.arxiv_2304_00437`:
  - `minmod_eq_sign_formula`, `minmodTheta`, `minmodTheta_eq_sign_formula`, `minmodTheta_one`,
    `abs_minmodTheta_le`
  - `musclLinearPoly`, `cellAverageInt_musclLinearPoly`, `musclPiecewiseLinear`,
    `cellAverageInt_musclPiecewiseLinear`, `eVariationOn_musclPiecewiseLinear_cell`,
    `musclReconLeftState`, `musclReconRightState`, `minmodCellSlope`, `musclPiecewiseTV`,
    `musclPiecewiseTV_minmod_eq`, `musclPiecewiseTV_minmod_le`,
    `eVariationOn_musclPiecewiseLinear_univ`, `eVariationOn_musclPiecewiseLinear_minmod_eq`,
    `eVariationOn_musclPiecewiseLinear_minmod_le`
  - `vanAlbadaEps`, `contDiff_vanAlbadaEps`, `vanAlbadaEps_mem_uIcc`, `vanAlbada`,
    `hasDerivAt_vanAlbada_one`, `abs_deriv_vanAlbada_one_le`, `contDiff_vanAlbada_one`,
    `abs_vanAlbada_one_sub_le`, `abs_vanAlbada_sub_le`, `vanAlbadaSlope`, `vanAlbadaSlopePeriodic`
  - `abs_vanAlbada_sub_half_right_le`, `abs_vanAlbada_sub_half_left_le`,
    `vanAlbada_div_right_mem_Icc`, `vanAlbada_div_left_mem_Icc`, `abs_vanAlbada_le_right`,
    `abs_vanAlbada_le_left`, `abs_vanAlbada_sub_vanAlbada_le`, `abs_vanAlbadaSlope_sub_le`,
    `abs_vanAlbadaSlopePeriodic_sub_le`, `vanAlbada_one_add_sqrt_two`,
    `vanAlbada_one_sub_sqrt_two`, `vanAlbada_diff_sharp`

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis.FiniteVolume

/-! ### 1. Minmod and One-Parameter $\mathrm{minmod}_\theta$ Limiters -/

section MinmodTheta
/-- Sign-formula identity for `minmod`:
$\mathrm{minmod}(a, b) = \frac{\mathrm{sign}(a) + \mathrm{sign}(b)}{2} \min(|a|, |b|)$. -/
theorem minmod_eq_sign_formula (a b : ℝ) :
    minmod a b = (Real.sign a + Real.sign b) / 2 * min |a| |b| := by
  rw [minmod_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [ha, hb, Real.sign_of_neg ha, Real.sign_of_neg hb, abs_of_neg ha, abs_of_neg hb,
      not_lt.mpr ha.le]
    ring_nf; rw [min_neg_neg]; ring
  · simp
  · simp [ha, hb, Real.sign_of_neg ha, Real.sign_of_pos hb, not_lt.mpr ha.le, not_lt.mpr hb.le]
  · simp
  · simp
  · simp
  · simp [ha, hb, Real.sign_of_pos ha, Real.sign_of_neg hb, not_lt.mpr ha.le, not_lt.mpr hb.le]
  · simp
  · simp [ha, hb, Real.sign_of_pos ha, Real.sign_of_pos hb, abs_of_pos ha, abs_of_pos hb]

/-- One-parameter $\mathrm{minmod}_\theta$ limiter via `minmod3`. -/
noncomputable def minmodTheta (θ a b : ℝ) : ℝ :=
  minmod3 (θ * a) ((a + b) / 2) (θ * b)
theorem minmodTheta_def (θ a b : ℝ) :
    minmodTheta θ a b = minmod3 (θ * a) ((a + b) / 2) (θ * b) := rfl

/-- Sign-formula identity for `minmodTheta` matching `\label{eq:theta minmod}`. -/
theorem minmodTheta_eq_sign_formula {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    minmodTheta θ a b =
      (Real.sign a + Real.sign b) / 2 * min (min (θ * |a|) (|a + b| / 2)) (θ * |b|) := by
  rw [minmodTheta_def, minmod3_eq_ite]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hp : ¬ (0 < θ * a ∧ 0 < (a + b) / 2 ∧ 0 < θ * b) :=
      fun h ↦ lt_asymm (mul_neg_of_pos_of_neg hθ ha) h.1
    have hn : θ * a < 0 ∧ (a + b) / 2 < 0 ∧ θ * b < 0 :=
      ⟨mul_neg_of_pos_of_neg hθ ha, by linarith, mul_neg_of_pos_of_neg hθ hb⟩
    simp only [hp, ↓reduceIte, hn, and_self, Real.sign_of_neg ha, Real.sign_of_neg hb,
      abs_of_neg ha, abs_of_neg hb, abs_of_neg (add_neg ha hb)]
    rw [show (-1 + -1 : ℝ) / 2 = -1 by norm_num, neg_one_mul,
      show θ * -a = -(θ * a) by ring, show -(a + b) / 2 = -((a + b) / 2) by ring,
      show θ * -b = -(θ * b) by ring, min_neg_neg, min_neg_neg, neg_neg, max_assoc]
  · simp [mul_nonneg hθ.le (abs_nonneg a), show (0 : ℝ) ≤ |a| / 2 by positivity]
  · have hp : ¬ (0 < θ * a ∧ 0 < (a + b) / 2 ∧ 0 < θ * b) :=
      fun h ↦ lt_asymm (mul_neg_of_pos_of_neg hθ ha) h.1
    have hn : ¬ (θ * a < 0 ∧ (a + b) / 2 < 0 ∧ θ * b < 0) :=
      fun h ↦ lt_asymm (mul_pos hθ hb) h.2.2
    simp only [hp, hn, ↓reduceIte, Real.sign_of_neg ha, Real.sign_of_pos hb]; ring
  · simp [mul_nonneg hθ.le (abs_nonneg b), show (0 : ℝ) ≤ |b| / 2 by positivity]
  · simp
  · simp [mul_nonneg hθ.le (abs_nonneg b), show (0 : ℝ) ≤ |b| / 2 by positivity]
  · have hp : ¬ (0 < θ * a ∧ 0 < (a + b) / 2 ∧ 0 < θ * b) :=
      fun h ↦ lt_asymm (mul_neg_of_pos_of_neg hθ hb) h.2.2
    have hn : ¬ (θ * a < 0 ∧ (a + b) / 2 < 0 ∧ θ * b < 0) :=
      fun h ↦ lt_asymm (mul_pos hθ ha) h.1
    simp only [hp, hn, ↓reduceIte, Real.sign_of_pos ha, Real.sign_of_neg hb]; ring
  · simp [mul_nonneg hθ.le (abs_nonneg a), show (0 : ℝ) ≤ |a| / 2 by positivity]
  · have hp : 0 < θ * a ∧ 0 < (a + b) / 2 ∧ 0 < θ * b :=
      ⟨mul_pos hθ ha, by linarith, mul_pos hθ hb⟩
    simp only [hp, and_self, ↓reduceIte, Real.sign_of_pos ha, Real.sign_of_pos hb,
      abs_of_pos ha, abs_of_pos hb, abs_of_pos (add_pos ha hb)]
    rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, one_mul, min_assoc]
/-- Symmetry of `minmodTheta` in its two slope arguments. -/
theorem minmodTheta_comm (θ a b : ℝ) : minmodTheta θ a b = minmodTheta θ b a := by
  rw [minmodTheta_def, minmodTheta_def, add_comm, minmod3_comm_outer]
/-- Oddness of `minmodTheta`: $\mathrm{minmod}_\theta(-a, -b) = -\mathrm{minmod}_\theta(a, b)$. -/
theorem minmodTheta_neg (θ a b : ℝ) : minmodTheta θ (-a) (-b) = -minmodTheta θ a b := by
  rw [minmodTheta_def, minmodTheta_def, mul_neg, mul_neg,
    show (-a + -b) / 2 = -((a + b) / 2) by ring, minmod3_neg]
@[simp, grind =]
theorem minmodTheta_zero_left (θ b : ℝ) : minmodTheta θ 0 b = 0 := by simp [minmodTheta_def]
@[simp, grind =]
theorem minmodTheta_zero_right (θ a : ℝ) : minmodTheta θ a 0 = 0 := by simp [minmodTheta_def]
/-- Vanishing of `minmodTheta` whenever $a b \le 0$. -/
theorem minmodTheta_eq_zero_of_mul_nonpos (θ : ℝ) {a b : ℝ} (h : a * b ≤ 0) :
    minmodTheta θ a b = 0 := by
  rw [minmodTheta_def]
  exact minmod3_eq_zero_of_mul_nonpos_outer (by nlinarith [sq_nonneg θ])

/-- At $\theta = 1$, `minmodTheta 1 a b` recovers `minmod a b`. -/
theorem minmodTheta_one (a b : ℝ) : minmodTheta 1 a b = minmod a b := by
  rw [minmodTheta_def, one_mul, one_mul, minmod3_eq_ite, minmod_def]
  by_cases hp : 0 < a ∧ 0 < b
  · have hp3 : 0 < a ∧ 0 < (a + b) / 2 ∧ 0 < b := ⟨hp.1, by linarith, hp.2⟩
    simp only [hp, hp3, and_self, ↓reduceIte]
    rw [← min_assoc, min_comm a ((a + b) / 2), min_assoc]
    exact min_eq_right (by rcases le_total a b with h | h <;> simp [h] <;> linarith)
  · have hp3 : ¬ (0 < a ∧ 0 < (a + b) / 2 ∧ 0 < b) := fun h ↦ hp ⟨h.1, h.2.2⟩
    simp only [hp, hp3, ↓reduceIte]
    by_cases hn : a < 0 ∧ b < 0
    · have hn3 : a < 0 ∧ (a + b) / 2 < 0 ∧ b < 0 := ⟨hn.1, by linarith, hn.2⟩
      simp only [hn, hn3, and_self, ↓reduceIte]
      rw [← max_assoc, max_comm a ((a + b) / 2), max_assoc]
      exact max_eq_right (by rcases le_total a b with h | h <;> simp [h] <;> linarith)
    · have hn3 : ¬ (a < 0 ∧ (a + b) / 2 < 0 ∧ b < 0) := fun h ↦ hn ⟨h.1, h.2.2⟩
      simp only [hn, hn3, ↓reduceIte]
/-- Diagonal self-consistency of `minmodTheta` for $\theta \ge 1$. -/
theorem minmodTheta_self {θ : ℝ} (hθ : 1 ≤ θ) (a : ℝ) : minmodTheta θ a a = a := by
  rw [minmodTheta_def, show (a + a) / 2 = a by ring]
  exact minmod3_mul_self_of_one_le hθ a
/-- Magnitude bound for `minmodTheta` when $\theta \ge 0$. -/
theorem abs_minmodTheta_le {θ : ℝ} (hθ : 0 ≤ θ) (a b : ℝ) :
    |minmodTheta θ a b| ≤ min (min (θ * |a|) (|a + b| / 2)) (θ * |b|) := by
  rw [minmodTheta_def]
  have h := abs_minmod3_le (θ * a) ((a + b) / 2) (θ * b)
  rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_div, Nat.abs_ofNat, ← min_assoc] at h
  exact h
/-- Lower admissible bound $1 \le (1 + \sqrt{2}) / 2$ for `\label{eq:theta minmod}`. -/
theorem one_le_one_add_sqrt_two_div_two : (1 : ℝ) ≤ (1 + Real.sqrt 2) / 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  linarith
/-- Upper admissible bound $(1 + \sqrt{2}) / 2 \le 2$ for `\label{eq:theta minmod}`. -/
theorem one_add_sqrt_two_div_two_le_two : (1 + Real.sqrt 2) / 2 ≤ 2 := by
  have h2 : Real.sqrt 2 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith
end MinmodTheta

/-! ### 2. Piecewise-Linear MUSCL Reconstruction -/

section MUSCLReconstruction

/-- Cell-wise linear MUSCL interpolant $p_j(x) = u_j + \frac{u'_j}{\Delta x}(x - x_j)$. -/
noncomputable def musclLinearPoly (dx : ℝ) (u u' : ℤ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  u j + (u' j / dx) * (x - cellCenter dx j)
theorem musclLinearPoly_def (dx : ℝ) (u u' : ℤ → ℝ) (j : ℤ) (x : ℝ) :
    musclLinearPoly dx u u' j x = u j + (u' j / dx) * (x - cellCenter dx j) := rfl

/-- Exact cell-average conservation of the cell-wise linear MUSCL interpolant $p_j$. -/
theorem cellAverageInt_musclLinearPoly {dx : ℝ} (hdx : dx ≠ 0) (u u' : ℤ → ℝ) (j : ℤ) :
    cellAverageInt dx (musclLinearPoly dx u u' j) j = u j := by
  rw [cellAverageInt_def, smul_eq_mul]
  let F : ℝ → ℝ := fun x ↦ u j * x + (u' j / dx) * ((x - cellCenter dx j) ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.uIcc (cellLeftEdge dx j) (cellRightEdge dx j),
      HasDerivAt F (musclLinearPoly dx u u' j x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ u j * t) (u j) x := by
      simpa using (hasDerivAt_id x).const_mul (u j)
    have h2 : HasDerivAt (fun t ↦ (t - cellCenter dx j) ^ 2 / 2) (x - cellCenter dx j) x := by
      have hsub : HasDerivAt (fun t ↦ t - cellCenter dx j) 1 x := (hasDerivAt_id x).sub_const _
      simpa using (hsub.pow 2).div_const 2
    simpa [F, musclLinearPoly_def] using h1.fun_add (h2.const_mul (u' j / dx))
  have hcont : Continuous (musclLinearPoly dx u u' j) := by unfold musclLinearPoly; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]
  rw [cellLeftEdge_def, cellRightEdge_def, cellCenter_def]
  field_simp [hdx]; ring

/-- Global piecewise-linear MUSCL reconstruction
$u^{\Delta x}(x) = \sum_{j \in \mathbb{Z}} p_j(x)\,\mathbf{1}_{[x_{j-1/2}, x_{j+1/2})}(x)$. -/
noncomputable def musclPiecewiseLinear (dx : ℝ) (u u' : ℤ → ℝ) (x : ℝ) : ℝ :=
  musclLinearPoly dx u u' (cellIndex dx x) x
theorem musclPiecewiseLinear_def (dx : ℝ) (u u' : ℤ → ℝ) (x : ℝ) :
    musclPiecewiseLinear dx u u' x = musclLinearPoly dx u u' (cellIndex dx x) x := rfl

/-- Exact cell-average conservation of `musclPiecewiseLinear` on every cell $j \in \mathbb{Z}$. -/
theorem cellAverageInt_musclPiecewiseLinear {dx : ℝ} (hdx : 0 < dx) (u u' : ℤ → ℝ) (j : ℤ) :
    cellAverageInt dx (musclPiecewiseLinear dx u u') j = u j := by
  have hint :
      (∫ x in cellLeftEdge dx j..cellRightEdge dx j, musclPiecewiseLinear dx u u' x) =
        ∫ x in cellLeftEdge dx j..cellRightEdge dx j, musclLinearPoly dx u u' j x := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (cellLeftEdge_lt_cellRightEdge hdx j).le]
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (MeasureTheory.measure_singleton (cellRightEdge dx j))] with x hx hmem
    have hIco : x ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j) :=
      ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hx⟩
    rw [musclPiecewiseLinear_def,
      (eq_cellIndex_of_isCellIndex hdx ((isCellIndex_iff_mem_Ico dx x j).mpr hIco)).symm]
  rw [cellAverageInt_def, hint, ← cellAverageInt_def]
  exact cellAverageInt_musclLinearPoly hdx.ne' u u' j

/-- On each half-open cell $[x_{j - 1/2}, x_{j + 1/2})$, Mathlib's `eVariationOn` of
`musclPiecewiseLinear` equals `ENNReal.ofReal |u' j|`. -/
theorem eVariationOn_musclPiecewiseLinear_cell {dx : ℝ} (hdx : 0 < dx) (u u' : ℤ → ℝ) (j : ℤ) :
    eVariationOn (musclPiecewiseLinear dx u u')
      (Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) = ENNReal.ofReal |u' j| := by
  set a := cellLeftEdge dx j
  set b := cellRightEdge dx j
  set f : ℝ → ℝ := musclLinearPoly dx u u' j
  have hcongr : eVariationOn (musclPiecewiseLinear dx u u') (Set.Ico a b) =
      eVariationOn f (Set.Ico a b) := by
    refine eVariationOn.eq_of_eqOn fun x hx ↦ ?_
    rw [musclPiecewiseLinear_def,
      (eq_cellIndex_of_isCellIndex hdx ((isCellIndex_iff_mem_Ico dx x j).mpr hx)).symm]
  have hf_cont : Continuous f := by unfold f musclLinearPoly; fun_prop
  have hIco_Icc : eVariationOn f (Set.Ico a b) = eVariationOn f (Set.Icc a b) :=
    eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt hf_cont.continuousWithinAt
  have hfb_sub_fa : f b - f a = u' j := by
    dsimp only [f, a, b]
    rw [musclLinearPoly_def, musclLinearPoly_def, cellRightEdge_def, cellLeftEdge_def,
      cellCenter_def]
    field_simp [hdx.ne']; ring
  rw [hcongr, hIco_Icc]
  rcases le_total 0 (u' j) with hs | hs
  · have hmono : MonotoneOn f Set.univ := fun x _ y _ hxy ↦ by
      dsimp only [f]; rw [musclLinearPoly_def, musclLinearPoly_def]
      have hterm : 0 ≤ (u' j / dx) * (y - x) :=
        mul_nonneg (div_nonneg hs hdx.le) (sub_nonneg.mpr hxy)
      linarith
    have heq := hmono.eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b)
    rw [Set.univ_inter, hfb_sub_fa] at heq
    rw [abs_of_nonneg hs]; exact heq
  · have hneg_var : eVariationOn f (Set.Icc a b) = eVariationOn (fun x ↦ -f x) (Set.Icc a b) := by
      dsimp only [eVariationOn]
      congr 1 with p : 1; congr 1 with i : 1
      exact (edist_neg_neg _ _).symm
    have hmono : MonotoneOn (fun x ↦ -f x) Set.univ := fun x _ y _ hxy ↦ by
      dsimp only [f]; rw [musclLinearPoly_def, musclLinearPoly_def]
      have hterm : (u' j / dx) * (y - x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs hdx.le)
          (sub_nonneg.mpr hxy)
      linarith
    have heq := hmono.eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b)
    rw [Set.univ_inter] at heq
    rw [hneg_var, heq, abs_of_nonpos hs]
    congr 1; linarith [hfb_sub_fa]

/-- Left reconstructed interface state $u^-_{j + 1/2} = u_j + \frac{1}{2} u'_j$. -/
noncomputable def musclReconLeftState (u u' : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j + (1 / 2 : ℝ) * u' j
theorem musclReconLeftState_def (u u' : ℤ → ℝ) (j : ℤ) :
    musclReconLeftState u u' j = u j + (1 / 2 : ℝ) * u' j := rfl
/-- Right reconstructed interface state $u^+_{j + 1/2} = u_{j + 1} - \frac{1}{2} u'_{j + 1}$. -/
noncomputable def musclReconRightState (u u' : ℤ → ℝ) (j : ℤ) : ℝ :=
  u (j + 1) - (1 / 2 : ℝ) * u' (j + 1)
theorem musclReconRightState_def (u u' : ℤ → ℝ) (j : ℤ) :
    musclReconRightState u u' j = u (j + 1) - (1 / 2 : ℝ) * u' (j + 1) := rfl
/-- Evaluating $p_j$ at the right cell edge $x_{j + 1/2}$ yields $u^-_{j + 1/2}$. -/
theorem musclLinearPoly_cellRightEdge {dx : ℝ} (hdx : dx ≠ 0) (u u' : ℤ → ℝ) (j : ℤ) :
    musclLinearPoly dx u u' j (cellRightEdge dx j) = musclReconLeftState u u' j := by
  rw [musclLinearPoly_def, musclReconLeftState_def, cellRightEdge_def, cellCenter_def]
  field_simp [hdx]; ring
/-- Evaluating $p_{j + 1}$ at the interface $x_{j + 1/2}$ yields $u^+_{j + 1/2}$. -/
theorem musclLinearPoly_cellLeftEdge {dx : ℝ} (hdx : dx ≠ 0) (u u' : ℤ → ℝ) (j : ℤ) :
    musclLinearPoly dx u u' (j + 1) (cellRightEdge dx j) = musclReconRightState u u' j := by
  rw [musclLinearPoly_def, musclReconRightState_def, cellRightEdge_def, cellCenter_def,
    Int.cast_add, Int.cast_one]
  field_simp [hdx]; ring
/-- Left interface state $u^-_{j + 1/2}$ with $\mathrm{minmod}_\theta$ slopes equals
`genMusclRightMinus`. -/
theorem musclReconLeftState_minmodTheta_eq (θ : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclReconLeftState u (fun k ↦ minmodTheta θ (u k - u (k - 1)) (u (k + 1) - u k)) j =
      genMusclRightMinus θ (u (j - 1)) (u j) (u (j + 1)) := by
  rw [musclReconLeftState_def, minmodTheta_def, genMusclRightMinus_def]
  congr 3; ring
/-- Right interface state $u^+_{j + 1/2}$ with $\mathrm{minmod}_\theta$ slopes equals
`genMusclLeftPlus`. -/
theorem musclReconRightState_minmodTheta_eq (θ : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclReconRightState u (fun k ↦ minmodTheta θ (u k - u (k - 1)) (u (k + 1) - u k)) j =
      genMusclLeftPlus θ (u j) (u (j + 1)) (u (j + 1 + 1)) := by
  rw [musclReconRightState_def, minmodTheta_def, genMusclLeftPlus_def, add_sub_cancel_right]
  congr 3; ring

/-- Cell-wise minmod slope $u'_j = \mathrm{minmod}(u_j - u_{j - 1}, u_{j + 1} - u_j)$. -/
noncomputable def minmodCellSlope (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  minmod (u j - u (j - 1)) (u (j + 1) - u j)
theorem minmodCellSlope_def (u : ℤ → ℝ) (j : ℤ) :
    minmodCellSlope u j = minmod (u j - u (j - 1)) (u (j + 1) - u j) := rfl
/-- Total variation of a piecewise-linear MUSCL reconstruction over $j \in \mathbb{Z}$. -/
noncomputable def musclPiecewiseTV (u u' : ℤ → ℝ) : ℝ :=
  ∑' j : ℤ, (|u' j| + |musclReconRightState u u' j - musclReconLeftState u u' j|)
theorem musclPiecewiseTV_def (u u' : ℤ → ℝ) :
    musclPiecewiseTV u u' =
      ∑' j : ℤ, (|u' j| + |musclReconRightState u u' j - musclReconLeftState u u' j|) := rfl

private lemma abs_musclRecon_sub_minmod (u : ℤ → ℝ) (j : ℤ) :
    |musclReconRightState u (minmodCellSlope u) j - musclReconLeftState u (minmodCellSlope u) j| =
      |u (j + 1) - u j| - (1 / 2 : ℝ) * |minmodCellSlope u j| -
        (1 / 2 : ℝ) * |minmodCellSlope u (j + 1)| := by
  set d := u (j + 1) - u j
  set s0 := minmodCellSlope u j
  set s1 := minmodCellSlope u (j + 1)
  have hs0_eq : s0 = minmod d (u j - u (j - 1)) := by
    rw [show s0 = minmodCellSlope u j from rfl, minmodCellSlope_def, minmod_comm]
  have hs1_eq : s1 = minmod d (u (j + 1 + 1) - u (j + 1)) := by
    rw [show s1 = minmodCellSlope u (j + 1) from rfl, minmodCellSlope_def, add_sub_cancel_right]
  have hdiff : musclReconRightState u (minmodCellSlope u) j -
      musclReconLeftState u (minmodCellSlope u) j = d - (1 / 2 : ℝ) * s0 - (1 / 2 : ℝ) * s1 := by
    rw [musclReconRightState_def, musclReconLeftState_def]; ring
  rw [hdiff]
  rcases le_total 0 d with hd | hd
  · have hs0_nn : 0 ≤ s0 := hs0_eq ▸ minmod_nonneg_of_nonneg hd
    have hs0_le : s0 ≤ d := hs0_eq ▸ minmod_le_left_of_nonneg hd
    have hs1_nn : 0 ≤ s1 := hs1_eq ▸ minmod_nonneg_of_nonneg hd
    have hs1_le : s1 ≤ d := hs1_eq ▸ minmod_le_left_of_nonneg hd
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hd, abs_of_nonneg hs0_nn, abs_of_nonneg hs1_nn]
  · have hs0_np : s0 ≤ 0 := hs0_eq ▸ minmod_nonpos_of_nonpos hd
    have hs0_ge : d ≤ s0 := hs0_eq ▸ minmod_ge_left_of_nonpos hd
    have hs1_np : s1 ≤ 0 := hs1_eq ▸ minmod_nonpos_of_nonpos hd
    have hs1_ge : d ≤ s1 := hs1_eq ▸ minmod_ge_left_of_nonpos hd
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hd, abs_of_nonpos hs0_np, abs_of_nonpos hs1_np]
    ring

/-- Exact total-variation preservation of the minmod piecewise-linear MUSCL reconstruction. -/
theorem musclPiecewiseTV_minmod_eq {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    musclPiecewiseTV u (minmodCellSlope u) = discreteTotalVariation u := by
  have hΔ : Summable (fun j : ℤ ↦ |u (j + 1) - u j|) := hasBoundedDiscreteTV_iff.mp hu
  have hs : Summable (fun j : ℤ ↦ (1 / 2 : ℝ) * |minmodCellSlope u j|) := by
    refine (hΔ.mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
    exact mul_le_mul_of_nonneg_left (abs_minmod_le_right _ _) (by norm_num)
  have hs_shift : Summable (fun j : ℤ ↦ (1 / 2 : ℝ) * |minmodCellSlope u (j + 1)|) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs
  have hshift_eq : (∑' j : ℤ, (1 / 2 : ℝ) * |minmodCellSlope u (j + 1)|) =
      ∑' j : ℤ, (1 / 2 : ℝ) * |minmodCellSlope u j| :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun j ↦ (1 / 2 : ℝ) * |minmodCellSlope u j|)
  have hterm : ∀ j : ℤ,
      |minmodCellSlope u j| +
        |musclReconRightState u (minmodCellSlope u) j -
          musclReconLeftState u (minmodCellSlope u) j| =
      (|u (j + 1) - u j| + (1 / 2 : ℝ) * |minmodCellSlope u j|) -
        (1 / 2 : ℝ) * |minmodCellSlope u (j + 1)| := fun j ↦ by
    rw [abs_musclRecon_sub_minmod u j]; ring
  rw [musclPiecewiseTV_def, discreteTotalVariation_def]
  simp_rw [hterm]
  rw [(hΔ.add hs).tsum_sub hs_shift, hΔ.tsum_add hs, hshift_eq, add_sub_cancel_right]

/-- TVD bound for the minmod piecewise-linear MUSCL reconstruction. -/
theorem musclPiecewiseTV_minmod_le {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    musclPiecewiseTV u (minmodCellSlope u) ≤ discreteTotalVariation u :=
  (musclPiecewiseTV_minmod_eq hu).le

private lemma cellRightEdge_eq_cellLeftEdge_succ (dx : ℝ) (j : ℤ) :
    cellRightEdge dx j = cellLeftEdge dx (j + 1) := by
  rw [cellRightEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]; ring

private lemma cellLeftEdge_mono {dx : ℝ} (hdx : 0 < dx) {j k : ℤ} (hjk : j ≤ k) :
    cellLeftEdge dx j ≤ cellLeftEdge dx k := by
  rw [cellLeftEdge_def, cellLeftEdge_def]
  have hcast : (j : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hjk
  nlinarith

private lemma musclPiecewiseLinear_eq_poly_of_mem_Ico {dx : ℝ} (hdx : 0 < dx)
    (u u' : ℤ → ℝ) (j : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) :
    musclPiecewiseLinear dx u u' x = musclLinearPoly dx u u' j x := by
  rw [musclPiecewiseLinear_def,
    (eq_cellIndex_of_isCellIndex hdx ((isCellIndex_iff_mem_Ico dx x j).mpr hx)).symm]

private lemma musclPiecewiseLinear_cellRightEdge {dx : ℝ} (hdx : 0 < dx)
    (u u' : ℤ → ℝ) (j : ℤ) :
    musclPiecewiseLinear dx u u' (cellRightEdge dx j) = musclReconRightState u u' j := by
  have hmem : cellRightEdge dx j ∈
      Set.Ico (cellLeftEdge dx (j + 1)) (cellRightEdge dx (j + 1)) := by
    rw [cellRightEdge_eq_cellLeftEdge_succ dx j]
    exact ⟨le_rfl, cellLeftEdge_lt_cellRightEdge hdx (j + 1)⟩
  rw [musclPiecewiseLinear_eq_poly_of_mem_Ico hdx u u' (j + 1) hmem,
    musclLinearPoly_cellLeftEdge hdx.ne']

private lemma eVariationOn_musclPiecewiseLinear_Icc_cell {dx : ℝ} (hdx : 0 < dx)
    (u u' : ℤ → ℝ) (j : ℤ) :
    eVariationOn (musclPiecewiseLinear dx u u')
      (Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j)) =
      ENNReal.ofReal (|u' j| + |musclReconRightState u u' j - musclReconLeftState u u' j|) := by
  set a := cellLeftEdge dx j
  set b := cellRightEdge dx j
  set f : ℝ → ℝ := musclPiecewiseLinear dx u u'
  set p : ℝ → ℝ := musclLinearPoly dx u u' j
  have hab : a < b := cellLeftEdge_lt_cellRightEdge hdx j
  have hp_cont : Continuous p := by unfold p musclLinearPoly; fun_prop
  have hp_var : eVariationOn p (Set.Icc a b) = ENNReal.ofReal |u' j| := by
    rw [← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt hp_cont.continuousWithinAt]
    have hcongr : eVariationOn f (Set.Ico a b) = eVariationOn p (Set.Ico a b) :=
      eVariationOn.eq_of_eqOn fun x hx ↦ musclPiecewiseLinear_eq_poly_of_mem_Ico hdx u u' j hx
    rw [← hcongr]
    exact eVariationOn_musclPiecewiseLinear_cell hdx u u' j
  have hpb : p b = musclReconLeftState u u' j := musclLinearPoly_cellRightEdge hdx.ne' u u' j
  have hfb : f b = musclReconRightState u u' j := musclPiecewiseLinear_cellRightEdge hdx u u' j
  have hpba : p b - p a = u' j := by
    dsimp only [p, a, b]
    rw [musclLinearPoly_def, musclLinearPoly_def, cellRightEdge_def, cellLeftEdge_def,
      cellCenter_def]
    field_simp [hdx.ne']; ring
  have hed_jump : edist (f b) (p b) =
      ENNReal.ofReal |musclReconRightState u u' j - musclReconLeftState u u' j| := by
    rw [hfb, hpb, edist_dist, Real.dist_eq]
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine le_antisymm ?_ ?_
  · rw [eVariationOn]
    refine iSup_le fun ⟨n, ⟨t, ht_mono, ht_mem⟩⟩ ↦ ?_
    by_cases hall : ∀ i ≤ n, t i < b
    · have hIco : ∀ i ≤ n, t i ∈ Set.Ico a b := fun i hi ↦ ⟨(ht_mem i).1, hall i hi⟩
      have hle := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (ht_mono.monotoneOn _) hIco
      rw [eVariationOn_musclPiecewiseLinear_cell hdx u u' j] at hle
      exact hle.trans le_self_add
    · push Not at hall
      classical
      let m := Nat.find hall
      have hm_spec : m ≤ n ∧ b ≤ t m := Nat.find_spec hall
      have hm_lt : ∀ i < m, t i < b := fun i hi ↦
        not_le.mp fun hbi ↦ Nat.find_min hall hi ⟨le_trans hi.le hm_spec.1, hbi⟩
      have hm_eq : ∀ i, m ≤ i → t i = b := fun i hi ↦
        le_antisymm (ht_mem i).2 (hm_spec.2.trans (ht_mono hi))
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have hconst : ∀ i, t i = b := fun i ↦ hm_eq i (hm0 ▸ Nat.zero_le i)
        have hzero : (∑ i ∈ Finset.range n, edist (f (t (i + 1))) (f (t i))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hconst (i + 1), hconst i, edist_self]
        rw [hzero]
        exact zero_le
      · obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        rw [hmk] at hm_spec hm_lt hm_eq
        have hsum_eq : (∑ i ∈ Finset.range n, edist (f (t (i + 1))) (f (t i))) =
            ∑ i ∈ Finset.range (k + 1), edist (f (t (i + 1))) (f (t i)) := by
          refine (Finset.sum_subset (Finset.range_mono hm_spec.1) fun i _ hi ↦ ?_).symm
          have hge : k + 1 ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hi)
          rw [hm_eq (i + 1) (Nat.le_succ_of_le hge), hm_eq i hge, edist_self]
        rw [hsum_eq, Finset.sum_range_succ]
        have hfp : ∀ x ∈ Set.Ico a b, f x = p x := fun x hx ↦
          musclPiecewiseLinear_eq_poly_of_mem_Ico hdx u u' j hx
        have hhead : (∑ i ∈ Finset.range k, edist (f (t (i + 1))) (f (t i))) =
            ∑ i ∈ Finset.range k, edist (p (t (i + 1))) (p (t i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          have h1 : t i ∈ Set.Ico a b := ⟨(ht_mem i).1, hm_lt i (Nat.lt_succ_of_lt hik)⟩
          have h2 : t (i + 1) ∈ Set.Ico a b := ⟨(ht_mem (i + 1)).1, hm_lt (i + 1) (by omega)⟩
          rw [hfp _ h1, hfp _ h2]
        have htk : t k ∈ Set.Ico a b := ⟨(ht_mem k).1, hm_lt k (Nat.lt_succ_self k)⟩
        have htk1 : t (k + 1) = b := hm_eq (k + 1) le_rfl
        have hlast : edist (f (t (k + 1))) (f (t k)) ≤
            edist (f b) (p b) + edist (p (t (k + 1))) (p (t k)) := by
          rw [htk1, hfp _ htk]
          exact edist_triangle (f b) (p b) (p (t k))
        calc (∑ i ∈ Finset.range k, edist (f (t (i + 1))) (f (t i))) +
              edist (f (t (k + 1))) (f (t k))
            ≤ (∑ i ∈ Finset.range k, edist (p (t (i + 1))) (p (t i))) +
              (edist (f b) (p b) + edist (p (t (k + 1))) (p (t k))) := by
                rw [hhead]; gcongr
          _ = (∑ i ∈ Finset.range (k + 1), edist (p (t (i + 1))) (p (t i))) +
              edist (f b) (p b) := by
                rw [Finset.sum_range_succ]; ac_rfl
          _ ≤ eVariationOn p (Set.Icc a b) + edist (f b) (p b) := by
                gcongr
                exact eVariationOn.sum_le ht_mono ht_mem
          _ = ENNReal.ofReal |u' j| +
              ENNReal.ofReal |musclReconRightState u u' j - musclReconLeftState u u' j| := by
                rw [hp_var, hed_jump]
  · let x : ℕ → ℝ := fun n ↦ b - dx / ((n : ℝ) + 2)
    have hba : b - a = dx := by
      dsimp only [a, b]; rw [cellRightEdge_def, cellLeftEdge_def]; ring
    have hle_seq : ∀ n : ℕ, edist (p (x n)) (p a) + edist (f b) (p (x n)) ≤
        eVariationOn f (Set.Icc a b) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hstep_pos : 0 < dx / ((n : ℝ) + 2) := div_pos hdx hpos
      have hstep_lt : dx / ((n : ℝ) + 2) < dx := (div_lt_iff₀ hpos).mpr (by nlinarith)
      have hax : a < x n := by dsimp only [x]; linarith
      have hxb : x n < b := by dsimp only [x]; linarith
      let t : ℕ → ℝ := fun i ↦ if i = 0 then a else if i = 1 then x n else b
      have ht_mono : Monotone t := fun i k hik ↦ by
        rcases i with _ | _ | i <;> rcases k with _ | _ | k
        · exact le_rfl
        · exact hax.le
        · exact hab.le
        · omega
        · exact le_rfl
        · exact hxb.le
        · omega
        · omega
        · exact le_rfl
      have ht_mem : ∀ i, t i ∈ Set.Icc a b := fun i ↦ by
        rcases i with _ | _ | i
        · exact ⟨le_rfl, hab.le⟩
        · exact ⟨hax.le, hxb.le⟩
        · exact ⟨hab.le, le_rfl⟩
      have hsum := eVariationOn.sum_le (f := f) (n := 2) ht_mono ht_mem
      have ha_Ico : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
      have hx_Ico : x n ∈ Set.Ico a b := ⟨hax.le, hxb⟩
      have hfa : f a = p a := musclPiecewiseLinear_eq_poly_of_mem_Ico hdx u u' j ha_Ico
      have hfx : f (x n) = p (x n) := musclPiecewiseLinear_eq_poly_of_mem_Ico hdx u u' j hx_Ico
      simpa [t, Finset.sum_range_succ, hfa, hfx] using hsum
    have hx_tend : Filter.Tendsto x Filter.atTop (nhds b) := by
      have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ dx / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa [x] using tendsto_const_nhds.sub hdiv
    have hp_tend : Filter.Tendsto (fun n : ℕ ↦ p (x n)) Filter.atTop (nhds (p b)) :=
      (hp_cont.tendsto b).comp hx_tend
    have hsum_tend : Filter.Tendsto
        (fun n : ℕ ↦ edist (p (x n)) (p a) + edist (f b) (p (x n))) Filter.atTop
        (nhds (edist (p b) (p a) + edist (f b) (p b))) :=
      (hp_tend.edist tendsto_const_nhds).add (tendsto_const_nhds.edist hp_tend)
    have hlim := le_of_tendsto hsum_tend (Filter.Eventually.of_forall hle_seq)
    have hed_p : edist (p b) (p a) = ENNReal.ofReal |u' j| := by
      rw [edist_dist, Real.dist_eq, hpba]
    rwa [hed_p, hed_jump] at hlim

private lemma eVariationOn_musclPiecewiseLinear_Icc_range {dx : ℝ} (hdx : 0 < dx)
    (u u' : ℤ → ℝ) (M : ℤ) (k : ℕ) :
    eVariationOn (musclPiecewiseLinear dx u u')
      (Set.Icc (cellLeftEdge dx M) (cellLeftEdge dx (M + k))) =
      ∑ i ∈ Finset.range k,
        ENNReal.ofReal (|u' (M + i)| +
          |musclReconRightState u u' (M + i) - musclReconLeftState u u' (M + i)|) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty, Set.Icc_self]
    exact eVariationOn.subsingleton _ Set.subsingleton_singleton
  | succ k ih =>
    have h1 : cellLeftEdge dx M ≤ cellLeftEdge dx (M + k) :=
      cellLeftEdge_mono hdx (by omega)
    have h2 : cellLeftEdge dx (M + k) ≤ cellLeftEdge dx (M + (k + 1 : ℕ)) :=
      cellLeftEdge_mono hdx (by omega)
    have hadd := eVariationOn.Icc_add_Icc (musclPiecewiseLinear dx u u') (s := Set.univ)
      h1 h2 (Set.mem_univ _)
    simp only [Set.univ_inter] at hadd
    rw [← hadd, ih, Finset.sum_range_succ]
    congr 1
    have hedge : cellLeftEdge dx (M + (k + 1 : ℕ)) = cellRightEdge dx (M + k) := by
      rw [cellRightEdge_eq_cellLeftEdge_succ]
      congr 1; omega
    rw [hedge]
    exact eVariationOn_musclPiecewiseLinear_Icc_cell hdx u u' (M + k)

/-- Global total variation (`eVariationOn` on `Set.univ`) of `musclPiecewiseLinear` equals
`ENNReal.ofReal (musclPiecewiseTV u u')` whenever the cell-variation series is summable. -/
theorem eVariationOn_musclPiecewiseLinear_univ {dx : ℝ} (hdx : 0 < dx) (u u' : ℤ → ℝ)
    (hsum : Summable (fun j : ℤ ↦
      |u' j| + |musclReconRightState u u' j - musclReconLeftState u u' j|)) :
    eVariationOn (musclPiecewiseLinear dx u u') Set.univ =
      ENNReal.ofReal (musclPiecewiseTV u u') := by
  let g : ℤ → ℝ := fun j ↦
    |u' j| + |musclReconRightState u u' j - musclReconLeftState u u' j|
  have hofReal : ENNReal.ofReal (musclPiecewiseTV u u') = ∑' j : ℤ, ENNReal.ofReal (g j) := by
    rw [musclPiecewiseTV_def]
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum
  rw [hofReal]
  refine le_antisymm ?_ ?_
  · rw [eVariationOn]
    refine iSup_le fun ⟨n, ⟨t, ht_mono, _⟩⟩ ↦ ?_
    let M : ℤ := cellIndex dx (t 0)
    let N : ℤ := cellIndex dx (t n) + 1
    have hM_le_t0 : cellLeftEdge dx M ≤ t 0 :=
      ((isCellIndex_iff_mem_Ico dx (t 0) M).mp (isCellIndex_cellIndex hdx (t 0))).1
    have htn_lt_N : t n < cellLeftEdge dx N := by
      have hlt := ((isCellIndex_iff_mem_Ico dx (t n) (cellIndex dx (t n))).mp
        (isCellIndex_cellIndex hdx (t n))).2
      rwa [cellRightEdge_eq_cellLeftEdge_succ] at hlt
    have hMN : M ≤ N := by
      by_contra hlt
      push Not at hlt
      have hge := cellLeftEdge_mono hdx hlt.le
      linarith [ht_mono (Nat.zero_le n)]
    let k : ℕ := (N - M).toNat
    have hMk : M + k = N := by dsimp only [k]; omega
    have ht_Icc : ∀ i ≤ n, t i ∈ Set.Icc (cellLeftEdge dx M) (cellLeftEdge dx (M + k)) :=
      fun i hi ↦ ⟨hM_le_t0.trans (ht_mono (Nat.zero_le i)),
        (ht_mono hi).trans (hMk.symm ▸ htn_lt_N.le)⟩
    calc (∑ i ∈ Finset.range n,
            edist (musclPiecewiseLinear dx u u' (t (i + 1)))
              (musclPiecewiseLinear dx u u' (t i)))
        ≤ eVariationOn (musclPiecewiseLinear dx u u')
            (Set.Icc (cellLeftEdge dx M) (cellLeftEdge dx (M + k))) :=
          eVariationOn.sum_le_of_monotoneOn_Iic (ht_mono.monotoneOn _) ht_Icc
      _ = ∑ i ∈ Finset.range k, ENNReal.ofReal (g (M + i)) :=
          eVariationOn_musclPiecewiseLinear_Icc_range hdx u u' M k
      _ = ∑ j ∈ (Finset.range k).map
            ⟨fun i : ℕ ↦ M + (i : ℤ), fun i₁ i₂ h ↦ by dsimp only at h; omega⟩,
            ENNReal.ofReal (g j) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑' j : ℤ, ENNReal.ofReal (g j) := sum_le_tsum _
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · let M : ℤ := s.min' hs
      let N : ℤ := s.max' hs
      have hMN : M ≤ N := Finset.min'_le s N (Finset.max'_mem s hs)
      let k : ℕ := (N - M + 1).toNat
      let f_emb : ℕ ↪ ℤ := ⟨fun i : ℕ ↦ M + (i : ℤ), fun i₁ i₂ h ↦ by dsimp only at h; omega⟩
      have hsub : s ⊆ (Finset.range k).map f_emb := fun j hj ↦ by
        rw [Finset.mem_map]
        have hMj : M ≤ j := Finset.min'_le s j hj
        have hjN : j ≤ N := Finset.le_max' s j hj
        refine ⟨(j - M).toNat, Finset.mem_range.mpr (by dsimp only [k]; omega), ?_⟩
        change M + ((j - M).toNat : ℤ) = j; omega
      calc (∑ j ∈ s, ENNReal.ofReal (g j))
          ≤ ∑ j ∈ (Finset.range k).map f_emb, ENNReal.ofReal (g j) :=
            Finset.sum_le_sum_of_subset hsub
        _ = ∑ i ∈ Finset.range k, ENNReal.ofReal (g (M + i)) := by
            rw [Finset.sum_map]; rfl
        _ = eVariationOn (musclPiecewiseLinear dx u u')
              (Set.Icc (cellLeftEdge dx M) (cellLeftEdge dx (M + k))) :=
            (eVariationOn_musclPiecewiseLinear_Icc_range hdx u u' M k).symm
        _ ≤ eVariationOn (musclPiecewiseLinear dx u u') Set.univ :=
            eVariationOn.mono _ (Set.subset_univ _)

/-- Exact global `eVariationOn` preservation for the minmod piecewise-linear MUSCL
reconstruction. -/
theorem eVariationOn_musclPiecewiseLinear_minmod_eq {dx : ℝ} (hdx : 0 < dx)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    eVariationOn (musclPiecewiseLinear dx u (minmodCellSlope u)) Set.univ =
      ENNReal.ofReal (discreteTotalVariation u) := by
  have hΔ : Summable (fun j : ℤ ↦ |u (j + 1) - u j|) := hasBoundedDiscreteTV_iff.mp hu
  have hs : Summable (fun j : ℤ ↦ (1 / 2 : ℝ) * |minmodCellSlope u j|) := by
    refine (hΔ.mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
    exact mul_le_mul_of_nonneg_left (abs_minmod_le_right _ _) (by norm_num)
  have hs_shift : Summable (fun j : ℤ ↦ (1 / 2 : ℝ) * |minmodCellSlope u (j + 1)|) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs
  have hsum : Summable (fun j : ℤ ↦
      |minmodCellSlope u j| +
        |musclReconRightState u (minmodCellSlope u) j -
          musclReconLeftState u (minmodCellSlope u) j|) := by
    have hfun : (fun j : ℤ ↦ |minmodCellSlope u j| +
        |musclReconRightState u (minmodCellSlope u) j -
          musclReconLeftState u (minmodCellSlope u) j|) =
        fun j : ℤ ↦ (|u (j + 1) - u j| + (1 / 2 : ℝ) * |minmodCellSlope u j|) -
          (1 / 2 : ℝ) * |minmodCellSlope u (j + 1)| := by
      funext j; rw [abs_musclRecon_sub_minmod u j]; ring
    rw [hfun]
    exact (hΔ.add hs).sub hs_shift
  rw [eVariationOn_musclPiecewiseLinear_univ hdx u (minmodCellSlope u) hsum,
    musclPiecewiseTV_minmod_eq hu]

/-- Global `eVariationOn` TVD bound for the minmod piecewise-linear MUSCL reconstruction. -/
theorem eVariationOn_musclPiecewiseLinear_minmod_le {dx : ℝ} (hdx : 0 < dx)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    eVariationOn (musclPiecewiseLinear dx u (minmodCellSlope u)) Set.univ ≤
      ENNReal.ofReal (discreteTotalVariation u) :=
  (eVariationOn_musclPiecewiseLinear_minmod_eq hdx hu).le

end MUSCLReconstruction

/-! ### 3. Smooth van Albada Limiter -/

section VanAlbada

/-- Regularized smooth van Albada limiter recalled from
`NumericalAnalysis.FiniteVolume.vanAlbadaEps`. -/
noncomputable abbrev vanAlbadaEps (ε a b : ℝ) : ℝ :=
  NumericalAnalysis.FiniteVolume.vanAlbadaEps ε a b

theorem vanAlbadaEps_def (ε a b : ℝ) :
    vanAlbadaEps ε a b =
      ((a ^ 2 + ε ^ 2) * b + (b ^ 2 + ε ^ 2) * a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) :=
  NumericalAnalysis.FiniteVolume.vanAlbadaEps_def ε a b

/-- Central-difference factorization of `vanAlbadaEps`. -/
theorem vanAlbadaEps_eq_central_factor (ε a b : ℝ) :
    vanAlbadaEps ε a b =
      ((a + b) / 2) * (1 - (a - b) ^ 2 / (a ^ 2 + b ^ 2 + 2 * ε ^ 2)) := by
  refine (NumericalAnalysis.FiniteVolume.vanAlbadaEps_eq_central_factor ε a b).trans ?_
  by_cases h : a ^ 2 + b ^ 2 + 2 * ε ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg ε]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg ε]
    simp [ha, hb]
  · congr 1; field_simp [h]; ring

/-- Symmetry of `vanAlbadaEps`. -/
theorem vanAlbadaEps_comm (ε a b : ℝ) : vanAlbadaEps ε a b = vanAlbadaEps ε b a :=
  NumericalAnalysis.FiniteVolume.vanAlbadaEps_comm ε a b
/-- Oddness of `vanAlbadaEps`. -/
theorem vanAlbadaEps_neg (ε a b : ℝ) : vanAlbadaEps ε (-a) (-b) = -vanAlbadaEps ε a b :=
  NumericalAnalysis.FiniteVolume.vanAlbadaEps_neg ε a b
/-- Diagonal consistency of `vanAlbadaEps`. -/
theorem vanAlbadaEps_self (ε a : ℝ) : vanAlbadaEps ε a a = a :=
  NumericalAnalysis.FiniteVolume.vanAlbadaEps_self ε a
/-- Evaluation of `vanAlbadaEps` at $\varepsilon = 0$. -/
theorem vanAlbadaEps_zero_eps (a b : ℝ) :
    vanAlbadaEps 0 a b = (a ^ 2 * b + a * b ^ 2) / (a ^ 2 + b ^ 2) :=
  (NumericalAnalysis.FiniteVolume.vanAlbadaEps_zero_eps a b).trans
    (NumericalAnalysis.FiniteVolume.vanAlbada_def a b)

/-- Global smoothness ($C^n$ for all $n \in \mathbb{N} \cup \{\infty, \omega\}$) of the regularized
van Albada limiter $(a, b) \mapsto \psi_{\mathrm{vA}}^\varepsilon(a, b)$ whenever
$\varepsilon \neq 0$. -/
theorem contDiff_vanAlbadaEps {ε : ℝ} (hε : ε ≠ 0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ vanAlbadaEps ε p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ vanAlbadaEps ε p.1 p.2) =
      fun p ↦ ((p.1 ^ 2 + ε ^ 2) * p.2 + (p.2 ^ 2 + ε ^ 2) * p.1) /
        (p.1 ^ 2 + p.2 ^ 2 + 2 * ε ^ 2) := by
    funext p; exact vanAlbadaEps_def ε p.1 p.2
  rw [hfun]
  have hnum : ContDiff ℝ n
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + ε ^ 2) * p.2 + (p.2 ^ 2 + ε ^ 2) * p.1) :=
    (((contDiff_fst.pow 2).add contDiff_const).mul contDiff_snd).add
      (((contDiff_snd.pow 2).add contDiff_const).mul contDiff_fst)
  have hden : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 + 2 * ε ^ 2) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).add contDiff_const
  exact hnum.div hden fun p ↦ by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Convex-combination enclosure of `vanAlbadaEps`:
$\min(a, b) \le \psi_{\mathrm{vA}}^\varepsilon(a, b) \le \max(a, b)$ for all
$\varepsilon, a, b \in \mathbb{R}$. -/
theorem vanAlbadaEps_mem_uIcc (ε a b : ℝ) :
    min a b ≤ vanAlbadaEps ε a b ∧ vanAlbadaEps ε a b ≤ max a b := by
  by_cases hden : a ^ 2 + b ^ 2 + 2 * ε ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg ε]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg ε]
    simp [vanAlbadaEps_def, ha, hb]
  · have hden_pos : 0 < a ^ 2 + b ^ 2 + 2 * ε ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    have hsub_a : vanAlbadaEps ε a b - a =
        (a ^ 2 + ε ^ 2) * (b - a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) := by
      rw [vanAlbadaEps_def, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]; ring
    have hsub_b : b - vanAlbadaEps ε a b =
        (b ^ 2 + ε ^ 2) * (b - a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) := by
      rw [vanAlbadaEps_def, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]; ring
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      have h1 : 0 ≤ (a ^ 2 + ε ^ 2) * (b - a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) :=
        div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) hden_pos.le
      have h2 : 0 ≤ (b ^ 2 + ε ^ 2) * (b - a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) :=
        div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) hden_pos.le
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hba, max_eq_left hba]
      have h1 : (a ^ 2 + ε ^ 2) * (b - a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hba)) hden_pos.le
      have h2 : (b ^ 2 + ε ^ 2) * (b - a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hba)) hden_pos.le
      exact ⟨by linarith, by linarith⟩

/-- Simplified ($\varepsilon = 0$) smooth van Albada limiter recalled from
`NumericalAnalysis.FiniteVolume.vanAlbada`. -/
noncomputable abbrev vanAlbada (a b : ℝ) : ℝ :=
  NumericalAnalysis.FiniteVolume.vanAlbada a b

theorem vanAlbada_def (a b : ℝ) :
    vanAlbada a b = (a ^ 2 * b + a * b ^ 2) / (a ^ 2 + b ^ 2) :=
  NumericalAnalysis.FiniteVolume.vanAlbada_def a b
/-- Identification of `vanAlbada` with `vanAlbadaEps 0`. -/
theorem vanAlbada_eq_vanAlbadaEps_zero (a b : ℝ) : vanAlbada a b = vanAlbadaEps 0 a b :=
  NumericalAnalysis.FiniteVolume.vanAlbada_eq_vanAlbadaEps_zero a b
/-- Central-difference factorization of `vanAlbada`. -/
theorem vanAlbada_eq_central_factor (a b : ℝ) :
    vanAlbada a b = ((a + b) / 2) * (1 - (a - b) ^ 2 / (a ^ 2 + b ^ 2)) := by
  refine (NumericalAnalysis.FiniteVolume.vanAlbada_eq_central_factor a b).trans ?_
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb]
  · congr 1; field_simp [h]; ring
/-- Symmetry of `vanAlbada`. -/
theorem vanAlbada_comm (a b : ℝ) : vanAlbada a b = vanAlbada b a :=
  NumericalAnalysis.FiniteVolume.vanAlbada_comm a b
/-- Oddness of `vanAlbada`. -/
theorem vanAlbada_neg (a b : ℝ) : vanAlbada (-a) (-b) = -vanAlbada a b :=
  NumericalAnalysis.FiniteVolume.vanAlbada_neg a b
@[grind =] theorem vanAlbada_zero_left (b : ℝ) : vanAlbada 0 b = 0 :=
  NumericalAnalysis.FiniteVolume.vanAlbada_zero_left b
@[grind =] theorem vanAlbada_zero_right (a : ℝ) : vanAlbada a 0 = 0 :=
  NumericalAnalysis.FiniteVolume.vanAlbada_zero_right a
@[grind =] theorem vanAlbada_self (a : ℝ) : vanAlbada a a = a :=
  NumericalAnalysis.FiniteVolume.vanAlbada_self a
/-- Homogeneity of `vanAlbada` under scalar multiplication. -/
theorem vanAlbada_mul (c a b : ℝ) : vanAlbada (c * a) (c * b) = c * vanAlbada a b :=
  NumericalAnalysis.FiniteVolume.vanAlbada_mul c a b
/-- Homogeneity of `vanAlbada` under scalar division. -/
theorem vanAlbada_div (c a b : ℝ) : vanAlbada (a / c) (b / c) = vanAlbada a b / c :=
  NumericalAnalysis.FiniteVolume.vanAlbada_div a b c
/-- Single-variable ratio form $\psi_{\mathrm{vA}}(1, r) = (r^2 + r) / (r^2 + 1)$. -/
theorem vanAlbada_one_left (r : ℝ) : vanAlbada 1 r = (r ^ 2 + r) / (r ^ 2 + 1) :=
  NumericalAnalysis.FiniteVolume.vanAlbada_one_left r
/-- Single-variable ratio form $\psi_{\mathrm{vA}}(r, 1) = (r^2 + r) / (r^2 + 1)$. -/
theorem vanAlbada_one_right (r : ℝ) : vanAlbada r 1 = (r ^ 2 + r) / (r ^ 2 + 1) :=
  NumericalAnalysis.FiniteVolume.vanAlbada_one_right r

/-- Exact derivative of $r \mapsto \psi_{\mathrm{vA}}(1, r)$. -/
theorem hasDerivAt_vanAlbada_one (r : ℝ) :
    HasDerivAt (fun t ↦ vanAlbada 1 t) ((-r ^ 2 + 2 * r + 1) / (r ^ 2 + 1) ^ 2) r :=
  (NumericalAnalysis.FiniteVolume.hasDerivAt_vanAlbada_one r).congr_deriv (by ring)

private lemma vanAlbada_lip_le_sqrt_two : (5 + 3 * Real.sqrt 3) / 8 ≤ Real.sqrt 2 := by
  have hsq : ((5 + 3 * Real.sqrt 3) / 8) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt zero_le_two, div_pow]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_le : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)

/-- Global $\sqrt{2}$ derivative bound for $r \mapsto \psi_{\mathrm{vA}}(1, r)$. -/
theorem abs_deriv_vanAlbada_one_le (r : ℝ) :
    |(-r ^ 2 + 2 * r + 1) / (r ^ 2 + 1) ^ 2| ≤ Real.sqrt 2 := by
  have h1 : |(-r ^ 2 + 2 * r + 1) / (r ^ 2 + 1) ^ 2| ≤ (5 + 3 * Real.sqrt 3) / 8 := by
    simpa [show -r ^ 2 + 2 * r + 1 = 1 + 2 * r - r ^ 2 by ring] using
      NumericalAnalysis.FiniteVolume.abs_deriv_vanAlbada_one_le r
  exact h1.trans vanAlbada_lip_le_sqrt_two

/-- Smoothness ($C^n$ for all $n \in \mathbb{N} \cup \{\infty, \omega\}$) of
$r \mapsto \psi_{\mathrm{vA}}(1, r)$. -/
theorem contDiff_vanAlbada_one (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun r : ℝ ↦ vanAlbada 1 r) :=
  NumericalAnalysis.FiniteVolume.contDiff_vanAlbada_one

/-- Global $\sqrt{2}$-Lipschitz bound for $r \mapsto \psi_{\mathrm{vA}}(1, r)$. -/
theorem abs_vanAlbada_one_sub_le (r s : ℝ) :
    |vanAlbada 1 r - vanAlbada 1 s| ≤ Real.sqrt 2 * |r - s| :=
  (NumericalAnalysis.FiniteVolume.abs_vanAlbada_one_sub_le r s).trans
    (mul_le_mul_of_nonneg_right vanAlbada_lip_le_sqrt_two (abs_nonneg _))

private lemma abs_vanAlbada_sub_left_le (a₁ a₂ b : ℝ) :
    |vanAlbada a₁ b - vanAlbada a₂ b| ≤ Real.sqrt 2 * |a₁ - a₂| := by
  by_cases hb : b = 0
  · subst hb; simp
  · have h1 : vanAlbada a₁ b = b * vanAlbada 1 (a₁ / b) := by
      rw [← vanAlbada_mul, mul_one, mul_div_cancel₀ _ hb, vanAlbada_comm]
    have h2 : vanAlbada a₂ b = b * vanAlbada 1 (a₂ / b) := by
      rw [← vanAlbada_mul, mul_one, mul_div_cancel₀ _ hb, vanAlbada_comm]
    rw [h1, h2, ← mul_sub, abs_mul]
    calc |b| * |vanAlbada 1 (a₁ / b) - vanAlbada 1 (a₂ / b)|
        ≤ |b| * (Real.sqrt 2 * |a₁ / b - a₂ / b|) :=
          mul_le_mul_of_nonneg_left (abs_vanAlbada_one_sub_le (a₁ / b) (a₂ / b)) (abs_nonneg b)
      _ = Real.sqrt 2 * (|b| * (|a₁ - a₂| / |b|)) := by rw [← sub_div, abs_div]; ring
      _ = Real.sqrt 2 * |a₁ - a₂| := by rw [mul_div_cancel₀ _ (abs_ne_zero.mpr hb)]

/-- Global $\sqrt{2}$-Lipschitz bound for two-variable `vanAlbada` in the $\ell^1$ metric. -/
theorem abs_vanAlbada_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |vanAlbada a₁ b₁ - vanAlbada a₂ b₂| ≤ Real.sqrt 2 * (|a₁ - a₂| + |b₁ - b₂|) := by
  calc |vanAlbada a₁ b₁ - vanAlbada a₂ b₂|
      = |(vanAlbada a₁ b₁ - vanAlbada a₂ b₁) + (vanAlbada a₂ b₁ - vanAlbada a₂ b₂)| := by ring_nf
    _ ≤ |vanAlbada a₁ b₁ - vanAlbada a₂ b₁| + |vanAlbada a₂ b₁ - vanAlbada a₂ b₂| :=
        abs_add_le _ _
    _ = |vanAlbada a₁ b₁ - vanAlbada a₂ b₁| + |vanAlbada b₁ a₂ - vanAlbada b₂ a₂| := by
        rw [vanAlbada_comm a₂ b₁, vanAlbada_comm a₂ b₂]
    _ ≤ Real.sqrt 2 * |a₁ - a₂| + Real.sqrt 2 * |b₁ - b₂| :=
        add_le_add (abs_vanAlbada_sub_left_le a₁ a₂ b₁) (abs_vanAlbada_sub_left_le b₁ b₂ a₂)
    _ = Real.sqrt 2 * (|a₁ - a₂| + |b₁ - b₂|) := by ring

/-- Cell-wise van Albada slope on $\mathbb{Z}$. -/
noncomputable def vanAlbadaSlope (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  vanAlbada (u j - u (j - 1)) (u (j + 1) - u j)
theorem vanAlbadaSlope_def (u : ℤ → ℝ) (j : ℤ) :
    vanAlbadaSlope u j = vanAlbada (u j - u (j - 1)) (u (j + 1) - u j) := rfl
@[simp] theorem vanAlbadaSlope_const (c : ℝ) (j : ℤ) : vanAlbadaSlope (fun _ ↦ c) j = 0 := by
  simp [vanAlbadaSlope_def]

/-- Periodic cell-wise van Albada slope on `Fin N`. -/
noncomputable def vanAlbadaSlopePeriodic {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  vanAlbada (u j - u (NumericalAnalysis.periodicPrev j))
    (u (NumericalAnalysis.periodicNext j) - u j)
theorem vanAlbadaSlopePeriodic_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    vanAlbadaSlopePeriodic u j =
      vanAlbada (u j - u (NumericalAnalysis.periodicPrev j))
        (u (NumericalAnalysis.periodicNext j) - u j) := rfl
@[simp] theorem vanAlbadaSlopePeriodic_const {N : ℕ} [NeZero N] (c : ℝ) (j : Fin N) :
    vanAlbadaSlopePeriodic (fun _ ↦ c) j = 0 := by
  simp [vanAlbadaSlopePeriodic_def]

end VanAlbada

/-! ### 4. Sharp van Albada Slope-Ratio and Slope-Difference Estimates -/

section VanAlbadaEstimates

/-- Centered bound against the right argument:
$|\psi_{\mathrm{vA}}(a, b) - b / 2| \le \frac{\sqrt{2}}{2} |b|$. -/
theorem abs_vanAlbada_sub_half_right_le (a b : ℝ) :
    |vanAlbada a b - b / 2| ≤ (Real.sqrt 2 / 2) * |b| :=
  NumericalAnalysis.FiniteVolume.abs_vanAlbada_sub_half_right_le a b
/-- Centered bound against the left argument:
$|\psi_{\mathrm{vA}}(a, b) - a / 2| \le \frac{\sqrt{2}}{2} |a|$. -/
theorem abs_vanAlbada_sub_half_left_le (a b : ℝ) :
    |vanAlbada a b - a / 2| ≤ (Real.sqrt 2 / 2) * |a| :=
  NumericalAnalysis.FiniteVolume.abs_vanAlbada_sub_half_left_le a b
/-- Sharp interval bound for the right slope ratio ($b \ne 0$). -/
theorem vanAlbada_div_right_mem_Icc {a b : ℝ} (hb : b ≠ 0) :
    (1 - Real.sqrt 2) / 2 ≤ vanAlbada a b / b ∧ vanAlbada a b / b ≤ (1 + Real.sqrt 2) / 2 := by
  have h : |vanAlbada a b / b - 1 / 2| ≤ Real.sqrt 2 / 2 := by
    rw [show vanAlbada a b / b - 1 / 2 = (vanAlbada a b - b / 2) / b by field_simp [hb],
      abs_div, div_le_iff₀ (abs_pos.mpr hb)]
    exact abs_vanAlbada_sub_half_right_le a b
  have h' := abs_le.mp h
  exact ⟨by linarith, by linarith⟩
/-- Sharp interval bound for the left slope ratio ($a \ne 0$). -/
theorem vanAlbada_div_left_mem_Icc {a b : ℝ} (ha : a ≠ 0) :
    (1 - Real.sqrt 2) / 2 ≤ vanAlbada a b / a ∧ vanAlbada a b / a ≤ (1 + Real.sqrt 2) / 2 := by
  have h : |vanAlbada a b / a - 1 / 2| ≤ Real.sqrt 2 / 2 := by
    rw [show vanAlbada a b / a - 1 / 2 = (vanAlbada a b - a / 2) / a by field_simp [ha],
      abs_div, div_le_iff₀ (abs_pos.mpr ha)]
    exact abs_vanAlbada_sub_half_left_le a b
  have h' := abs_le.mp h
  exact ⟨by linarith, by linarith⟩
/-- Absolute slope bound against the right argument. -/
theorem abs_vanAlbada_le_right (a b : ℝ) :
    |vanAlbada a b| ≤ ((1 + Real.sqrt 2) / 2) * |b| :=
  NumericalAnalysis.FiniteVolume.abs_vanAlbada_le_right a b
/-- Absolute slope bound against the left argument. -/
theorem abs_vanAlbada_le_left (a b : ℝ) :
    |vanAlbada a b| ≤ ((1 + Real.sqrt 2) / 2) * |a| :=
  NumericalAnalysis.FiniteVolume.abs_vanAlbada_le_left a b

/-- Sharp bound $|\psi_{\mathrm{vA}}(b, c) - \psi_{\mathrm{vA}}(a, b)| \le \sqrt{2}\,|b|$. -/
theorem abs_vanAlbada_sub_vanAlbada_le (a b c : ℝ) :
    |vanAlbada b c - vanAlbada a b| ≤ Real.sqrt 2 * |b| := by
  calc |vanAlbada b c - vanAlbada a b|
      = |(vanAlbada b c - b / 2) - (vanAlbada a b - b / 2)| := by ring_nf
    _ ≤ |vanAlbada b c - b / 2| + |vanAlbada a b - b / 2| := abs_sub _ _
    _ ≤ (Real.sqrt 2 / 2) * |b| + (Real.sqrt 2 / 2) * |b| :=
        add_le_add (abs_vanAlbada_sub_half_left_le b c) (abs_vanAlbada_sub_half_right_le a b)
    _ = Real.sqrt 2 * |b| := by ring

/-- Forward slope-ratio bound for `vanAlbadaSlope u j`. -/
theorem vanAlbadaSlope_div_forward_mem_Icc (u : ℤ → ℝ) (j : ℤ) (h : u (j + 1) - u j ≠ 0) :
    (1 - Real.sqrt 2) / 2 ≤ vanAlbadaSlope u j / (u (j + 1) - u j) ∧
      vanAlbadaSlope u j / (u (j + 1) - u j) ≤ (1 + Real.sqrt 2) / 2 :=
  vanAlbada_div_right_mem_Icc h
/-- Backward slope-ratio bound for `vanAlbadaSlope u j`. -/
theorem vanAlbadaSlope_div_backward_mem_Icc (u : ℤ → ℝ) (j : ℤ) (h : u j - u (j - 1) ≠ 0) :
    (1 - Real.sqrt 2) / 2 ≤ vanAlbadaSlope u j / (u j - u (j - 1)) ∧
      vanAlbadaSlope u j / (u j - u (j - 1)) ≤ (1 + Real.sqrt 2) / 2 :=
  vanAlbada_div_left_mem_Icc h
/-- Adjacent slope-difference bound on $\mathbb{Z}$. -/
theorem abs_vanAlbadaSlope_sub_le (u : ℤ → ℝ) (j : ℤ) :
    |vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j| ≤ Real.sqrt 2 * |u (j + 1) - u j| := by
  rw [vanAlbadaSlope_def, vanAlbadaSlope_def, add_sub_cancel_right]
  exact abs_vanAlbada_sub_vanAlbada_le (u j - u (j - 1)) (u (j + 1) - u j)
    (u (j + 1 + 1) - u (j + 1))
/-- Ratio form of the adjacent slope-difference bound on $\mathbb{Z}$. -/
theorem abs_vanAlbadaSlope_sub_div_le (u : ℤ → ℝ) (j : ℤ) (h : u (j + 1) - u j ≠ 0) :
    |vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j| / |u (j + 1) - u j| ≤ Real.sqrt 2 :=
  (div_le_iff₀ (abs_pos.mpr h)).mpr (abs_vanAlbadaSlope_sub_le u j)
/-- Adjacent slope-difference bound on periodic grids `Fin N`. -/
theorem abs_vanAlbadaSlopePeriodic_sub_le {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    |vanAlbadaSlopePeriodic u (NumericalAnalysis.periodicNext j) -
        vanAlbadaSlopePeriodic u j| ≤
      Real.sqrt 2 * |u (NumericalAnalysis.periodicNext j) - u j| := by
  rw [vanAlbadaSlopePeriodic_def, vanAlbadaSlopePeriodic_def,
    NumericalAnalysis.periodicPrev_periodicNext]
  exact abs_vanAlbada_sub_vanAlbada_le (u j - u (NumericalAnalysis.periodicPrev j))
    (u (NumericalAnalysis.periodicNext j) - u j)
    (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
      u (NumericalAnalysis.periodicNext j))

/-- Upper sharpness witness: $\psi_{\mathrm{vA}}(1 + \sqrt{2}, 1) = (1 + \sqrt{2}) / 2$. -/
theorem vanAlbada_one_add_sqrt_two :
    vanAlbada (1 + Real.sqrt 2) 1 = (1 + Real.sqrt 2) / 2 :=
  (NumericalAnalysis.FiniteVolume.vanAlbada_comm _ _).trans
    NumericalAnalysis.FiniteVolume.vanAlbada_one_add_sqrt_two
/-- Lower sharpness witness: $\psi_{\mathrm{vA}}(1 - \sqrt{2}, 1) = (1 - \sqrt{2}) / 2$. -/
theorem vanAlbada_one_sub_sqrt_two :
    vanAlbada (1 - Real.sqrt 2) 1 = (1 - Real.sqrt 2) / 2 :=
  (NumericalAnalysis.FiniteVolume.vanAlbada_comm _ _).trans
    NumericalAnalysis.FiniteVolume.vanAlbada_one_sub_sqrt_two
/-- Adjacent-difference sharpness witness:
$|\psi_{\mathrm{vA}}(1, 1 + \sqrt{2}) - \psi_{\mathrm{vA}}(1 - \sqrt{2}, 1)| = \sqrt{2}$. -/
theorem vanAlbada_diff_sharp :
    |vanAlbada 1 (1 + Real.sqrt 2) - vanAlbada (1 - Real.sqrt 2) 1| = Real.sqrt 2 := by
  have h1 : vanAlbada 1 (1 + Real.sqrt 2) = (1 + Real.sqrt 2) / 2 :=
    NumericalAnalysis.FiniteVolume.vanAlbada_one_add_sqrt_two
  rw [h1, vanAlbada_one_sub_sqrt_two]
  have hsub : (1 + Real.sqrt 2) / 2 - (1 - Real.sqrt 2) / 2 = Real.sqrt 2 := by ring
  rw [hsub, abs_of_nonneg (Real.sqrt_nonneg 2)]

end VanAlbadaEstimates

end Papers.arxiv_2304_00437
