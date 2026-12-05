module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs

import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Problem 3a (Sobolev Trace & PDE Operators): Strip CLMs and Impedance Traces (`2309.13617`)

Formalizes the continuous linear PDE, horizontal Cauchy trace, lateral Robin trace, and upper-graph
impedance trace operators (`negLapStripCLM`, `horizTraceValCLM`, `horizTraceDerivYCLM`,
`lateralRobinCLM`, `impedanceGraphL2`, `impedanceGraphLinU`) on `StripSobolev` (`s > 3`), together
with reusable `C²` extension derivative/multiplier helpers for Section 3 of Kaltenbacher and
Rundell (`arXiv:2309.13617v1`).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. `C²` Extension Calculus & `L²` Multiplier Helpers -/

private lemma intervalIoo_finiteMeasure {a b : ℝ} : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma norm_toLp_const_Ioo {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C) :
    ‖(memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).toLp (fun _ ↦ C)‖ =
      √(b - a) * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := intervalIoo_finiteMeasure
  have hne0 : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
    Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg hC, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  ring

private lemma norm_toLp_le_sqrt_mul_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t ∈ Ioo a b, |f t| ≤ C) :
    ‖hf.toLp f‖ ≤ √(b - a) * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := intervalIoo_finiteMeasure
  calc ‖hf.toLp f‖ ≤ ‖(memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).toLp _‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hf.coeFn_toLp,
          (memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t ht hc ht_mem
        rw [ht, hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
        exact hle t ht_mem
    _ = √(b - a) * C := norm_toLp_const_Ioo hab hC

private lemma memLp_continuousOn_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) :=
  hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Uniform `C²` Sobolev embedding constant for `FractionalSobolev.c2Ext` on `Plane2` (`s > 3`).
-/
def c2ExtSobolevConst {s : ℝ} (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] : ℝ :=
  Classical.choose (FractionalSobolev.exists_c2Ext_sup_bounds
    (E := Plane2) (plane2_finrank_div_two_lt_sub_two hs))

/-- Positivity of `c2ExtSobolevConst`. -/
theorem c2ExtSobolevConst_pos {s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] : 0 < c2ExtSobolevConst hs :=
  (Classical.choose_spec (FractionalSobolev.exists_c2Ext_sup_bounds
    (E := Plane2) (plane2_finrank_div_two_lt_sub_two hs))).1

/-- Pointwise sup-norm bounds on `c2Ext`, its first derivative, and its second derivative (`s > 3`).
-/
theorem c2Ext_bounds {s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (Ω : Set Plane2) (u : TauCeti.RealFracSobolevOn Plane2 s Ω) (p v w : Plane2) :
    |FractionalSobolev.c2Ext Ω u p| ≤ c2ExtSobolevConst hs * ‖u‖ ∧
      |fderiv ℝ (FractionalSobolev.c2Ext Ω u) p v| ≤ c2ExtSobolevConst hs * ‖v‖ * ‖u‖ ∧
      |fderiv ℝ (fun y ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) y v) p w| ≤
        c2ExtSobolevConst hs * ‖v‖ * ‖w‖ * ‖u‖ :=
  (Classical.choose_spec (FractionalSobolev.exists_c2Ext_sup_bounds
    (E := Plane2) (plane2_finrank_div_two_lt_sub_two hs))).2 Ω u p v w

/-- Decomposition `pt2 x y = x • e1Plane + y • e2Plane` in `Plane2`. -/
theorem pt2_eq_add_smul (x y : ℝ) : pt2 x y = x • e1Plane + y • e2Plane := by
  rw [e1Plane_def, e2Plane_def]; ext i; fin_cases i <;> simp [pt2_def]

/-- Identity `pt2 (p 0) (p 1) = p` on `Plane2`. -/
theorem pt2_self (p : Plane2) : pt2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp [pt2_zero, pt2_one]

/-- Continuity of `x ↦ pt2 x y₀` on `ℝ`. -/
theorem continuous_pt2_left (y₀ : ℝ) : Continuous (fun x : ℝ ↦ pt2 x y₀) :=
  ((continuous_id.smul continuous_const).add continuous_const).congr fun x ↦
    (pt2_eq_add_smul x y₀).symm

/-- Continuity of `y ↦ pt2 x₀ y` on `ℝ`. -/
theorem continuous_pt2_right (x₀ : ℝ) : Continuous (fun y : ℝ ↦ pt2 x₀ y) :=
  (continuous_const.add (continuous_id.smul continuous_const)).congr fun y ↦
    (pt2_eq_add_smul x₀ y).symm

private lemma hasDerivAt_pt2_left (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ pt2 t y) e1Plane x :=
  (((hasDerivAt_id x).smul_const e1Plane).add_const (y • e2Plane)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ pt2_eq_add_smul t y) |>.congr_deriv (one_smul ℝ e1Plane)

private lemma hasDerivAt_pt2_right (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ pt2 x t) e2Plane y :=
  (((hasDerivAt_id y).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ pt2_eq_add_smul x t) |>.congr_deriv (one_smul ℝ e2Plane)

/-- Additivity of `fderiv ℝ (c2Ext Ω ·)` on `RealFracSobolevOn`. -/
theorem c2Ext_fderiv_add {s : ℝ} (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (Ω : Set Plane2) (u v : TauCeti.RealFracSobolevOn Plane2 s Ω) (p w : Plane2) :
    fderiv ℝ (FractionalSobolev.c2Ext Ω (u + v)) p w =
      fderiv ℝ (FractionalSobolev.c2Ext Ω u) p w +
        fderiv ℝ (FractionalSobolev.c2Ext Ω v) p w := by
  have hcd_u := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) Ω u
  have hcd_v := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) Ω v
  rw [FractionalSobolev.c2Ext_add, fderiv_add ((hcd_u.differentiable (by norm_num)) p)
    ((hcd_v.differentiable (by norm_num)) p), add_apply]

/-- Scalar homogeneity of `fderiv ℝ (c2Ext Ω ·)` on `RealFracSobolevOn`. -/
theorem c2Ext_fderiv_smul {s : ℝ} (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (Ω : Set Plane2) (c : ℝ) (u : TauCeti.RealFracSobolevOn Plane2 s Ω) (p w : Plane2) :
    fderiv ℝ (FractionalSobolev.c2Ext Ω (c • u)) p w =
      c * fderiv ℝ (FractionalSobolev.c2Ext Ω u) p w := by
  have hcd_u := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) Ω u
  rw [FractionalSobolev.c2Ext_smul, fderiv_const_smul ((hcd_u.differentiable (by norm_num)) p),
    smul_apply, smul_eq_mul]

/-- Additivity of second Fréchet derivatives of `c2Ext Ω ·` on `RealFracSobolevOn`. -/
theorem c2Ext_fderiv2_add {s : ℝ} (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (Ω : Set Plane2) (u v : TauCeti.RealFracSobolevOn Plane2 s Ω) (p w₁ w₂ : Plane2) :
    fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω (u + v)) q w₁) p w₂ =
      fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) q w₁) p w₂ +
        fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω v) q w₁) p w₂ := by
  have h1 : ∀ z : TauCeti.RealFracSobolevOn Plane2 s Ω,
      ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω z) q w₁) p := fun z ↦
    (((FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) Ω z).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const).contDiffAt
  have heq : (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω (u + v)) q w₁) =
      (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) q w₁) +
        (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω v) q w₁) :=
    funext fun q ↦ c2Ext_fderiv_add hs Ω u v q w₁
  rw [heq, fderiv_add ((h1 u).differentiableAt one_ne_zero) ((h1 v).differentiableAt one_ne_zero),
    add_apply]

/-- Scalar homogeneity of second Fréchet derivatives of `c2Ext Ω ·`. -/
theorem c2Ext_fderiv2_smul {s : ℝ} (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (Ω : Set Plane2) (c : ℝ) (u : TauCeti.RealFracSobolevOn Plane2 s Ω) (p w₁ w₂ : Plane2) :
    fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω (c • u)) q w₁) p w₂ =
      c * fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) q w₁) p w₂ := by
  have h1u : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) q w₁) p :=
    (((FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) Ω u).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const).contDiffAt
  have heq : (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω (c • u)) q w₁) =
      c • fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) q w₁ :=
    funext fun q ↦ c2Ext_fderiv_smul hs Ω c u q w₁
  rw [heq, fderiv_const_smul (h1u.differentiableAt one_ne_zero), smul_apply, smul_eq_mul]

/-- Continuity of directional first Fréchet derivative of `c2Ext`. -/
theorem c2Ext_fderiv_continuous {s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (Ω : Set Plane2) (u : TauCeti.RealFracSobolevOn Plane2 s Ω) (w : Plane2) :
    Continuous (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) q w) :=
  (((FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) Ω u).continuous_fderiv
    (by norm_num)).clm_apply continuous_const)

/-- Continuity of directional second Fréchet derivative of `c2Ext`. -/
theorem c2Ext_fderiv2_continuous {s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (Ω : Set Plane2) (u : TauCeti.RealFracSobolevOn Plane2 s Ω) (w₁ w₂ : Plane2) :
    Continuous (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext Ω u) q w₁) p w₂) :=
  (((((FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) Ω u).fderiv_right
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    contDiff_const).continuous_fderiv one_ne_zero)).clm_apply continuous_const

/-- `L²` norm bound for multiplication of an `IntervalL2` function by a bounded function `g`. -/
theorem norm_toLp_mul_le {L : ℝ} {g : ℝ → ℝ} (w : IntervalL2 L)
    (hgw : MemLp (fun x ↦ g x * w x) 2 (volume.restrict (Ioo 0 L)))
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo 0 L, |g x| ≤ M) :
    ‖hgw.toLp (fun x ↦ g x * w x)‖ ≤ M * ‖w‖ := by
  have h1 := Lp.norm_le_add_of_ae_norm_le (f := hgw.toLp _) (g := w)
    (h := (0 : IntervalL2 L)) hM zero_le_one (by
      filter_upwards [hgw.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)),
        ae_restrict_mem measurableSet_Ioo] with x hx hz hx_mem
      rw [hx, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hle x hx_mem) (abs_nonneg _))
  simpa only [norm_zero, mul_zero, add_zero] using h1

private lemma norm_toLp_le_sqrt_strip_bound {L l_lo l_hi : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    {f : Plane2 → ℝ} (hf : MemLp f 2 (volume.restrict (stripRect L l_lo l_hi))) {C : ℝ}
    (_hC : 0 ≤ C) (hle : ∀ p ∈ stripRect L l_lo l_hi, |f p| ≤ C) :
    ‖hf.toLp f‖ ≤ √(L * (l_hi - l_lo)) * C := by
  have : IsFiniteMeasure (volume.restrict (stripRect L l_lo l_hi)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L l_lo l_hi).ne
  have hvol : volume (stripRect L l_lo l_hi) = ENNReal.ofReal (L * (l_hi - l_lo)) := by
    have heq : WithLp.ofLp ⁻¹' {v : Fin 2 → ℝ | v 0 ∈ Ioo 0 L ∧ v 1 ∈ Ioo l_lo l_hi} =
        stripRect L l_lo l_hi := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, mem_stripRect_iff]
    have hmeas : MeasurableSet {v : Fin 2 → ℝ | v 0 ∈ Ioo 0 L ∧ v 1 ∈ Ioo l_lo l_hi} :=
      (measurableSet_Ioo.preimage (continuous_apply 0).measurable).inter
        (measurableSet_Ioo.preimage (continuous_apply 1).measurable)
    have hmp := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet
    rw [heq] at hmp
    rw [hmp, show {v : Fin 2 → ℝ | v 0 ∈ Ioo 0 L ∧ v 1 ∈ Ioo l_lo l_hi} =
        Set.pi univ (fun i : Fin 2 ↦ if i = 0 then Ioo 0 L else Ioo l_lo l_hi) by
      ext v; simp [Fin.forall_fin_two], volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ioo, ENNReal.ofReal_mul hL.le]
  have h1 := hf.norm_toLp_le_measureReal_rpow_mul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (volume_stripRect_lt_top L l_lo l_hi).ne (M := C) (by
      rw [ae_restrict_iff' (measurableSet_stripRect L l_lo l_hi)]
      exact Eventually.of_forall fun p hp ↦ (Real.norm_eq_abs _).trans_le (hle p hp))
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (mul_pos hL (sub_pos.mpr hl)).le,
    ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at h1
  exact h1

/-- Represent `partialX` of `toProdFun (c2Ext ... u)` via `fderiv ℝ ... e1Plane`. -/
theorem partialX_toProd_c2Ext_eq_fderiv {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (hs : 3 < s)
    (u : StripSobolev L l_lo l_hi s) (x y : ℝ) :
    partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x, y) =
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x y) e1Plane := by
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L l_lo l_hi) u
  have hd : HasDerivAt (fun t ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 t y))
      (fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x y) e1Plane) x :=
    (hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pt2_left x y)
  rw [partialX_def]; simpa only [toProdFun_apply] using hd.deriv

/-- Represent `partialY` of `toProdFun (c2Ext ... u)` via `fderiv ℝ ... e2Plane`. -/
theorem partialY_toProd_c2Ext_eq_fderiv {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (hs : 3 < s)
    (u : StripSobolev L l_lo l_hi s) (x y : ℝ) :
    partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x, y) =
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x y) e2Plane := by
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L l_lo l_hi) u
  have hd : HasDerivAt (fun t ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x t))
      (fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x y) e2Plane) y :=
    (hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_pt2_right x y)
  rw [partialY_def]; simpa only [toProdFun_apply] using hd.deriv

/-- Represent `partialXX` of `toProdFun (c2Ext ... u)` via iterated `fderiv` along `e1Plane`. -/
theorem partialXX_toProd_c2Ext_eq_fderiv2 {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (hs : 3 < s)
    (u : StripSobolev L l_lo l_hi s) (x y : ℝ) :
    partialXX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x, y) =
      fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e1Plane)
        (pt2 x y) e1Plane := by
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L l_lo l_hi) u
  have h1 : ContDiff ℝ 1
      (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e1Plane) :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hd : HasDerivAt
      (fun t ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t y) e1Plane)
      (fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e1Plane)
        (pt2 x y) e1Plane) x :=
    (h1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pt2_left x y)
  rw [partialXX_def]; simp_rw [partialX_toProd_c2Ext_eq_fderiv hs]; exact hd.deriv

/-- Represent `partialXY` of `toProdFun (c2Ext ... u)` via iterated `fderiv`. -/
theorem partialXY_toProd_c2Ext_eq_fderiv2 {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (hs : 3 < s)
    (u : StripSobolev L l_lo l_hi s) (x y : ℝ) :
    partialXY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x, y) =
      fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane)
        (pt2 x y) e1Plane := by
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L l_lo l_hi) u
  have h1 : ContDiff ℝ 1
      (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane) :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hd : HasDerivAt
      (fun t ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t y) e2Plane)
      (fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane)
        (pt2 x y) e1Plane) x :=
    (h1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pt2_left x y)
  rw [partialXY_def]; simp_rw [partialY_toProd_c2Ext_eq_fderiv hs]; exact hd.deriv

/-- Represent `partialYY` of `toProdFun (c2Ext ... u)` via iterated `fderiv` along `e2Plane`. -/
theorem partialYY_toProd_c2Ext_eq_fderiv2 {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (hs : 3 < s)
    (u : StripSobolev L l_lo l_hi s) (x y : ℝ) :
    partialYY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x, y) =
      fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane)
        (pt2 x y) e2Plane := by
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L l_lo l_hi) u
  have h1 : ContDiff ℝ 1
      (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane) :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hd : HasDerivAt
      (fun t ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x t) e2Plane)
      (fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane)
        (pt2 x y) e2Plane) y :=
    (h1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_pt2_right x y)
  rw [partialYY_def]; simp_rw [partialY_toProd_c2Ext_eq_fderiv hs]; exact hd.deriv

/-! ### 2. Interior PDE, Bottom Cauchy Trace, Lateral Robin Trace, and Graph Impedance -/

private lemma negLap_fn_memLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) :
    MemLp (fun p : Plane2 ↦
        -planarLaplacian (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (p 0, p 1))
      2 (volume.restrict (stripRect L l_lo l_hi)) := by
  have : IsFiniteMeasure (volume.restrict (stripRect L l_lo l_hi)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L l_lo l_hi).ne
  have hcont : Continuous (fun p : Plane2 ↦
      -planarLaplacian (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
        (p 0, p 1)) := by
    have heq : (fun p : Plane2 ↦
        -planarLaplacian (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
          (p 0, p 1)) =
        fun p : Plane2 ↦ -(fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e1Plane) p e1Plane +
          fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane)
            p e2Plane) := by
      ext p; rw [planarLaplacian_def, partialXX_toProd_c2Ext_eq_fderiv2 hs,
        partialYY_toProd_c2Ext_eq_fderiv2 hs, pt2_self]
    rw [heq]; exact ((c2Ext_fderiv2_continuous hs _ u e1Plane e1Plane).add
      (c2Ext_fderiv2_continuous hs _ u e2Plane e2Plane)).neg
  refine MemLp.of_bound hcont.aestronglyMeasurable (2 * c2ExtSobolevConst hs * ‖u‖)
    (Eventually.of_forall fun p ↦ ?_)
  have hxx := (c2Ext_bounds hs (stripRect L l_lo l_hi) u p e1Plane e1Plane).2.2
  have hyy := (c2Ext_bounds hs (stripRect L l_lo l_hi) u p e2Plane e2Plane).2.2
  simp only [norm_e1Plane, norm_e2Plane, mul_one] at hxx hyy
  rw [Real.norm_eq_abs, abs_neg, planarLaplacian_def, partialXX_toProd_c2Ext_eq_fderiv2 hs,
    partialYY_toProd_c2Ext_eq_fderiv2 hs, pt2_self]
  exact (abs_add_le _ _).trans (by linarith)

/-- Continuous linear negative Laplacian `-Δ u ∈ L²((0, L) × (l_lo, l_hi))` on
`StripSobolev L l_lo l_hi s` (`3 < s`). -/
def negLapStripCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripSobolev L l_lo l_hi s →L[ℝ] StripL2 L l_lo l_hi :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (negLap_fn_memLp hs u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(negLap_fn_memLp hs (u + v)).coeFn_toLp,
          Lp.coeFn_add ((negLap_fn_memLp hs u).toLp _) ((negLap_fn_memLp hs v).toLp _),
          (negLap_fn_memLp hs u).coeFn_toLp, (negLap_fn_memLp hs v).coeFn_toLp] with p h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [planarLaplacian_def, partialXX_toProd_c2Ext_eq_fderiv2 hs,
          partialYY_toProd_c2Ext_eq_fderiv2 hs, pt2_self, c2Ext_fderiv2_add hs]; ring
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(negLap_fn_memLp hs (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((negLap_fn_memLp hs u).toLp _),
          (negLap_fn_memLp hs u).coeFn_toLp] with p h1 h2 h3
        dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp only [planarLaplacian_def, partialXX_toProd_c2Ext_eq_fderiv2 hs,
          partialYY_toProd_c2Ext_eq_fderiv2 hs, pt2_self, c2Ext_fderiv2_smul hs]; ring }
    (√(L * (l_hi - l_lo)) * (2 * c2ExtSobolevConst hs))
    (fun u ↦ by
      have hC_pos := c2ExtSobolevConst_pos hs
      change ‖(negLap_fn_memLp hs u).toLp _‖ ≤
        √(L * (l_hi - l_lo)) * (2 * c2ExtSobolevConst hs) * ‖u‖
      simpa only [mul_assoc] using norm_toLp_le_sqrt_strip_bound hL hl (negLap_fn_memLp hs u)
        (by positivity : 0 ≤ 2 * c2ExtSobolevConst hs * ‖u‖) fun p _ ↦ by
          have hxx := (c2Ext_bounds hs (stripRect L l_lo l_hi) u p e1Plane e1Plane).2.2
          have hyy := (c2Ext_bounds hs (stripRect L l_lo l_hi) u p e2Plane e2Plane).2.2
          simp only [norm_e1Plane, norm_e2Plane, mul_one] at hxx hyy
          rw [abs_neg, planarLaplacian_def, partialXX_toProd_c2Ext_eq_fderiv2 hs,
            partialYY_toProd_c2Ext_eq_fderiv2 hs, pt2_self]
          exact (abs_add_le _ _).trans (by linarith))

/-- A.e. representative of `negLapStripCLM`. -/
theorem negLapStripCLM_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) :
    (negLapStripCLM hL hl hs u : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L l_lo l_hi)]
      fun p ↦ -planarLaplacian (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
        (p 0, p 1) :=
  (negLap_fn_memLp hs u).coeFn_toLp

private lemma horizTraceVal_memLp {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (y₀ : ℝ) (u : StripSobolev L l_lo l_hi s) :
    MemLp (fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y₀))
      2 (volume.restrict (Ioo 0 L)) :=
  memLp_continuousOn_Ioo
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_left y₀)).continuousOn

/-- Continuous linear horizontal trace `u(·, y₀) ∈ L²(0, L)` on `StripSobolev L l_lo l_hi s`. -/
def horizTraceValCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s) (y₀ : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripSobolev L l_lo l_hi s →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (horizTraceVal_memLp y₀ u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(horizTraceVal_memLp y₀ (u + v)).coeFn_toLp,
          Lp.coeFn_add ((horizTraceVal_memLp y₀ u).toLp _) ((horizTraceVal_memLp y₀ v).toLp _),
          (horizTraceVal_memLp y₀ u).coeFn_toLp,
          (horizTraceVal_memLp y₀ v).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; simp [FractionalSobolev.c2Ext_add]
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(horizTraceVal_memLp y₀ (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((horizTraceVal_memLp y₀ u).toLp _),
          (horizTraceVal_memLp y₀ u).coeFn_toLp] with x h1 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; simp [FractionalSobolev.c2Ext_smul] }
    (√L * c2ExtSobolevConst hs)
    (fun u ↦ by
      have hC_pos := c2ExtSobolevConst_pos hs
      change ‖(horizTraceVal_memLp y₀ u).toLp _‖ ≤ √L * c2ExtSobolevConst hs * ‖u‖
      simpa only [sub_zero, mul_assoc] using norm_toLp_le_sqrt_mul_bound hL
        (horizTraceVal_memLp y₀ u) (by positivity : 0 ≤ c2ExtSobolevConst hs * ‖u‖)
        fun x _ ↦ (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x y₀) e1Plane e1Plane).1)

/-- A.e. representative of `horizTraceValCLM`. -/
theorem horizTraceValCLM_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s) (y₀ : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) :
    (horizTraceValCLM hL hs y₀ u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y₀) :=
  (horizTraceVal_memLp y₀ u).coeFn_toLp

private lemma horizTraceDerivY_memLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (y₀ : ℝ) (u : StripSobolev L l_lo l_hi s) :
    MemLp (fun x ↦ partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x, y₀))
      2 (volume.restrict (Ioo 0 L)) := by
  simp_rw [partialY_toProd_c2Ext_eq_fderiv hs]
  exact memLp_continuousOn_Ioo
    ((c2Ext_fderiv_continuous hs _ u e2Plane).comp (continuous_pt2_left y₀)).continuousOn

/-- Continuous linear vertical derivative trace `u_y(·, y₀) ∈ L²(0, L)`. -/
def horizTraceDerivYCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s) (y₀ : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripSobolev L l_lo l_hi s →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (horizTraceDerivY_memLp hs y₀ u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(horizTraceDerivY_memLp hs y₀ (u + v)).coeFn_toLp,
          Lp.coeFn_add ((horizTraceDerivY_memLp hs y₀ u).toLp _)
            ((horizTraceDerivY_memLp hs y₀ v).toLp _),
          (horizTraceDerivY_memLp hs y₀ u).coeFn_toLp,
          (horizTraceDerivY_memLp hs y₀ v).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [partialY_toProd_c2Ext_eq_fderiv hs, c2Ext_fderiv_add hs]
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(horizTraceDerivY_memLp hs y₀ (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((horizTraceDerivY_memLp hs y₀ u).toLp _),
          (horizTraceDerivY_memLp hs y₀ u).coeFn_toLp] with x h1 h2 h3
        dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp only [partialY_toProd_c2Ext_eq_fderiv hs, c2Ext_fderiv_smul hs] }
    (√L * c2ExtSobolevConst hs)
    (fun u ↦ by
      have hC_pos := c2ExtSobolevConst_pos hs
      change ‖(horizTraceDerivY_memLp hs y₀ u).toLp _‖ ≤ √L * c2ExtSobolevConst hs * ‖u‖
      simpa only [sub_zero, mul_assoc] using norm_toLp_le_sqrt_mul_bound hL
        (horizTraceDerivY_memLp hs y₀ u) (by positivity : 0 ≤ c2ExtSobolevConst hs * ‖u‖)
        fun x _ ↦ by
          have := (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x y₀) e2Plane e2Plane).2.1
          simp only [norm_e2Plane, mul_one] at this
          simpa only [partialY_toProd_c2Ext_eq_fderiv hs] using this)

/-- A.e. representative of `horizTraceDerivYCLM`. -/
theorem horizTraceDerivYCLM_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s) (y₀ : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) :
    (horizTraceDerivYCLM hL hs y₀ u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x, y₀) :=
  (horizTraceDerivY_memLp hs y₀ u).coeFn_toLp

private lemma lateralWall_memLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (x₀ α β : ℝ) (u : StripSobolev L l_lo l_hi s) :
    MemLp (fun y ↦ α * FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x₀ y) +
      β * partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (x₀, y))
      2 (volume.restrict (Ioo l_lo l_hi)) := by
  simp_rw [partialX_toProd_c2Ext_eq_fderiv hs]
  exact memLp_continuousOn_Ioo ((continuous_const.mul
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_right x₀))).add
    (continuous_const.mul ((c2Ext_fderiv_continuous hs _ u e1Plane).comp
      (continuous_pt2_right x₀)))).continuousOn

private def lateralWallCLM {L l_lo l_hi s : ℝ} (hl : l_lo < l_hi) (hs : 3 < s)
    (x₀ α β : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripSobolev L l_lo l_hi s →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo l_lo l_hi)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (lateralWall_memLp hs x₀ α β u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(lateralWall_memLp hs x₀ α β (u + v)).coeFn_toLp,
          Lp.coeFn_add ((lateralWall_memLp hs x₀ α β u).toLp _)
            ((lateralWall_memLp hs x₀ α β v).toLp _),
          (lateralWall_memLp hs x₀ α β u).coeFn_toLp,
          (lateralWall_memLp hs x₀ α β v).coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; simp only [partialX_toProd_c2Ext_eq_fderiv hs]
        rw [c2Ext_fderiv_add hs, FractionalSobolev.c2Ext_add, Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(lateralWall_memLp hs x₀ α β (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((lateralWall_memLp hs x₀ α β u).toLp _),
          (lateralWall_memLp hs x₀ α β u).coeFn_toLp] with y h1 h2 h3
        dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp only [partialX_toProd_c2Ext_eq_fderiv hs]
        rw [c2Ext_fderiv_smul hs, FractionalSobolev.c2Ext_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (√(l_hi - l_lo) * ((|α| + |β|) * c2ExtSobolevConst hs))
    (fun u ↦ by
      have hC_pos := c2ExtSobolevConst_pos hs
      change ‖(lateralWall_memLp hs x₀ α β u).toLp _‖ ≤
        √(l_hi - l_lo) * ((|α| + |β|) * c2ExtSobolevConst hs) * ‖u‖
      simpa only [mul_assoc] using norm_toLp_le_sqrt_mul_bound hl
        (lateralWall_memLp hs x₀ α β u)
        (by positivity : 0 ≤ (|α| + |β|) * c2ExtSobolevConst hs * ‖u‖) fun y _ ↦ by
          have hb_v := (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x₀ y) e1Plane e1Plane).1
          have hb_x := (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x₀ y) e1Plane e1Plane).2.1
          simp only [norm_e1Plane, mul_one] at hb_x
          rw [partialX_toProd_c2Ext_eq_fderiv hs]
          exact (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul]
            exact (add_le_add (mul_le_mul_of_nonneg_left hb_v (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hb_x (abs_nonneg _))).trans_eq (by ring)))

/-- Hilbert-product pairing of two continuous linear maps into `WithLp 2 (A × B)`. -/
def clmProdLp {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T₁ : X →L[ℝ] A) (T₂ : X →L[ℝ] B) : X →L[ℝ] WithLp 2 (A × B) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.toContinuousLinearMap.comp (T₁.prod T₂)

@[simp]
theorem clmProdLp_apply {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T₁ : X →L[ℝ] A) (T₂ : X →L[ℝ] B) (x : X) :
    clmProdLp T₁ T₂ x = WithLp.toLp 2 (T₁ x, T₂ x) := by rfl

/-- Continuous linear lateral Robin trace `(α₀ u(0,·) - β₀ u_x(0,·), α_L u(L,·) + β_L u_x(L,·))`
in `LateralL2 l_lo l_hi`. -/
def lateralRobinCLM {L l_lo l_hi s : ℝ} (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripSobolev L l_lo l_hi s →L[ℝ] LateralL2 l_lo l_hi :=
  clmProdLp (lateralWallCLM hl hs 0 α₀ (-β₀)) (lateralWallCLM hl hs L α_L β_L)

/-- A.e. representatives of both lateral Robin components of `lateralRobinCLM`. -/
theorem lateralRobinCLM_ae_eq {L l_lo l_hi s : ℝ} (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) :
    ((lateralRobinCLM hl hs α₀ β₀ α_L β_L u).fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo l_lo l_hi)]
        (fun y ↦ α₀ * FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 0 y) -
          β₀ * partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)) (0, y)) ∧
    ((lateralRobinCLM hl hs α₀ β₀ α_L β_L u).snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo l_lo l_hi)]
        (fun y ↦ α_L * FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 L y) +
          β_L * partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
            (L, y)) := by
  refine ⟨?_, (lateralWall_memLp hs L α_L β_L u).coeFn_toLp⟩
  filter_upwards [(lateralWall_memLp hs 0 α₀ (-β₀) u).coeFn_toLp] with y hy
  change ((lateralWall_memLp hs 0 α₀ (-β₀) u).toLp _ : ℝ → ℝ) y = _; rw [hy]; ring

/-- Continuity of the graph embedding `x ↦ (x, ℓ(x))` into `Plane2`. -/
theorem continuous_graph_pt2 {L : ℝ} (hL : 0 < L) (ℓ : IntervalH1 L) :
    Continuous (fun x : ℝ ↦
      pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) :=
  ((continuous_id.smul continuous_const).add
    (((TauCeti.W1p.intervalRepresentativeL hL ℓ).continuous.comp continuous_projIcc).smul
      continuous_const)).congr fun x ↦ (pt2_eq_add_smul x _).symm

/-- `MemLp` membership for pointwise multiplication of `w : IntervalL2 L` by a continuous `g`. -/
theorem memLp_cont_mul_L2 {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hg : Continuous g)
    (w : IntervalL2 L) :
    MemLp (fun x ↦ g x * w x) 2 (volume.restrict (Ioo 0 L)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hL.le))
  refine (Lp.memLp w).norm.const_mul M |>.of_le_mul
    (hg.aestronglyMeasurable.mul (Lp.memLp w).aestronglyMeasurable) (c := 1) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [one_mul, Real.norm_eq_abs, abs_mul]
  have hx_M : |g x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x (Ioo_subset_Icc_self hx)
  exact (mul_le_mul_of_nonneg_right hx_M (abs_nonneg _)).trans_eq
    (Real.norm_of_nonneg (mul_nonneg hM_nn (abs_nonneg _))).symm

/-- Bounded linear multiplication operator `w ↦ g * w` on `IntervalL2 L` for continuous `g`. -/
def contMulL2CLM {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hg : Continuous g)
    (M : ℝ) (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo 0 L, |g x| ≤ M) :
    IntervalL2 L →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_cont_mul_L2 hL g hg w).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_cont_mul_L2 hL g hg (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_cont_mul_L2 hL g hg u).toLp _)
            ((memLp_cont_mul_L2 hL g hg v).toLp _),
          (memLp_cont_mul_L2 hL g hg u).coeFn_toLp,
          (memLp_cont_mul_L2 hL g hg v).coeFn_toLp,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 huv
        rw [h1, h2, Pi.add_apply, h3, h4, huv, Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_cont_mul_L2 hL g hg (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cont_mul_L2 hL g hg u).toLp _),
          (memLp_cont_mul_L2 hL g hg u).coeFn_toLp,
          Lp.coeFn_smul c u] with x h1 h2 h3 hu
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, hu, Pi.smul_apply, smul_eq_mul]; ring }
    M (fun w ↦ norm_toLp_mul_le w (memLp_cont_mul_L2 hL g hg w) hM hle)

/-- A.e. representative of `contMulL2CLM`. -/
theorem contMulL2CLM_ae_eq {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hg : Continuous g)
    (M : ℝ) (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo 0 L, |g x| ≤ M) (w : IntervalL2 L) :
    (contMulL2CLM hL g hg M hM hle w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ g x * w x :=
  (memLp_cont_mul_L2 hL g hg w).coeFn_toLp

/-- Bounded linear operator `dl ↦ (x ↦ g x * dl(x)) ∈ L²(0, L)` from `IntervalH1 L`. -/
def contMulRepH1ToL2CLM {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hg : Continuous g)
    (M : ℝ) (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo 0 L, |g x| ≤ M) :
    IntervalH1 L →L[ℝ] IntervalL2 L :=
  (contMulL2CLM hL g hg M hM hle).comp TauCeti.W1p.valueL

/-- A.e. representative of `contMulRepH1ToL2CLM`. -/
theorem contMulRepH1ToL2CLM_ae_eq {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hg : Continuous g)
    (M : ℝ) (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo 0 L, |g x| ≤ M) (dl : IntervalH1 L) :
    (contMulRepH1ToL2CLM hL g hg M hM hle dl : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ g x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) := by
  have h0 : (contMulRepH1ToL2CLM hL g hg M hM hle dl : ℝ → ℝ) =
      (contMulL2CLM hL g hg M hM hle (TauCeti.W1p.value dl) : ℝ → ℝ) := by
    simp only [contMulRepH1ToL2CLM, ContinuousLinearMap.comp_apply]
    rw [TauCeti.W1p.valueL_apply]
  filter_upwards [contMulL2CLM_ae_eq hL g hg M hM hle (TauCeti.W1p.value dl),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL dl] with x h1 h2
  rw [h0, h1, h2]

private lemma memLp_graph_uy {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) :
    MemLp (fun x ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) e2Plane)
      2 (volume.restrict (Ioo 0 L)) :=
  memLp_continuousOn_Ioo
    ((c2Ext_fderiv_continuous hs _ u e2Plane).comp (continuous_graph_pt2 hL ℓ)).continuousOn

private lemma memLp_graph_ux_mul {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (w : IntervalL2 L) :
    MemLp (fun x ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) e1Plane * w x)
      2 (volume.restrict (Ioo 0 L)) :=
  memLp_cont_mul_L2 hL _
    ((c2Ext_fderiv_continuous hs _ u e1Plane).comp (continuous_graph_pt2 hL ℓ)) w

private lemma memLp_graph_u_mul {L l_lo l_hi s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (w : IntervalL2 L) :
    MemLp (fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) * w x)
      2 (volume.restrict (Ioo 0 L)) :=
  memLp_cont_mul_L2 hL _
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_graph_pt2 hL ℓ)) w

/-- Graph impedance trace `B_{ℓ, γ̃} u ∈ L²(0, L)` (`eqn:Bellgamtil`, `fracCauchy.tex:795–797`). -/
def impedanceGraphL2 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam : IntervalL2 L) : IntervalL2 L :=
  (memLp_graph_uy hL hs u ℓ).toLp _ -
    (memLp_graph_ux_mul hL hs u ℓ (TauCeti.W1p.gradient ℓ)).toLp _ +
    (memLp_graph_u_mul hL u ℓ gam).toLp _

/-- A.e. representative of `impedanceGraphL2`. -/
theorem impedanceGraphL2_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam : IntervalL2 L) :
    (impedanceGraphL2 hL hs u ℓ gam : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦
        partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
          (x, TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)) -
        TauCeti.W1p.gradient ℓ x *
          partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
            (x, TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)) +
        gam x * FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) := by
  have h_uy := memLp_graph_uy hL hs u ℓ
  have h_ux := memLp_graph_ux_mul hL hs u ℓ (TauCeti.W1p.gradient ℓ)
  have h_u := memLp_graph_u_mul hL u ℓ gam
  change ((h_uy.toLp _ - h_ux.toLp _ + h_u.toLp _ : IntervalL2 L) : ℝ → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (h_uy.toLp _ - h_ux.toLp _) (h_u.toLp _),
    Lp.coeFn_sub (h_uy.toLp _) (h_ux.toLp _), h_uy.coeFn_toLp, h_ux.coeFn_toLp,
    h_u.coeFn_toLp] with x hadd hsub h1 h2 h3
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, h1, h2, h3,
    partialY_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs]
  ring

/-- Continuous linear map `u ↦ B_{ℓ₀, γ̃₀} u ∈ L²(0, L)` at fixed `(ℓ₀, γ̃₀)` (`eqn:Ftilprime`). -/
def impedanceGraphLinU {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    StripSobolev L l_lo l_hi s →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ impedanceGraphL2 hL hs u ℓ₀ gam₀
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [impedanceGraphL2_ae_eq hL hs (u + v) ℓ₀ gam₀,
          Lp.coeFn_add (impedanceGraphL2 hL hs u ℓ₀ gam₀) (impedanceGraphL2 hL hs v ℓ₀ gam₀),
          impedanceGraphL2_ae_eq hL hs u ℓ₀ gam₀,
          impedanceGraphL2_ae_eq hL hs v ℓ₀ gam₀] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [partialY_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs]
        rw [c2Ext_fderiv_add hs, c2Ext_fderiv_add hs, FractionalSobolev.c2Ext_add, Pi.add_apply]
        ring
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [impedanceGraphL2_ae_eq hL hs (c • u) ℓ₀ gam₀,
          Lp.coeFn_smul c (impedanceGraphL2 hL hs u ℓ₀ gam₀),
          impedanceGraphL2_ae_eq hL hs u ℓ₀ gam₀] with x h1 h2 h3
        dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp only [partialY_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs]
        rw [c2Ext_fderiv_smul hs, c2Ext_fderiv_smul hs, FractionalSobolev.c2Ext_smul, Pi.smul_apply,
          smul_eq_mul]; ring }
    (c2ExtSobolevConst hs * (√L + ‖TauCeti.W1p.gradient ℓ₀‖ + ‖gam₀‖))
    (fun u ↦ by
      have hC_pos := c2ExtSobolevConst_pos hs
      let c0 := c2ExtSobolevConst hs * ‖u‖
      have hc0 : 0 ≤ c0 := mul_nonneg hC_pos.le (norm_nonneg _)
      let ℓ_fn : ℝ → ℝ := fun x ↦
        TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
      have h1 : ‖(memLp_graph_uy hL hs u ℓ₀).toLp _‖ ≤ √L * c0 := by
        simpa only [sub_zero] using norm_toLp_le_sqrt_mul_bound hL (memLp_graph_uy hL hs u ℓ₀) hc0
          fun x _ ↦ by
            have := (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x (ℓ_fn x)) e2Plane e2Plane).2.1
            simpa only [norm_e2Plane, mul_one] using this
      have h2 : ‖(memLp_graph_ux_mul hL hs u ℓ₀ (TauCeti.W1p.gradient ℓ₀)).toLp _‖ ≤
          c0 * ‖TauCeti.W1p.gradient ℓ₀‖ :=
        norm_toLp_mul_le (TauCeti.W1p.gradient ℓ₀) _ hc0 fun x _ ↦ by
          have := (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x (ℓ_fn x)) e1Plane e1Plane).2.1
          simpa only [norm_e1Plane, mul_one] using this
      have h3 : ‖(memLp_graph_u_mul hL u ℓ₀ gam₀).toLp _‖ ≤ c0 * ‖gam₀‖ :=
        norm_toLp_mul_le gam₀ _ hc0 fun x _ ↦
          (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x (ℓ_fn x)) e1Plane e1Plane).1
      change ‖(memLp_graph_uy hL hs u ℓ₀).toLp _ -
        (memLp_graph_ux_mul hL hs u ℓ₀ (TauCeti.W1p.gradient ℓ₀)).toLp _ +
        (memLp_graph_u_mul hL u ℓ₀ gam₀).toLp _‖ ≤ _
      calc _ ≤ (‖(memLp_graph_uy hL hs u ℓ₀).toLp _‖ +
            ‖(memLp_graph_ux_mul hL hs u ℓ₀ (TauCeti.W1p.gradient ℓ₀)).toLp _‖) +
            ‖(memLp_graph_u_mul hL u ℓ₀ gam₀).toLp _‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (√L * c0 + c0 * ‖TauCeti.W1p.gradient ℓ₀‖) + c0 * ‖gam₀‖ :=
            add_le_add (add_le_add h1 h2) h3
        _ = c2ExtSobolevConst hs * (√L + ‖TauCeti.W1p.gradient ℓ₀‖ + ‖gam₀‖) * ‖u‖ := by
            dsimp only [c0]; ring)

@[simp]
theorem impedanceGraphLinU_apply {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) (u : StripSobolev L l_lo l_hi s) :
    impedanceGraphLinU hL hs ℓ₀ gam₀ u = impedanceGraphL2 hL hs u ℓ₀ gam₀ := by rfl

end Papers.arxiv_2309_13617
