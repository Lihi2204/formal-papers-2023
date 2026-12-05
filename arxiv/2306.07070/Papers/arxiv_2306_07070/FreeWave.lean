module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.SlabDomains

/-!
# Free-Wave d'Alembert Solution and Derivatives

Free-wave d'Alembert operator `freeWave` ($u^0$) and its partial derivatives `freeWaveT` ($u^0_t$),
`freeWaveX` ($u^0_x$), `freeWaveXT` ($u^0_{xt}$), and `freeWaveXX` ($u^0_{xx}$), together with
the bridge to `TauCeti.PDE.dAlembert`, $C^2$/$C^1$ regularity, the homogeneous wave equation
$u^0_{tt} - u^0_{xx} = 0$, and support propagation inside `waveCone R T`, following Section 2 of
`arXiv:2306.07070v1`.

## Main declarations

- `freeWave`, `freeWave_def`, `freeWave_apply`, `freeWave_eq_dAlembert`, `freeWave_zero_time`:
  free-wave d'Alembert solution $u^0$ (eq. 2.4).
- `freeWaveT`, `freeWaveX`, `freeWaveXT`, `freeWaveXX` (plus `_def` and `_apply` lemmas): partial
  derivatives $u^0_t$, $u^0_x$, $u^0_{xt}$, and $u^0_{xx}$ (eqs. 2.7, 2.10, 2.13).
- `contDiff_freeWave`, `contDiffOn_freeWave`, `hasDerivAt_freeWave_time`,
  `hasDerivAt_freeWave_space`, `hasDerivAt_freeWaveX_time`, `hasDerivAt_freeWaveX_space`,
  `hasDerivAt_freeWaveT_time`, `deriv_freeWave_time_zero`, `derivWithin_freeWave_time_zero`,
  `deriv_deriv_freeWave`, `contDiff_freeWaveX`, `contDiff_freeWaveT`, `continuous_freeWaveXT`:
  differentiability, smoothness, and homogeneous wave equation.
- `freeWave_eq_zero_of_outside_waveCone`, `freeWaveX_eq_zero_of_outside_waveCone`,
  `freeWaveXT_eq_zero_of_outside_waveCone`, `freeWaveT_eq_zero_of_outside_waveCone`: vanishing
  outside `waveCone R T`.

## Source correspondence

- `\label{u^0}`, `\label{u^0_xt}` (eqs. 2.4, 2.7, 2.10, 2.13):
  `freeWave`, `freeWaveT`, `freeWaveX`, `freeWaveXT`, `freeWaveXX`.
- `\label{support_sol}` (eq. 2.2, free-wave part): `freeWave_eq_zero_of_outside_waveCone`,
  `freeWaveX_eq_zero_of_outside_waveCone`, `freeWaveXT_eq_zero_of_outside_waveCone`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function Filter
open scoped Topology ContDiff

/-! ### Free wave d'Alembert solution and derivatives -/

section FreeWave

/-- Free-wave d'Alembert solution $u^0$ (eq. 2.4):
$u^0(x, t) =
\frac{1}{2}(f(x + t) + f(x - t)) + \frac{1}{2} \int_{x - t}^{x + t} g(y)\,\mathrm{d}y$. -/
def freeWave (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f (x + t) + f (x - t)) + (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), g y

/-- Definitional formula for `freeWave`. -/
theorem freeWave_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave f g x t =
      (1 / 2 : ℝ) * (f (x + t) + f (x - t)) + (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), g y :=
  rfl

/-- Pointwise evaluation formula for `freeWave`. -/
@[simp, grind =]
theorem freeWave_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave f g x t =
      (1 / 2 : ℝ) * (f (x + t) + f (x - t)) + (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), g y :=
  rfl

/-- Bridge between `freeWave` and `TauCeti.PDE.dAlembert`. -/
theorem freeWave_eq_dAlembert (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave f g x t = TauCeti.PDE.dAlembert f g t x := by
  simp [TauCeti.PDE.dAlembert_def, one_div, smul_eq_mul]

/-- Time derivative $u^0_t$ of the free wave (eq. 2.7). -/
def freeWaveT (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t))

/-- Definitional formula for `freeWaveT`. -/
theorem freeWaveT_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveT f g x t =
      (1 / 2 : ℝ) * (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)) :=
  rfl

/-- Pointwise evaluation formula for `freeWaveT`. -/
@[simp, grind =]
theorem freeWaveT_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveT f g x t =
      (1 / 2 : ℝ) * (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)) :=
  rfl

/-- Space derivative $u^0_x$ of the free wave (eq. 2.10). -/
def freeWaveX (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t))

/-- Definitional formula for `freeWaveX`. -/
theorem freeWaveX_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveX f g x t =
      (1 / 2 : ℝ) * (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)) :=
  rfl

/-- Pointwise evaluation formula for `freeWaveX`. -/
@[simp, grind =]
theorem freeWaveX_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveX f g x t =
      (1 / 2 : ℝ) * (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)) :=
  rfl

/-- Mixed derivative $u^0_{xt}$ of the free wave (eq. 2.13). -/
def freeWaveXT (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) + deriv g (x - t))

/-- Definitional formula for `freeWaveXT`. -/
theorem freeWaveXT_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveXT f g x t =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) + deriv g (x - t)) :=
  rfl

/-- Pointwise evaluation formula for `freeWaveXT`. -/
@[simp, grind =]
theorem freeWaveXT_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveXT f g x t =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) + deriv g (x - t)) :=
  rfl

/-- Second spatial derivative $u^0_{xx}$ of the free wave. -/
def freeWaveXX (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t) - deriv g (x - t))

/-- Definitional formula for `freeWaveXX`. -/
theorem freeWaveXX_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveXX f g x t =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t) - deriv g (x - t)) :=
  rfl

/-- Pointwise evaluation formula for `freeWaveXX`. -/
@[simp, grind =]
theorem freeWaveXX_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveXX f g x t =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t) - deriv g (x - t)) :=
  rfl

/-- Initial value `freeWave f g x 0 = f x`. -/
@[simp high]
theorem freeWave_zero_time (f g : ℝ → ℝ) (x : ℝ) : freeWave f g x 0 = f x := by
  simp only [freeWave_apply, add_zero, sub_zero, intervalIntegral.integral_same, mul_zero]
  ring

/-- Global $C^2$ regularity of `freeWave f g` for $(f, g) \in C^2 \times C^1$. -/
theorem contDiff_freeWave {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (Function.uncurry (freeWave f g)) := by
  have hcomp : Function.uncurry (freeWave f g) =
      fun p : ℝ × ℝ ↦ Function.uncurry (TauCeti.PDE.dAlembert f g) (p.2, p.1) := by
    ext p
    exact freeWave_eq_dAlembert f g p.1 p.2
  rw [hcomp]
  exact (TauCeti.PDE.contDiff_dAlembert hf hg).comp (contDiff_snd.prodMk contDiff_fst)

/-- Slab $C^2$ regularity of `freeWave f g` on `slab T`. -/
theorem contDiffOn_freeWave {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (T : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry (freeWave f g)) (slab T) :=
  (contDiff_freeWave hf hg).contDiffOn

/-- Temporal derivative of `freeWave f g`. -/
theorem hasDerivAt_freeWave_time {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (x t : ℝ) : HasDerivAt (fun s ↦ freeWave f g x s) (freeWaveT f g x t) t := by
  have h := TauCeti.PDE.hasDerivAt_dAlembert_time hf hg t x
  have hfun : (fun s ↦ TauCeti.PDE.dAlembert f g s x) = fun s ↦ freeWave f g x s :=
    funext fun s ↦ (freeWave_eq_dAlembert f g x s).symm
  rw [hfun] at h
  refine h.congr_deriv ?_
  simp only [freeWaveT_apply, smul_eq_mul]
  ring

/-- Spatial derivative of `freeWave f g`. -/
theorem hasDerivAt_freeWave_space {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (x t : ℝ) : HasDerivAt (fun y ↦ freeWave f g y t) (freeWaveX f g x t) x := by
  have h := TauCeti.PDE.hasDerivAt_dAlembert_space hf hg t x
  have hfun : TauCeti.PDE.dAlembert f g t = fun y ↦ freeWave f g y t :=
    funext fun y ↦ (freeWave_eq_dAlembert f g y t).symm
  rw [hfun] at h
  refine h.congr_deriv ?_
  simp only [freeWaveX_apply, smul_eq_mul]
  ring

/-- Temporal derivative of `freeWaveX f g`. -/
theorem hasDerivAt_freeWaveX_time {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun s ↦ freeWaveX f g x s) (freeWaveXT f g x t) t := by
  have hf' : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg' : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcomb := ((((hf' (x + t)).hasDerivAt.comp_const_add x t).add
    ((hf' (x - t)).hasDerivAt.comp_const_sub x t)).add
    ((hg' (x + t)).hasDerivAt.comp_const_add x t)).sub
    ((hg' (x - t)).hasDerivAt.comp_const_sub x t)
  refine (hcomb.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [freeWaveXT_apply]
  ring

/-- Spatial derivative of `freeWaveX f g`. -/
theorem hasDerivAt_freeWaveX_space {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun y ↦ freeWaveX f g y t) (freeWaveXX f g x t) x := by
  have hf' : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg' : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcomb := ((((hf' (x + t)).hasDerivAt.comp_add_const x t).add
    ((hf' (x - t)).hasDerivAt.comp_sub_const x t)).add
    ((hg' (x + t)).hasDerivAt.comp_add_const x t)).sub
    ((hg' (x - t)).hasDerivAt.comp_sub_const x t)
  refine (hcomb.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [freeWaveXX_apply]

/-- Temporal derivative of `freeWaveT f g`. -/
theorem hasDerivAt_freeWaveT_time {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun s ↦ freeWaveT f g x s) (freeWaveXX f g x t) t := by
  have hf' : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg' : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcomb := ((((hf' (x + t)).hasDerivAt.comp_const_add x t).sub
    ((hf' (x - t)).hasDerivAt.comp_const_sub x t)).add
    ((hg' (x + t)).hasDerivAt.comp_const_add x t)).add
    ((hg' (x - t)).hasDerivAt.comp_const_sub x t)
  refine (hcomb.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [freeWaveXX_apply]
  ring

/-- Initial time derivative `deriv (fun t ↦ freeWave f g x t) 0 = g x`. -/
theorem deriv_freeWave_time_zero {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (x : ℝ) : deriv (fun t ↦ freeWave f g x t) 0 = g x := by
  rw [(hasDerivAt_freeWave_time hf hg x 0).deriv, freeWaveT_apply, add_zero, sub_zero]
  ring

/-- Initial within-`[0, T]` time derivative of `freeWave f g`. -/
theorem derivWithin_freeWave_time_zero {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Differentiable ℝ f) (hg : Continuous g) (x : ℝ) :
    derivWithin (fun t ↦ freeWave f g x t) (Set.Icc 0 T) 0 = g x := by
  rw [((hasDerivAt_freeWave_time hf hg x 0).hasDerivWithinAt (s := Set.Icc 0 T)).derivWithin
    (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩), freeWaveT_apply, add_zero, sub_zero]
  ring

/-- Homogeneous 1D wave equation $\partial_t^2 u^0 - \partial_x^2 u^0 = 0$. -/
theorem deriv_deriv_freeWave {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ freeWave f g x r) s) t =
      deriv (deriv (fun y ↦ freeWave f g y t)) x := by
  have heq := TauCeti.PDE.deriv_deriv_dAlembert hf hg t x
  have h1 : (fun r ↦ freeWave f g x r) = fun r ↦ TauCeti.PDE.dAlembert f g r x :=
    funext fun r ↦ freeWave_eq_dAlembert f g x r
  have h2 : (fun y ↦ freeWave f g y t) = TauCeti.PDE.dAlembert f g t :=
    funext fun y ↦ freeWave_eq_dAlembert f g y t
  rw [h1, h2]
  exact heq

/-- Global $C^1$ regularity of `freeWaveX f g`. -/
theorem contDiff_freeWaveX {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (Function.uncurry (freeWaveX f g)) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hadd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + p.2) := contDiff_fst.add contDiff_snd
  have hsub : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
  change ContDiff ℝ 1 fun p : ℝ × ℝ ↦
    (1 / 2 : ℝ) * (deriv f (p.1 + p.2) + deriv f (p.1 - p.2) + g (p.1 + p.2) - g (p.1 - p.2))
  exact contDiff_const.mul
    ((((hf1.comp hadd).add (hf1.comp hsub)).add (hg.comp hadd)).sub (hg.comp hsub))

/-- Global $C^1$ regularity of `freeWaveT f g`. -/
theorem contDiff_freeWaveT {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (Function.uncurry (freeWaveT f g)) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hadd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + p.2) := contDiff_fst.add contDiff_snd
  have hsub : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
  change ContDiff ℝ 1 fun p : ℝ × ℝ ↦
    (1 / 2 : ℝ) * (deriv f (p.1 + p.2) - deriv f (p.1 - p.2) + g (p.1 + p.2) + g (p.1 - p.2))
  exact contDiff_const.mul
    ((((hf1.comp hadd).sub (hf1.comp hsub)).add (hg.comp hadd)).add (hg.comp hsub))

/-- Joint continuity of `freeWaveXT f g` on $\mathbb{R}^2$. -/
theorem continuous_freeWaveXT {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    Continuous (Function.uncurry (freeWaveXT f g)) := by
  have hf2 : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp (contDiff_succ_iff_deriv.mp hf).2.2).2.2.continuous
  have hg1 : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).mp hg).2.2.continuous
  have hadd : Continuous (fun p : ℝ × ℝ ↦ p.1 + p.2) := continuous_fst.add continuous_snd
  have hsub : Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  change Continuous fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) *
    (deriv (deriv f) (p.1 + p.2) - deriv (deriv f) (p.1 - p.2) +
      deriv g (p.1 + p.2) + deriv g (p.1 - p.2))
  exact continuous_const.mul
    ((((hf2.comp hadd).sub (hf2.comp hsub)).add (hg1.comp hadd)).add (hg1.comp hsub))

private lemma abs_add_gt_of_outside_cone {R x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|) :
    R < |x + t| ∧ R < |x - t| := by
  have hplus : R < |x + t| := by
    have h2 := abs_add_le (x + t) (-t)
    simp only [add_neg_cancel_right, abs_neg, abs_of_nonneg ht] at h2
    linarith
  have hminus : R < |x - t| := by
    have h2 := abs_add_le (x - t) t
    simp only [sub_add_cancel, abs_of_nonneg ht] at h2
    linarith
  exact ⟨hplus, hminus⟩

/-- Vanishing of `freeWave` outside `waveCone R T` when $(f, g)$ are supported in $[-R, R]$. -/
theorem freeWave_eq_zero_of_outside_waveCone {f g : ℝ → ℝ} {R x t : ℝ}
    (hf : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (ht : 0 ≤ t) (hx : t + R < |x|) :
    freeWave f g x t = 0 := by
  rw [tsupport_subset_abs_le_iff] at hf hg
  obtain ⟨hplus, hminus⟩ := abs_add_gt_of_outside_cone ht hx
  have hint : ∫ y in (x - t)..(x + t), g y = 0 := by
    have hcongr : EqOn g (fun _ ↦ (0 : ℝ)) (uIcc (x - t) (x + t)) := by
      intro y hy
      rw [uIcc_of_le (by linarith : x - t ≤ x + t)] at hy
      refine hg y ?_
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        linarith [hy.1, le_abs_self y]
      · rw [abs_of_neg hx0] at hx
        linarith [hy.2, neg_le_abs y]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [freeWave_apply, hf _ hplus, hf _ hminus, hint]
  ring

/-- Vanishing of `freeWaveX` outside `waveCone R T`. -/
theorem freeWaveX_eq_zero_of_outside_waveCone {f g : ℝ → ℝ} {R x t : ℝ}
    (hf : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (ht : 0 ≤ t) (hx : t + R < |x|) :
    freeWaveX f g x t = 0 := by
  have hfx := tsupport_deriv_subset_abs_le hf
  rw [tsupport_subset_abs_le_iff] at hfx hg
  obtain ⟨hplus, hminus⟩ := abs_add_gt_of_outside_cone ht hx
  rw [freeWaveX_apply, hfx _ hplus, hfx _ hminus, hg _ hplus, hg _ hminus]
  ring

/-- Vanishing of `freeWaveXT` outside `waveCone R T`. -/
theorem freeWaveXT_eq_zero_of_outside_waveCone {f g : ℝ → ℝ} {R x t : ℝ}
    (hf : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (ht : 0 ≤ t) (hx : t + R < |x|) :
    freeWaveXT f g x t = 0 := by
  have hfxx := tsupport_deriv_subset_abs_le (tsupport_deriv_subset_abs_le hf)
  have hgx := tsupport_deriv_subset_abs_le hg
  rw [tsupport_subset_abs_le_iff] at hfxx hgx
  obtain ⟨hplus, hminus⟩ := abs_add_gt_of_outside_cone ht hx
  rw [freeWaveXT_apply, hfxx _ hplus, hfxx _ hminus, hgx _ hplus, hgx _ hminus]
  ring

/-- Vanishing of `freeWaveT` outside `waveCone R T`. -/
theorem freeWaveT_eq_zero_of_outside_waveCone {f g : ℝ → ℝ} {R x t : ℝ}
    (hf : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (ht : 0 ≤ t) (hx : t + R < |x|) :
    freeWaveT f g x t = 0 := by
  have hfx := tsupport_deriv_subset_abs_le hf
  rw [tsupport_subset_abs_le_iff] at hfx hg
  obtain ⟨hplus, hminus⟩ := abs_add_gt_of_outside_cone ht hx
  rw [freeWaveT_apply, hfx _ hplus, hfx _ hminus, hg _ hplus, hg _ hminus]
  ring

end FreeWave

end Papers.arxiv_2306_07070
