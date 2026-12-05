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

public import Papers.arxiv_2306_07070.DuhamelSpaceDeriv
public import Papers.arxiv_2306_07070.EnergyCone
public import Papers.arxiv_2306_07070.FreeWave
public import Papers.arxiv_2306_07070.PowerNonlinearity

/-!
# Integral Equation Equivalence and Uniform A Priori Bound

Equivalence between classical solutions of $u_{tt} - u_{xx} = |u_x|^p$ and the Duhamel integral
system (eqs. 2.3, 2.9, and Proposition 2.1), together with the uniform $L^\infty$ a priori estimate
$\|L'(|w|^p)\| \le \|w\|^p (T + R)$ (Proposition 3.1), following Sections 2 and 3 of
`arXiv:2306.07070v1`.

## Main declarations

- `IsClassicalSolution.eq_freeWave_add_duhamelWaveOp`,
  `IsClassicalSolution.deriv_space_eq_freeWaveX_add_duhamelConjDerivOp`: Duhamel integral
  representations of $u$ and $u_x$ (eqs. 2.3, 2.9).
- `isClassicalSolution_of_duhamelConj_eq`: reconstruction of a classical solution
  $u(x, t) = \int_{-(t + R)}^x w(y, t)\,\mathrm{d}y$ from a $C^1$ solution $w$ of
  $w = \varepsilon u_x^0 + \overline{L'}(|w|^p)$ (Proposition 2.1).
- `supNormSlab`, `supNormSlab_def`, `supNormSlab_nonneg`, `abs_le_supNormSlab`, `supNormSlab_le`,
  `duhamelDerivOp_abs_rpow_le`: slab supremum norm and a priori estimate
  $\|L'(|w|^p)\| \le \|w\|^p (T + R)$ (Proposition 3.1).

## Source correspondence

- `\label{u}`, `\label{u_x}` (eqs. 2.3, 2.9):
  `IsClassicalSolution.eq_freeWave_add_duhamelWaveOp`,
  `IsClassicalSolution.deriv_space_eq_freeWaveX_add_duhamelConjDerivOp`.
- `\label{prop:system}` (Proposition 2.1): `isClassicalSolution_of_duhamelConj_eq`.
- `\label{prop:apriori}` (Proposition 3.1, eq. 3.4): `supNormSlab`, `duhamelDerivOp_abs_rpow_le`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### 1. Integral equation representations and Proposition 2.1 -/

section IntegralEquations

/-- **Duhamel representation of classical solutions (`\label{u}`, eq. 2.3)**: every classical
solution $u$ of $u_{tt} - u_{xx} = |u_x|^p$ on `slab T` ($p > 1$, $T > 0$) satisfies
$u(x, t) = \varepsilon u^0(x, t) + L(|u_x|^p)(x, t)$ for all $(x, t) \in \mathrm{slab}\ T$. -/
theorem IsClassicalSolution.eq_freeWave_add_duhamelWaveOp {f g : ℝ → ℝ} {p ε T : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hu : IsClassicalSolution f g p ε T u) {x₀ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    u x₀ t₀ =
      ε * freeWave f g x₀ t₀ + duhamelWaveOp (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x₀ t₀ := by
  have hf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
  let ux : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ u z s) y
  let nl : ℝ → ℝ → ℝ := fun y s ↦ |ux y s| ^ p
  have hux_c1 : ContDiffOn ℝ 1 (Function.uncurry ux) (slab T) :=
    contDiffOn_one_deriv_space_of_contDiffOn_two_slab hT hu.contDiffOn
  have hnl_c1 : ContDiffOn ℝ 1 (Function.uncurry nl) (slab T) :=
    (contDiff_one_abs_rpow hp).comp_contDiffOn hux_c1
  let nl_x : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ nl z s) y
  have hnlx_cont : ContinuousOn (Function.uncurry nl_x) (slab T) :=
    continuousOn_deriv_space_of_contDiffOn_one_slab hT hnl_c1
  have hnl_dx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ nl z s) (nl_x y s) y :=
    fun _ _ hs ↦ hasDerivAt_space_of_contDiffOn_one_slab hnl_c1 hs
  let w : ℝ → ℝ → ℝ := fun y s ↦ u y s - (ε * freeWave f g y s + duhamelWaveOp nl y s)
  have hw_c2 : ContDiffOn ℝ 2 (Function.uncurry w) (slab T) :=
    hu.contDiffOn.sub ((contDiffOn_const.mul (contDiffOn_freeWave hf hg T)).add
      (contDiffOn_two_duhamelWaveOp_of_c1_space hT hnl_c1.continuousOn hnlx_cont hnl_dx))
  have h_sub : w x₀ t₀ = 0 := by
    refine energy_cone_vanish hT hw_c2 ht₀ le_rfl (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun s hs y _ ↦ ?_)
    · simp [w, hu.init_val y]
      ring
    · have hsT : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
      have hd1 := hasDerivWithinAt_time_of_contDiffOn_one_slab hT
        (hu.contDiffOn.of_le one_le_two) hsT (x := y)
      have hd2 := ((hasDerivAt_freeWave_time hf_diff hg.continuous y 0).hasDerivWithinAt
        (s := Set.Icc 0 T)).const_mul ε
      have hd3 := hasDerivWithinAt_duhamelWaveOp_time hT hnl_c1.continuousOn hsT (x := y)
      have hw0 := (hd1.sub (hd2.add hd3)).derivWithin (uniqueDiffOn_Icc hT 0 hsT)
      rw [hu.init_vel y, freeWaveT_apply, add_zero, sub_zero, duhamelDerivOp_time_zero] at hw0
      exact hw0.trans (by ring)
    · have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2⟩
      have hu_pde := hu.pde_eq_Icc (zero_le_one.trans hp.le) hT (x := y) hsT
      have hL_pde := derivWithin_derivWithin_duhamelWaveOp_sub_deriv_deriv hT
        hnl_c1.continuousOn hnlx_cont hnl_dx (x := y) hsT
      have hwt_fn :
          (fun r ↦ derivWithin (fun q ↦ w y q) (Set.Icc 0 T) r) =ᶠ[𝓝[Set.Icc 0 T] s]
          fun r ↦ derivWithin (fun q ↦ u y q) (Set.Icc 0 T) r -
            (ε * freeWaveT f g y r +
              derivWithin (fun q ↦ duhamelWaveOp nl y q) (Set.Icc 0 T) r) := by
        filter_upwards [eventually_mem_nhdsWithin] with r hr
        have d1 := hasDerivWithinAt_time_of_contDiffOn_one_slab hT
          (hu.contDiffOn.of_le one_le_two) (x := y) hr
        have d2 := ((hasDerivAt_freeWave_time hf_diff hg.continuous y r).hasDerivWithinAt
          (s := Set.Icc 0 T)).const_mul ε
        have d3 := hasDerivWithinAt_time_of_contDiffOn_one_slab hT
          (contDiffOn_one_duhamelWaveOp hT hnl_c1.continuousOn) (x := y) hr
        exact (d1.sub (d2.add d3)).derivWithin (uniqueDiffOn_Icc hT r hr)
      have hw_tt : derivWithin (fun r ↦ derivWithin (fun q ↦ w y q) (Set.Icc 0 T) r)
          (Set.Icc 0 T) s =
          derivWithin (fun r ↦ derivWithin (fun q ↦ u y q) (Set.Icc 0 T) r) (Set.Icc 0 T) s -
            (ε * freeWaveXX f g y s +
              derivWithin (fun r ↦ derivWithin (fun q ↦ duhamelWaveOp nl y q) (Set.Icc 0 T) r)
                (Set.Icc 0 T) s) := by
        rw [hwt_fn.derivWithin_eq (hwt_fn.self_of_nhdsWithin hsT)]
        have d1 := hasDerivWithinAt_time_of_contDiffOn_one_slab hT
          (contDiffOn_one_derivWithin_time_of_contDiffOn_two_slab hT hu.contDiffOn) (x := y) hsT
        have d2 := ((hasDerivAt_freeWaveT_time hf hg y s).hasDerivWithinAt
          (s := Set.Icc 0 T)).const_mul ε
        have d3 := hasDerivWithinAt_time_of_contDiffOn_one_slab hT
          (contDiffOn_one_derivWithin_time_of_contDiffOn_two_slab hT
            (contDiffOn_two_duhamelWaveOp_of_c1_space hT hnl_c1.continuousOn hnlx_cont hnl_dx))
          (x := y) hsT
        exact (d1.sub (d2.add d3)).derivWithin (uniqueDiffOn_Icc hT s hsT)
      have hwx_fn : (deriv fun z ↦ w z s) = fun z ↦ deriv (fun q ↦ u q s) z -
          (ε * freeWaveX f g z s + deriv (fun q ↦ duhamelWaveOp nl q s) z) := by
        ext z
        have d1 := hasDerivAt_space_of_contDiffOn_one_slab
          (hu.contDiffOn.of_le one_le_two) hsT (x := z)
        have d2 := (hasDerivAt_freeWave_space hf_diff hg.continuous z s).const_mul ε
        have d3 := hasDerivAt_duhamelWaveOp_space hnl_c1.continuousOn hsT (x := z)
        exact ((d1.sub (d2.add d3)).deriv).trans (by rw [d3.deriv])
      have hw_xx : deriv (deriv fun z ↦ w z s) y =
          deriv (deriv fun q ↦ u q s) y -
            (ε * freeWaveXX f g y s + deriv (deriv fun q ↦ duhamelWaveOp nl q s) y) := by
        rw [hwx_fn]
        have d1 := hasDerivAt_space_of_contDiffOn_one_slab hux_c1 hsT (x := y)
        have d2 := (hasDerivAt_freeWaveX_space hf hg y s).const_mul ε
        have hL_ux1 := contDiffOn_one_deriv_space_of_contDiffOn_two_slab hT
          (contDiffOn_two_duhamelWaveOp_of_c1_space hT hnl_c1.continuousOn hnlx_cont hnl_dx)
        have d3 := hasDerivAt_space_of_contDiffOn_one_slab hL_ux1 hsT (x := y)
        exact (d1.sub (d2.add d3)).deriv
      rw [hw_tt, hw_xx]
      have hdiff_eq : derivWithin (fun r ↦ derivWithin (fun q ↦ u y q) (Set.Icc 0 T) r)
            (Set.Icc 0 T) s -
          (ε * freeWaveXX f g y s +
            derivWithin (fun r ↦ derivWithin (fun q ↦ duhamelWaveOp nl y q) (Set.Icc 0 T) r)
              (Set.Icc 0 T) s) -
          (deriv (deriv fun q ↦ u q s) y -
            (ε * freeWaveXX f g y s + deriv (deriv fun q ↦ duhamelWaveOp nl q s) y)) = 0 := by
        linarith [hu_pde, hL_pde]
      rw [hdiff_eq, abs_zero]
      exact mul_nonneg le_rfl (abs_nonneg _)
  exact sub_eq_zero.mp h_sub

/-- **Spatial-derivative integral equation (`\label{u_x}`, eq. 2.9)**: for any classical solution
$u$ of $u_{tt} - u_{xx} = |u_x|^p$ ($p > 1$, $T > 0$), $w := u_x$ solves
$w(x, t) = \varepsilon u_x^0(x, t) + \overline{L'}(|w|^p)(x, t)$. -/
theorem IsClassicalSolution.deriv_space_eq_freeWaveX_add_duhamelConjDerivOp {f g : ℝ → ℝ}
    {p ε T : ℝ} {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hu : IsClassicalSolution f g p ε T u) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    deriv (fun y ↦ u y t) x =
      ε * freeWaveX f g x t +
        duhamelConjDerivOp (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
  let nl : ℝ → ℝ → ℝ := fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p
  have hnl_cont : ContinuousOn (Function.uncurry nl) (slab T) :=
    (Real.continuous_rpow_const (zero_le_one.trans hp.le)).comp_continuousOn
      (continuous_abs.comp_continuousOn
        (continuousOn_deriv_space_of_contDiffOn_one_slab hT (hu.contDiffOn.of_le one_le_two)))
  have h_eq : (fun y ↦ u y t) = fun y ↦ ε * freeWave f g y t + duhamelWaveOp nl y t :=
    funext fun y ↦ hu.eq_freeWave_add_duhamelWaveOp hp hT hf hg ht
  rw [h_eq]
  have d1 :=
    (hasDerivAt_freeWave_space (hf.differentiable two_ne_zero) hg.continuous x t).const_mul ε
  have d2 := hasDerivAt_duhamelWaveOp_space hnl_cont ht (x := x)
  exact (d1.add d2).deriv

/-- **Proposition 2.1**: if
$(f, g) \in C^2(\mathbb{R}) \times C^1(\mathbb{R})$ are supported in $[-R, R]$
($R \ge 0$, $T > 0$, $p > 1$) and $w \in C^1(\mathrm{slab}\ T)$ is supported in `waveCone R T`
and solves $w = \varepsilon u_x^0 + \overline{L'}(|w|^p)$, then
$u(x, t) := \int_{-(t + R)}^x w(y, t)\,\mathrm{d}y$ is a classical solution of
$u_{tt} - u_{xx} = |u_x|^p$ on `slab T`. -/
theorem isClassicalSolution_of_duhamelConj_eq {f g : ℝ → ℝ} {p ε T R : ℝ}
    {w : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T) (hR : 0 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hw_c1 : ContDiffOn ℝ 1 (Function.uncurry w) (slab T))
    (hw_supp : ∀ y : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |y| → w y t = 0)
    (hw_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      w x t = ε * freeWaveX f g x t + duhamelConjDerivOp (fun y s ↦ |w y s| ^ p) x t) :
    IsClassicalSolution f g p ε T (fun x t ↦ ∫ y in (-(t + R))..x, w y t) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
  let nl : ℝ → ℝ → ℝ := fun y s ↦ |w y s| ^ p
  have hnl_c1 : ContDiffOn ℝ 1 (Function.uncurry nl) (slab T) :=
    (contDiff_one_abs_rpow hp).comp_contDiffOn hw_c1
  let nl_x : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ nl z s) y
  have hnlx_cont : ContinuousOn (Function.uncurry nl_x) (slab T) :=
    continuousOn_deriv_space_of_contDiffOn_one_slab hT hnl_c1
  have hnl_dx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ nl z s) (nl_x y s) y :=
    fun _ _ hs ↦ hasDerivAt_space_of_contDiffOn_one_slab hnl_c1 hs
  let u : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in (-(t + R))..x, w y t
  let u_rhs : ℝ → ℝ → ℝ := fun x t ↦ ε * freeWave f g x t + duhamelWaveOp nl x t
  have hnl_cone : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → nl y s = 0 := by
    intro y s hs hy
    dsimp [nl]
    rw [hw_supp y s hs hy, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne']
  have hu_eq_rhs : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u x t = u_rhs x t := by
    intro x t ht
    have hdiff_zero : ∀ z : ℝ, HasDerivAt (fun y ↦ u y t - u_rhs y t) 0 z := by
      intro z
      have hw_slice : Continuous (fun y ↦ w y t) := continuousOn_univ.mp
        (hw_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ _ ↦ mem_slab.mpr ht)
      have hd_u : HasDerivAt (fun y ↦ u y t) (w z t) z :=
        (hw_slice.integral_hasStrictDerivAt (-(t + R)) z).hasDerivAt
      have hd_0 : HasDerivAt (fun y ↦ ε * freeWave f g y t) (ε * freeWaveX f g z t) z :=
        (hasDerivAt_freeWave_space hf_diff hg.continuous z t).const_mul ε
      have hd_L : HasDerivAt (fun y ↦ duhamelWaveOp nl y t) (duhamelConjDerivOp nl z t) z :=
        hasDerivAt_duhamelWaveOp_space hnl_c1.continuousOn ht (x := z)
      refine (hd_u.sub (hd_0.add hd_L)).congr_deriv ?_
      rw [hw_eq z t ht]
      ring
    have hconst : u x t - u_rhs x t = u (-(t + R + 1)) t - u_rhs (-(t + R + 1)) t :=
      is_const_of_deriv_eq_zero (fun z ↦ (hdiff_zero z).differentiableAt)
        (fun z ↦ (hdiff_zero z).deriv) x (-(t + R + 1))
    have h_outside : t + R < |-(t + R + 1)| := by
      rw [abs_of_neg (by linarith [ht.1, hR])]
      linarith
    have hu_left : u (-(t + R + 1)) t = 0 := by
      dsimp [u]
      rw [intervalIntegral.integral_symm]
      have hcont_w : Continuous (fun y ↦ w y t) := continuousOn_univ.mp
        (hw_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ _ ↦ mem_slab.mpr ht)
      have hcongr_open : Set.EqOn (fun y ↦ w y t) (fun _ ↦ 0)
          (Set.Ioo (-(t + R + 1)) (-(t + R))) := by
        intro y hy
        refine hw_supp y t ht ?_
        rw [abs_of_neg (by linarith [ht.1, hR, hy.2])]
        linarith [hy.2]
      have hcongr : ∀ y ∈ Set.Ioc (-(t + R + 1)) (-(t + R)), w y t = 0 :=
        hcongr_open.of_subset_closure hcont_w.continuousOn continuousOn_const
          Ioo_subset_Ioc_self
          (Ioc_subset_Icc_self.trans (closure_Ioo (by linarith : -(t + R + 1) ≠ -(t + R))).ge)
      rw [intervalIntegral.integral_of_le (by linarith : -(t + R + 1) ≤ -(t + R)),
        setIntegral_eq_zero_of_forall_eq_zero hcongr, neg_zero]
    have hrhs_left : u_rhs (-(t + R + 1)) t = 0 := by
      change ε * freeWave f g (-(t + R + 1)) t + duhamelWaveOp nl (-(t + R + 1)) t = 0
      rw [freeWave_eq_zero_of_outside_waveCone hf_supp hg_supp ht.1 h_outside,
        duhamelWaveOp_eq_zero_of_outside_waveCone hnl_cone ht h_outside]
      ring
    linarith
  have hu_c2 : ContDiffOn ℝ 2 (Function.uncurry u) (slab T) := by
    have hrhs_c2 : ContDiffOn ℝ 2 (Function.uncurry u_rhs) (slab T) :=
      (contDiffOn_const.mul (contDiffOn_freeWave hf hg T)).add
        (contDiffOn_two_duhamelWaveOp_of_c1_space hT hnl_c1.continuousOn hnlx_cont hnl_dx)
    refine hrhs_c2.congr fun p hp ↦ ?_
    rcases p with ⟨x, t⟩
    exact hu_eq_rhs x t (mem_slab.mp hp)
  have hu_dx : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ u y t) x = w x t := by
    intro x t ht
    have hw_slice : Continuous (fun y ↦ w y t) := continuousOn_univ.mp
      (hw_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ _ ↦ mem_slab.mpr ht)
    exact (hw_slice.integral_hasStrictDerivAt (-(t + R)) x).hasDerivAt.deriv
  refine ⟨hu_c2, ?_, ?_, ?_⟩
  · intro x t ht
    have ht_icc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht
    have hIcc_nhds : Set.Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hev_ut : (fun r ↦ deriv (fun q ↦ u x q) r) =ᶠ[𝓝 t]
        fun r ↦ deriv (fun q ↦ u_rhs x q) r := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
        exact hu_eq_rhs x q (Ioo_subset_Icc_self hq))
    have hev_ux : (fun y ↦ u y t) = fun y ↦ u_rhs y t := funext fun y ↦ hu_eq_rhs y t ht_icc
    rw [hev_ut.deriv_eq, hev_ux]
    have h_utt : deriv (fun r ↦ deriv (fun q ↦ u_rhs x q) r) t =
        ε * freeWaveXX f g x t + deriv (fun r ↦ deriv (fun q ↦ duhamelWaveOp nl x q) r) t := by
      have heq_t : (fun r ↦ deriv (fun q ↦ u_rhs x q) r) =ᶠ[𝓝 t]
          fun r ↦ ε * freeWaveT f g x r + deriv (fun q ↦ duhamelWaveOp nl x q) r := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
        have hd0 := (hasDerivAt_freeWave_time hf_diff hg.continuous x r).const_mul ε
        have hdL := hasDerivAt_duhamelWaveOp_time hnl_c1.continuousOn hr (x := x)
        change deriv (fun q ↦ ε * freeWave f g x q + duhamelWaveOp nl x q) r =
          ε * freeWaveT f g x r + deriv (fun q ↦ duhamelWaveOp nl x q) r
        exact (hd0.add hdL).deriv.trans (by rw [hdL.deriv])
      rw [heq_t.deriv_eq]
      have hd0' := (hasDerivAt_freeWaveT_time hf hg x t).const_mul ε
      have hdL' : HasDerivAt (fun r ↦ deriv (fun q ↦ duhamelWaveOp nl x q) r)
          (deriv (fun r ↦ deriv (fun q ↦ duhamelWaveOp nl x q) r) t) t := by
        have hev_L : (fun r ↦ deriv (fun q ↦ duhamelWaveOp nl x q) r) =ᶠ[𝓝 t]
            fun r ↦ duhamelDerivOp nl x r := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
          exact (hasDerivAt_duhamelWaveOp_time hnl_c1.continuousOn hr).deriv
        have hd_d := (hasDerivWithinAt_duhamelDerivOp_time_of_space_deriv hT
          hnl_c1.continuousOn hnlx_cont hnl_dx (x := x) ht_icc).hasDerivAt hIcc_nhds
        exact (hd_d.congr_of_eventuallyEq hev_L).congr_deriv
          (hd_d.congr_of_eventuallyEq hev_L).deriv.symm
      exact (hd0'.add hdL').deriv
    have h_uxx : deriv (deriv fun y ↦ u_rhs y t) x =
        ε * freeWaveXX f g x t + deriv (deriv fun y ↦ duhamelWaveOp nl y t) x := by
      have heq_x : (deriv fun y ↦ u_rhs y t) =
          fun y ↦ ε * freeWaveX f g y t + deriv (fun q ↦ duhamelWaveOp nl q t) y := by
        ext y
        have hd0 := (hasDerivAt_freeWave_space hf_diff hg.continuous y t).const_mul ε
        have hdL := hasDerivAt_duhamelWaveOp_space hnl_c1.continuousOn ht_icc (x := y)
        exact (hd0.add hdL).deriv.trans (by rw [hdL.deriv])
      rw [heq_x]
      have hd0' := (hasDerivAt_freeWaveX_space hf hg x t).const_mul ε
      have hdL' : HasDerivAt (fun y ↦ deriv (fun q ↦ duhamelWaveOp nl q t) y)
          (deriv (deriv fun y ↦ duhamelWaveOp nl y t) x) x := by
        have heq_L : (fun y ↦ deriv (fun q ↦ duhamelWaveOp nl q t) y) =
            fun y ↦ duhamelConjDerivOp nl y t :=
          funext fun y ↦ (hasDerivAt_duhamelWaveOp_space hnl_c1.continuousOn ht_icc (x := y)).deriv
        have hd_c := hasDerivAt_duhamelConjDerivOp_space_of_space_deriv hnl_c1.continuousOn
          hnlx_cont hnl_dx ht_icc (x := x)
        rw [← heq_L] at hd_c
        rw [hd_c.deriv]
        exact hd_c
      exact (hd0'.add hdL').deriv
    have hL_pde := deriv_deriv_duhamelWaveOp_sub_deriv_deriv hnl_c1.continuousOn hnlx_cont hnl_dx
      (x := x) ht
    rw [h_utt, h_uxx, ← hev_ux, hu_dx x t ht_icc]
    change deriv (fun r ↦ deriv (fun q ↦ duhamelWaveOp nl x q) r) t -
      deriv (deriv fun y ↦ duhamelWaveOp nl y t) x = |w x t| ^ p at hL_pde
    linarith
  · intro x
    change u x 0 = ε * f x
    rw [hu_eq_rhs x 0 ⟨le_rfl, hT.le⟩]
    change ε * freeWave f g x 0 + duhamelWaveOp nl x 0 = ε * f x
    rw [freeWave_zero_time, duhamelWaveOp_time_zero, add_zero]
  · intro x
    have hev : (fun r ↦ u x r) =ᶠ[𝓝[Set.Icc 0 T] 0] fun r ↦ u_rhs x r := by
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact hu_eq_rhs x r hr
    rw [hev.derivWithin_eq (hu_eq_rhs x 0 ⟨le_rfl, hT.le⟩)]
    have hd0 := ((hasDerivAt_freeWave_time hf_diff hg.continuous x 0).hasDerivWithinAt
      (s := Set.Icc 0 T)).const_mul ε
    have hdL := hasDerivWithinAt_duhamelWaveOp_time hT hnl_c1.continuousOn
      ⟨le_rfl, hT.le⟩ (x := x)
    calc derivWithin (fun r ↦ u_rhs x r) (Set.Icc 0 T) 0
        = ε * freeWaveT f g x 0 + duhamelDerivOp nl x 0 :=
          (hd0.add hdL).derivWithin (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩)
      _ = ε * g x := by
          rw [freeWaveT_apply, add_zero, sub_zero, duhamelDerivOp_time_zero]
          ring

end IntegralEquations

/-! ### 2. Slab supremum norm and Proposition 3.1 a priori estimate -/

section APriori

/-- Uniform supremum norm $\|w\| := \sup_{(x, t) \in \mathbb{R} \times [0, T]} |w(x, t)|$ on
`slab T` (eq. 3.3). -/
def supNormSlab (T : ℝ) (w : ℝ → ℝ → ℝ) : ℝ :=
  sSup (Set.range fun p : ℝ × ℝ ↦ if p.2 ∈ Set.Icc 0 T then |w p.1 p.2| else 0)

/-- Definitional formula for `supNormSlab`. -/
theorem supNormSlab_def (T : ℝ) (w : ℝ → ℝ → ℝ) :
    supNormSlab T w =
      sSup (Set.range fun p : ℝ × ℝ ↦ if p.2 ∈ Set.Icc 0 T then |w p.1 p.2| else 0) :=
  rfl

/-- Nonnegativity of `supNormSlab T w` when $T \ge 0$. -/
theorem supNormSlab_nonneg {T : ℝ} (hT : 0 ≤ T) (w : ℝ → ℝ → ℝ) : 0 ≤ supNormSlab T w := by
  by_cases hbdd : BddAbove (Set.range fun p : ℝ × ℝ ↦ if p.2 ∈ Set.Icc 0 T then |w p.1 p.2| else 0)
  · have hmem : |w 0 0| ∈ Set.range fun p : ℝ × ℝ ↦ if p.2 ∈ Set.Icc 0 T then |w p.1 p.2| else 0 :=
      ⟨(0, 0), by simp [hT]⟩
    exact (abs_nonneg _).trans (le_csSup hbdd hmem)
  · rw [supNormSlab_def, Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound $|w(x, t)| \le \mathrm{supNormSlab}\ T\ w$ whenever $w$ is bounded on `slab T`
and $t \in [0, T]$. -/
theorem abs_le_supNormSlab {T : ℝ} {w : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw_bdd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |w y s| ≤ M) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |w x t| ≤ supNormSlab T w := by
  have hbdd :
      BddAbove (Set.range fun p : ℝ × ℝ ↦ if p.2 ∈ Set.Icc 0 T then |w p.1 p.2| else 0) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    split_ifs with hp
    · exact hw_bdd p.1 p.2 hp
    · exact hM
  have hmem : |w x t| ∈ Set.range fun p : ℝ × ℝ ↦ if p.2 ∈ Set.Icc 0 T then |w p.1 p.2| else 0 :=
    ⟨(x, t), by simp [ht]⟩
  exact le_csSup hbdd hmem

/-- Upper bound `supNormSlab T w ≤ M` from pointwise bounds on `slab T` ($0 \le T$, $0 \le M$). -/
theorem supNormSlab_le {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw_bdd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |w y s| ≤ M) :
    supNormSlab T w ≤ M := by
  refine csSup_le ⟨|w 0 0|, ⟨(0, 0), by simp [hT]⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  dsimp only
  split_ifs with hp
  · exact hw_bdd p.1 p.2 hp
  · exact hM

/-- **Proposition 3.1 (`\label{prop:apriori}`, eq. 3.4)**: for $p > 1$, $T \ge 0$, $R \ge 1$, and
$w \in C(\mathrm{slab}\ T)$ bounded by $B \ge 0$ on `slab T`,
$0 \le L'(|w|^p)(x, t) \le B^p (T + R)$ for all $(x, t) \in \mathrm{slab}\ T$. -/
theorem duhamelDerivOp_abs_rpow_le {p T R B : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    (hB : 0 ≤ B) {w : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (slab T))
    (hw_bdd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |w y s| ≤ B)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    duhamelDerivOp (fun y s ↦ |w y s| ^ p) x t ≤ B ^ p * (T + R) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  rw [duhamelDerivOp_apply]
  have hcont_nl : ContinuousOn (Function.uncurry fun y s ↦ |w y s| ^ p) (slab T) :=
    (Real.continuous_rpow_const hp0).comp_continuousOn (continuous_abs.comp_continuousOn hw_cont)
  have hint : IntervalIntegrable (fun s ↦ |w (x + t - s) s| ^ p + |w (x - t + s) s| ^ p)
      volume 0 t := by
    have hcont_s : ContinuousOn (fun s ↦ |w (x + t - s) s| ^ p + |w (x - t + s) s| ^ p)
        (Set.Icc 0 t) := by
      have h1 : ContinuousOn (fun s ↦ |w (x + t - s) s| ^ p) (Set.Icc 0 t) :=
        hcont_nl.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
          fun s hs ↦ mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩
      have h2 : ContinuousOn (fun s ↦ |w (x - t + s) s| ^ p) (Set.Icc 0 t) :=
        hcont_nl.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
          fun s hs ↦ mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩
      exact h1.add h2
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact hcont_s.integrableOn_Icc
  have hmono := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
    (μ := volume) (g := fun _ ↦ 2 * B ^ p) fun s hs ↦ by
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 : |w (x + t - s) s| ^ p ≤ B ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (hw_bdd _ s hsT) hp0
      have h2 : |w (x - t + s) s| ^ p ≤ B ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (hw_bdd _ s hsT) hp0
      linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (|w (x + t - s) s| ^ p + |w (x - t + s) s| ^ p)
      ≤ (1 / 2 : ℝ) * (t * (2 * B ^ p)) := mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = B ^ p * t := by ring
    _ ≤ B ^ p * (T + R) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.rpow_nonneg hB p)

end APriori

end Papers.arxiv_2306_07070
