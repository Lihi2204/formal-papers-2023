module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Żaba, "(Nonequilibrium)
   dynamics of diffusion processes with non-conservative drifts", arXiv:2302.10154 (v5),
   https://arxiv.org/abs/2302.10154, DOI: https://doi.org/10.1007/s10955-024-03276-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10154.SchrodingerRemedy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stochastic Accelerations and Euclidean Euler-Nelson Hydrodynamics

Formalizes the stochastic calculus and Euclidean Euler-Nelson hydrodynamic balance equations from
Section 7.3 of `arXiv:2302.10154v5` (Eqs. (114)–(129), under the $\vec{A} \mapsto -\vec{A}$ sign
convention corresponding to $q_c = -1$; cf. Sections 1.1 and 7.1): forward and backward
Nelson-Zambrini stochastic derivatives $D_+$ and $D_-$, stochastic accelerations $D_+ \vec{b}$
and $D_- \vec{b}^*$, the continuity equation, the Euclidean Euler-Nelson hydrodynamic momentum
balance equation including the osmotic pressure term $(\vec{u}\cdot\vec{\nabla})\vec{u} +
\frac{1}{2}\Delta\vec{u} = \vec{\nabla}\overline{Q}$, and non-vacuity witnesses on the magnetic
and isotropic 3D harmonic oscillator ground states.

## Main declarations

- `forwardStochDeriv`, `forwardStochDerivVec`, `backwardStochDeriv`, `backwardStochDerivVec`:
  Nelson-Zambrini forward and backward stochastic derivatives $D_+$ and $D_-$.
- `forwardStochDerivVec_coord_eq_drift`: $(D_+ \vec{X})(\vec{x}, t) = \vec{b}(\vec{x}, t)$.
- `forward_acceleration_eq`, `backward_acceleration_eq`: forward and backward stochastic
  accelerations $D_+ \vec{b} = \vec{b}\times\vec{B} + \frac{1}{2}\vec{\nabla}\times\vec{B} +
  \vec{\nabla}V$ and $D_- \vec{b}^* = \vec{b}^*\times\vec{B} - \frac{1}{2}\vec{\nabla}\times\vec{B}
  + \vec{\nabla}V$.
- `schrodinger_continuity_eq`, `repaired_hydrodynamic_momentum_eq`: continuity equation and
  Euclidean Euler-Nelson momentum equation including $(\vec{u}\cdot\vec{\nabla})\vec{u} +
  \frac{1}{2}\Delta\vec{u} = \vec{\nabla}\overline{Q}$ (matching `arXiv:2302.10154v5`, Eqs. (126)
  and (129), under $\vec{A} \mapsto -\vec{A}$).
- `magnetic_harmonic_satisfies_repaired_momentum_eq`, `harmonic_satisfies_repaired_momentum_eq`:
  joint non-vacuity witnesses on the magnetic and isotropic 3D harmonic oscillator ground states.
- `errata_eq86_missing_osmotic_term`: witness on the 3D harmonic oscillator ground state showing
  that the osmotic pressure term $(\vec{u}\cdot\vec{\nabla})\vec{u} + \frac{1}{2}\Delta\vec{u}$
  (omitted in an earlier `v1` draft and restored as $\vec{\nabla}\overline{Q}$ in
  `arXiv:2302.10154v5`, Eqs. (126) and (129)) is essential for momentum balance.

## Source correspondence

- `main.tex` (`arXiv:2302.10154v5`), Section 7.3 (Eqs. (114)–(129), under the
  $\vec{A} \mapsto -\vec{A}$ sign convention).
-/

public section

namespace Papers.arxiv_2302_10154

/-! ### Internal Calculus Helpers -/

private lemma differentiableAt_partialDeriv_hb {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hpd : partialDeriv i f = fun y ↦ fderiv ℝ f y (stdBasis i) := by
    ext y; exact partialDeriv_def i f y
  rw [hpd]
  exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private lemma differentiableAt_partialDeriv_log_hb {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (hpos : f x ≠ 0) (i : Fin 3) :
    DifferentiableAt ℝ (partialDeriv i (fun z ↦ Real.log (f z))) x := by
  have h1f : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hlog : ∀ᶠ y in nhds x,
      partialDeriv i (fun z ↦ Real.log (f z)) y = partialDeriv i f y * (f y)⁻¹ := by
    have hnb1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
      (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb2 : ∀ᶠ y in nhds x, f y ≠ 0 :=
      (h1f.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
    filter_upwards [hnb1, hnb2] with y hfy hpy
    rw [partialDeriv_log hfy hpy, div_eq_mul_inv]
  exact ((differentiableAt_partialDeriv_hb hf i).mul (h1f.inv hpos)).congr_of_eventuallyEq hlog

private lemma differentiableAt_coord_hb (j : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap).differentiableAt

private lemma partialDeriv_coord_hb (i j : Fin 3) (x : Vec3) :
    partialDeriv i (fun y : Vec3 ↦ y j) x = if j = i then 1 else 0 := by
  have hid : (fun y : Vec3 ↦ y j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap := rfl
  rw [partialDeriv_def, hid, ContinuousLinearMap.fderiv]
  fin_cases i <;> fin_cases j <;> simp

private lemma curl_grad_log_sub_eq_hb {f : Vec3 → ℝ} {A : Vec3 → Vec3} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (hpos : f x ≠ 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x) :
    curl (fun y ↦ grad (fun z ↦ Real.log (f z)) y - A y) x = -curl A x := by
  have hlog_c2 : ContDiffAt ℝ 2 (fun z ↦ Real.log (f z)) x := hf.log hpos
  have hgl (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i (fun z ↦ Real.log (f z))) x :=
    differentiableAt_partialDeriv_log_hb hf hpos i
  have hc (i : Fin 3) :
      (fun y ↦ (grad (fun z ↦ Real.log (f z)) y - A y) i) =
        fun y ↦ partialDeriv i (fun z ↦ Real.log (f z)) y - A y i := by
    ext y; fin_cases i <;> simp [PiLp.sub_apply]
  have hcg := curl_grad_eq_zero hlog_c2
  apply vec3_ext
  · rw [curl_apply_zero, hc 2, hc 1, partialDeriv_sub (hgl 2) hA2, partialDeriv_sub (hgl 1) hA1,
      PiLp.neg_apply, curl_apply_zero]
    have h0 := congr_arg (fun v : Vec3 ↦ v 0) hcg
    simp only [curl_apply_zero, grad_apply_two, grad_apply_one, PiLp.zero_apply] at h0
    linarith
  · rw [curl_apply_one, hc 0, hc 2, partialDeriv_sub (hgl 0) hA0, partialDeriv_sub (hgl 2) hA2,
      PiLp.neg_apply, curl_apply_one]
    have h1 := congr_arg (fun v : Vec3 ↦ v 1) hcg
    simp only [curl_apply_one, grad_apply_zero, grad_apply_two, PiLp.zero_apply] at h1
    linarith
  · rw [curl_apply_two, hc 1, hc 0, partialDeriv_sub (hgl 1) hA1, partialDeriv_sub (hgl 0) hA0,
      PiLp.neg_apply, curl_apply_two]
    have h2 := congr_arg (fun v : Vec3 ↦ v 2) hcg
    simp only [curl_apply_two, grad_apply_one, grad_apply_zero, PiLp.zero_apply] at h2
    linarith

private lemma div_remedyForwardDrift_eq_hb
    {A : Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x)
    (hθx : ContDiffAt ℝ 2 (θ t) x) (hpos : θ t x ≠ 0) :
    div (remedyForwardDrift A θ t) x =
      laplacian (θ t) x / θ t x - ‖grad (θ t) x‖ ^ 2 / θ t x ^ 2 := by
  have hgl (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i (fun z ↦ Real.log (θ t z))) x :=
    differentiableAt_partialDeriv_log_hb hθx hpos i
  have hc (i : Fin 3) :
      (fun y ↦ remedyForwardDrift A θ t y i) =
        fun y ↦ partialDeriv i (fun z ↦ Real.log (θ t z)) y - A y i := by
    ext y; fin_cases i <;> simp [remedyForwardDrift_def, PiLp.sub_apply]
  rw [div_def, laplacian_def, hc 0, hc 1, hc 2,
    partialDeriv_sub (hgl 0) hA0, partialDeriv_sub (hgl 1) hA1, partialDeriv_sub (hgl 2) hA2]
  have hlap := laplacian_log_eq hθx hpos
  rw [laplacian_def, laplacian_def] at hlap
  rw [div_def] at hdivA
  linarith

private lemma div_remedyBackwardDrift_eq_hb
    {A : Vec3 → Vec3} {θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x)
    (hθStarx : ContDiffAt ℝ 2 (θStar t) x) (hposStar : θStar t x ≠ 0) :
    div (remedyBackwardDrift A θStar t) x =
      -(laplacian (θStar t) x / θStar t x - ‖grad (θStar t) x‖ ^ 2 / θStar t x ^ 2) := by
  have hgl (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i (fun z ↦ Real.log (θStar t z))) x :=
    differentiableAt_partialDeriv_log_hb hθStarx hposStar i
  have hc (i : Fin 3) :
      (fun y ↦ remedyBackwardDrift A θStar t y i) =
        fun y ↦ -(partialDeriv i (fun z ↦ Real.log (θStar t z)) y + A y i) := by
    ext y; fin_cases i <;> simp [remedyBackwardDrift_def, PiLp.neg_apply, PiLp.add_apply]
  rw [div_def, laplacian_def, hc 0, hc 1, hc 2,
    partialDeriv_neg, partialDeriv_neg, partialDeriv_neg,
    partialDeriv_add (hgl 0) hA0, partialDeriv_add (hgl 1) hA1, partialDeriv_add (hgl 2) hA2]
  have hlap := laplacian_log_eq hθStarx hposStar
  rw [laplacian_def, laplacian_def] at hlap
  rw [div_def] at hdivA
  linarith

private lemma timeDeriv_eq_fderiv_hb {g : ℝ × Vec3 → ℝ} {t : ℝ} {y : Vec3}
    (hg : ContDiffAt ℝ 2 g (t, y)) :
    deriv (fun s ↦ g (s, y)) t = fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3)) := by
  have hd : HasDerivAt (fun s ↦ g (s, y)) (fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3))) t := by
    simpa [Function.comp_def] using
      (hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)).hasDerivAt)
  exact hd.deriv

private lemma partialDeriv_eq_fderiv_hb {g : ℝ × Vec3 → ℝ} {s : ℝ} {x : Vec3}
    (hg : ContDiffAt ℝ 2 g (s, x)) (i : Fin 3) :
    partialDeriv i (fun y ↦ g (s, y)) x = fderiv ℝ g (s, x) ((0 : ℝ), stdBasis i) := by
  have hf : HasFDerivAt (fun y ↦ g (s, y))
      ((fderiv ℝ g (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x :=
    (hg.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (HasFDerivAt.prodMk (hasFDerivAt_const s x) (hasFDerivAt_id x))
  rw [partialDeriv_def, hf.fderiv]
  simp

private lemma partialDeriv_timeDeriv_comm_hb {η : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hη : ContDiffAt ℝ 2 (Function.uncurry η) (t, x)) (i : Fin 3) :
    partialDeriv i (fun y ↦ deriv (fun s ↦ η s y) t) x =
      deriv (fun s ↦ partialDeriv i (η s) x) t := by
  let g : ℝ × Vec3 → ℝ := Function.uncurry η
  have hsym := hη.isSymmSndFDerivAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) (t, x) :=
    (hη.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnb : ∀ᶠ p in nhds (t, x), ContDiffAt ℝ 2 g p := hη.eventually (by norm_num)
  have heq_y : ∀ᶠ y in nhds x,
      deriv (fun s ↦ η s y) t = fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hnb] with y hy
    exact timeDeriv_eq_fderiv_hb hy
  have heq_s : ∀ᶠ s in nhds t,
      partialDeriv i (η s) x = fderiv ℝ g (s, x) ((0 : ℝ), stdBasis i) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnb] with s hs
    exact partialDeriv_eq_fderiv_hb hs i
  have h1 : partialDeriv i (fun y ↦ deriv (fun s ↦ η s y) t) x =
      fderiv ℝ (fderiv ℝ g) (t, x) ((0 : ℝ), stdBasis i) ((1 : ℝ), (0 : Vec3)) := by
    rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq_y]
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3)))
        (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).comp
          (fderiv ℝ (fderiv ℝ g) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x := by
      have hf1 := hdiff.hasFDerivAt.comp x
        (HasFDerivAt.prodMk (hasFDerivAt_const t x) (hasFDerivAt_id x))
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).hasFDerivAt.comp x hf1
    simp [hcomp.fderiv]
  have h2 : deriv (fun s ↦ partialDeriv i (η s) x) t =
      fderiv ℝ (fderiv ℝ g) (t, x) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), stdBasis i) := by
    rw [Filter.EventuallyEq.deriv_eq heq_s]
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ g (s, x) ((0 : ℝ), stdBasis i))
        (fderiv ℝ (fderiv ℝ g) (t, x) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), stdBasis i)) t := by
      have hd1 : HasDerivAt (fun s ↦ fderiv ℝ g (s, x))
          (fderiv ℝ (fderiv ℝ g) (t, x) ((1 : ℝ), (0 : Vec3))) t := by
        simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt t
          (((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)).hasDerivAt)
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), stdBasis i)).hasFDerivAt.comp_hasDerivAt t hd1
    exact hcomp.deriv
  rw [h1, h2]
  exact hsym.eq ((0 : ℝ), stdBasis i) ((1 : ℝ), (0 : Vec3))

private lemma differentiableAt_time_of_contDiffAt_uncurry {η : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hη : ContDiffAt ℝ 2 (Function.uncurry η) (t, x)) :
    ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun s ↦ η s y) t := by
  have hnb : ∀ᶠ p in nhds (t, x), ContDiffAt ℝ 2 (Function.uncurry η) p :=
    hη.eventually (by norm_num)
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hnb] with y hy
  exact (hy.differentiableAt (by norm_num)).comp (t : ℝ)
    ((differentiableAt_id (𝕜 := ℝ) (x := t)).prodMk (differentiableAt_const (𝕜 := ℝ) (x := t) y))

private lemma contDiffAt_partialDeriv_three_hb {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 3 f x) (i : Fin 3) :
    ContDiffAt ℝ 2 (partialDeriv i f) x := by
  have hpd : partialDeriv i f = fun y ↦ fderiv ℝ f y (stdBasis i) := by
    ext y; exact partialDeriv_def i f y
  rw [hpd]
  exact (hf.fderiv_right (m := 2) le_rfl).clm_apply contDiffAt_const

private lemma contDiffAt_remedyForwardDrift {A : Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ}
    {t : ℝ} {x : Vec3}
    (hA0 : ContDiffAt ℝ 2 (fun y ↦ A y 0) x)
    (hA1 : ContDiffAt ℝ 2 (fun y ↦ A y 1) x)
    (hA2 : ContDiffAt ℝ 2 (fun y ↦ A y 2) x)
    (hθx : ContDiffAt ℝ 3 (θ t) x) (hpos : θ t x ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ 2 (fun y ↦ remedyForwardDrift A θ t y i) x := by
  have hlog : ContDiffAt ℝ 3 (fun y ↦ Real.log (θ t y)) x := hθx.log hpos
  have hc : (fun y ↦ remedyForwardDrift A θ t y i) =
      fun y ↦ partialDeriv i (fun z ↦ Real.log (θ t z)) y - A y i := by
    ext y; fin_cases i <;> simp [remedyForwardDrift_def, PiLp.sub_apply]
  have hAi : ContDiffAt ℝ 2 (fun y ↦ A y i) x := by fin_cases i <;> assumption
  rw [hc]
  exact (contDiffAt_partialDeriv_three_hb hlog i).sub hAi

private lemma contDiffAt_remedyBackwardDrift {A : Vec3 → Vec3} {θStar : ℝ → Vec3 → ℝ}
    {t : ℝ} {x : Vec3}
    (hA0 : ContDiffAt ℝ 2 (fun y ↦ A y 0) x)
    (hA1 : ContDiffAt ℝ 2 (fun y ↦ A y 1) x)
    (hA2 : ContDiffAt ℝ 2 (fun y ↦ A y 2) x)
    (hθStarx : ContDiffAt ℝ 3 (θStar t) x) (hposStar : θStar t x ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ 2 (fun y ↦ remedyBackwardDrift A θStar t y i) x := by
  have hlog : ContDiffAt ℝ 3 (fun y ↦ Real.log (θStar t y)) x := hθStarx.log hposStar
  have hc : (fun y ↦ remedyBackwardDrift A θStar t y i) =
      fun y ↦ -(partialDeriv i (fun z ↦ Real.log (θStar t z)) y + A y i) := by
    ext y; fin_cases i <;> simp [remedyBackwardDrift_def, PiLp.neg_apply, PiLp.add_apply]
  have hAi : ContDiffAt ℝ 2 (fun y ↦ A y i) x := by fin_cases i <;> assumption
  rw [hc]
  exact ((contDiffAt_partialDeriv_three_hb hlog i).add hAi).neg

private lemma deriv_remedyForwardDrift_comm {A : Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ}
    {t : ℝ} {x : Vec3}
    (hθ_joint : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x)) (hpos : θ t x ≠ 0) (i : Fin 3) :
    deriv (fun s ↦ remedyForwardDrift A θ s x i) t =
      partialDeriv i (fun y ↦ deriv (fun s ↦ Real.log (θ s y)) t) x := by
  have hlog_joint : ContDiffAt ℝ 2 (Function.uncurry (fun s y ↦ Real.log (θ s y))) (t, x) :=
    hθ_joint.log hpos
  have hc : (fun s ↦ remedyForwardDrift A θ s x i) =
      fun s ↦ partialDeriv i (fun y ↦ Real.log (θ s y)) x - A x i := by
    ext s; fin_cases i <;> simp [remedyForwardDrift_def, PiLp.sub_apply]
  rw [hc, deriv_sub_const, partialDeriv_timeDeriv_comm_hb hlog_joint i]

private lemma deriv_remedyBackwardDrift_comm {A : Vec3 → Vec3} {θStar : ℝ → Vec3 → ℝ}
    {t : ℝ} {x : Vec3}
    (hθStar_joint : ContDiffAt ℝ 2 (Function.uncurry θStar) (t, x))
    (hposStar : θStar t x ≠ 0) (i : Fin 3) :
    deriv (fun s ↦ remedyBackwardDrift A θStar s x i) t =
      -partialDeriv i (fun y ↦ deriv (fun s ↦ Real.log (θStar s y)) t) x := by
  have hlog_joint : ContDiffAt ℝ 2 (Function.uncurry (fun s y ↦ Real.log (θStar s y))) (t, x) :=
    hθStar_joint.log hposStar
  have hc : (fun s ↦ remedyBackwardDrift A θStar s x i) =
      fun s ↦ -(partialDeriv i (fun y ↦ Real.log (θStar s y)) x + A x i) := by
    ext s; fin_cases i <;> simp [remedyBackwardDrift_def, PiLp.neg_apply, PiLp.add_apply]
  rw [hc, deriv.fun_neg, deriv_add_const, partialDeriv_timeDeriv_comm_hb hlog_joint i]

private lemma differentiableAt_time_remedyForwardDrift {A : Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ}
    {t : ℝ} {x : Vec3}
    (hθ_joint : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x)) (hpos : θ t x ≠ 0) (i : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ remedyForwardDrift A θ s x i) t := by
  have hlog_joint : ContDiffAt ℝ 2 (Function.uncurry (fun s y ↦ Real.log (θ s y))) (t, x) :=
    hθ_joint.log hpos
  have hdiff :
      DifferentiableAt ℝ (fderiv ℝ (Function.uncurry (fun s y ↦ Real.log (θ s y)))) (t, x) :=
    (hlog_joint.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnb : ∀ᶠ p in nhds (t, x),
      ContDiffAt ℝ 2 (Function.uncurry (fun s y ↦ Real.log (θ s y))) p :=
    hlog_joint.eventually (by norm_num)
  have hev_s : ∀ᶠ s in nhds t,
      partialDeriv i (fun y ↦ Real.log (θ s y)) x =
        fderiv ℝ (Function.uncurry (fun r y ↦ Real.log (θ r y))) (s, x)
          ((0 : ℝ), stdBasis i) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnb] with s hs
    exact partialDeriv_eq_fderiv_hb hs i
  have hd_pd : DifferentiableAt ℝ (fun s ↦ partialDeriv i (fun y ↦ Real.log (θ s y)) x) t := by
    have hf1 : DifferentiableAt ℝ
        (fun s ↦ fderiv ℝ (Function.uncurry (fun r y ↦ Real.log (θ r y))) (s, x)
          ((0 : ℝ), stdBasis i)) t :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), stdBasis i)).differentiableAt).comp t
        (hdiff.comp t ((differentiableAt_id).prodMk (differentiableAt_const x)))
    exact hf1.congr_of_eventuallyEq hev_s
  have hc : (fun s ↦ remedyForwardDrift A θ s x i) =
      fun s ↦ partialDeriv i (fun y ↦ Real.log (θ s y)) x - A x i := by
    ext s; fin_cases i <;> simp [remedyForwardDrift_def, PiLp.sub_apply]
  rw [hc]
  exact hd_pd.sub_const _

private lemma differentiableAt_time_remedyBackwardDrift {A : Vec3 → Vec3} {θStar : ℝ → Vec3 → ℝ}
    {t : ℝ} {x : Vec3}
    (hθStar_joint : ContDiffAt ℝ 2 (Function.uncurry θStar) (t, x))
    (hposStar : θStar t x ≠ 0) (i : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ remedyBackwardDrift A θStar s x i) t := by
  have hlog_joint : ContDiffAt ℝ 2 (Function.uncurry (fun s y ↦ Real.log (θStar s y))) (t, x) :=
    hθStar_joint.log hposStar
  have hdiff : DifferentiableAt ℝ
      (fderiv ℝ (Function.uncurry (fun s y ↦ Real.log (θStar s y)))) (t, x) :=
    (hlog_joint.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnb : ∀ᶠ p in nhds (t, x),
      ContDiffAt ℝ 2 (Function.uncurry (fun s y ↦ Real.log (θStar s y))) p :=
    hlog_joint.eventually (by norm_num)
  have hev_s : ∀ᶠ s in nhds t,
      partialDeriv i (fun y ↦ Real.log (θStar s y)) x =
        fderiv ℝ (Function.uncurry (fun r y ↦ Real.log (θStar r y))) (s, x)
          ((0 : ℝ), stdBasis i) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnb] with s hs
    exact partialDeriv_eq_fderiv_hb hs i
  have hd_pd :
      DifferentiableAt ℝ (fun s ↦ partialDeriv i (fun y ↦ Real.log (θStar s y)) x) t := by
    have hf1 : DifferentiableAt ℝ
        (fun s ↦ fderiv ℝ (Function.uncurry (fun r y ↦ Real.log (θStar r y))) (s, x)
          ((0 : ℝ), stdBasis i)) t :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), stdBasis i)).differentiableAt).comp t
        (hdiff.comp t ((differentiableAt_id).prodMk (differentiableAt_const x)))
    exact hf1.congr_of_eventuallyEq hev_s
  have hc : (fun s ↦ remedyBackwardDrift A θStar s x i) =
      fun s ↦ -(partialDeriv i (fun y ↦ Real.log (θStar s y)) x + A x i) := by
    ext s; fin_cases i <;> simp [remedyBackwardDrift_def, PiLp.neg_apply, PiLp.add_apply]
  rw [hc]
  exact (hd_pd.add_const _).neg

/-! ### Forward and Backward Stochastic Derivatives and Accelerations -/

/-- Nelson-Zambrini forward stochastic derivative
$(D_+ f)(\vec{x}, t) = \partial_t f(\vec{x}, t) +
(\vec{b}(\vec{x}, t)\cdot\vec{\nabla})f(\vec{x}, t) + \frac{1}{2}\Delta f(\vec{x}, t)$. -/
noncomputable def forwardStochDeriv (b : ℝ → Vec3 → Vec3) (f : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : ℝ :=
  deriv (fun s ↦ f s x) t + inner ℝ (b t x) (grad (f t) x) + (1 / 2) * laplacian (f t) x

theorem forwardStochDeriv_def (b : ℝ → Vec3 → Vec3) (f : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    forwardStochDeriv b f t x =
      deriv (fun s ↦ f s x) t + inner ℝ (b t x) (grad (f t) x) +
        (1 / 2) * laplacian (f t) x := by rfl

/-- Componentwise forward stochastic derivative $(D_+ \vec{g})(\vec{x}, t)$. -/
noncomputable def forwardStochDerivVec (b g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Vec3 :=
  vec3
    (forwardStochDeriv b (fun s y ↦ g s y 0) t x)
    (forwardStochDeriv b (fun s y ↦ g s y 1) t x)
    (forwardStochDeriv b (fun s y ↦ g s y 2) t x)

@[simp]
theorem forwardStochDerivVec_apply_zero (b g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    forwardStochDerivVec b g t x 0 = forwardStochDeriv b (fun s y ↦ g s y 0) t x :=
  vec3_apply_zero _ _ _

@[simp]
theorem forwardStochDerivVec_apply_one (b g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    forwardStochDerivVec b g t x 1 = forwardStochDeriv b (fun s y ↦ g s y 1) t x :=
  vec3_apply_one _ _ _

@[simp]
theorem forwardStochDerivVec_apply_two (b g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    forwardStochDerivVec b g t x 2 = forwardStochDeriv b (fun s y ↦ g s y 2) t x :=
  vec3_apply_two _ _ _

/-- Nelson-Zambrini backward stochastic derivative
$(D_- f)(\vec{x}, t) = \partial_t f(\vec{x}, t) +
(\vec{b}^*(\vec{x}, t)\cdot\vec{\nabla})f(\vec{x}, t) - \frac{1}{2}\Delta f(\vec{x}, t)$. -/
noncomputable def backwardStochDeriv (bStar : ℝ → Vec3 → Vec3) (f : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : ℝ :=
  deriv (fun s ↦ f s x) t + inner ℝ (bStar t x) (grad (f t) x) - (1 / 2) * laplacian (f t) x

theorem backwardStochDeriv_def (bStar : ℝ → Vec3 → Vec3) (f : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    backwardStochDeriv bStar f t x =
      deriv (fun s ↦ f s x) t + inner ℝ (bStar t x) (grad (f t) x) -
        (1 / 2) * laplacian (f t) x := by rfl

/-- Componentwise backward stochastic derivative $(D_- \vec{g})(\vec{x}, t)$. -/
noncomputable def backwardStochDerivVec (bStar g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Vec3 :=
  vec3
    (backwardStochDeriv bStar (fun s y ↦ g s y 0) t x)
    (backwardStochDeriv bStar (fun s y ↦ g s y 1) t x)
    (backwardStochDeriv bStar (fun s y ↦ g s y 2) t x)

@[simp]
theorem backwardStochDerivVec_apply_zero (bStar g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    backwardStochDerivVec bStar g t x 0 = backwardStochDeriv bStar (fun s y ↦ g s y 0) t x :=
  vec3_apply_zero _ _ _

@[simp]
theorem backwardStochDerivVec_apply_one (bStar g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    backwardStochDerivVec bStar g t x 1 = backwardStochDeriv bStar (fun s y ↦ g s y 1) t x :=
  vec3_apply_one _ _ _

@[simp]
theorem backwardStochDerivVec_apply_two (bStar g : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    backwardStochDerivVec bStar g t x 2 = backwardStochDeriv bStar (fun s y ↦ g s y 2) t x :=
  vec3_apply_two _ _ _

/-- Applying $D_+$ to the spatial coordinate field $\vec{X}(\vec{x}, t) = \vec{x}$ recovers the
forward drift: $(D_+ \vec{X})(\vec{x}, t) = \vec{b}(\vec{x}, t)$. -/
theorem forwardStochDerivVec_coord_eq_drift (b : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    forwardStochDerivVec b (fun _ y ↦ y) t x = b t x := by
  have hc (i : Fin 3) :
      forwardStochDeriv b (fun _ (y : Vec3) ↦ y i) t x = b t x i := by
    have hgrad_c : grad (fun y : Vec3 ↦ y i) x = stdBasis i := by
      apply vec3_ext
      · fin_cases i <;> simp [grad_apply_zero, partialDeriv_coord_hb]
      · fin_cases i <;> simp [grad_apply_one, partialDeriv_coord_hb]
      · fin_cases i <;> simp [grad_apply_two, partialDeriv_coord_hb]
    have hlap_c : laplacian (fun y : Vec3 ↦ y i) x = 0 := by
      have hconst (j : Fin 3) :
          partialDeriv j (fun y : Vec3 ↦ y i) = fun _ ↦ if i = j then 1 else 0 := by
        ext y; simp [partialDeriv_coord_hb]
      rw [laplacian_def, hconst 0, hconst 1, hconst 2]
      simp
    rw [forwardStochDeriv_def, deriv_const, zero_add, hgrad_c, hlap_c, mul_zero, add_zero]
    fin_cases i <;> simp [inner_eq_coord]
  apply vec3_ext
  · rw [forwardStochDerivVec_apply_zero]; exact hc 0
  · rw [forwardStochDerivVec_apply_one]; exact hc 1
  · rw [forwardStochDerivVec_apply_two]; exact hc 2

private lemma log_forward_hamilton_jacobi
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {θ : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x)
    (hθx : ContDiffAt ℝ 2 (θ t) x)
    (hθt : DifferentiableAt ℝ (fun s ↦ θ s x) t)
    (hpos : θ t x ≠ 0)
    (hpdeθ : deriv (fun s ↦ θ s x) t = dressedEuclHamMinus A V (θ t) x) :
    deriv (fun s ↦ Real.log (θ s x)) t =
      -(1 / 2) * div (remedyForwardDrift A θ t) x -
        (1 / 2) * ‖remedyForwardDrift A θ t x‖ ^ 2 + V x := by
  have h1θ : DifferentiableAt ℝ (θ t) x := hθx.differentiableAt (by norm_num)
  have hlogt : deriv (fun s ↦ Real.log (θ s x)) t = deriv (fun s ↦ θ s x) t / θ t x := by
    have hcomp : HasDerivAt (fun s ↦ Real.log (θ s x)) ((θ t x)⁻¹ * deriv (fun s ↦ θ s x) t) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hpos).comp t hθt.hasDerivAt
    rw [hcomp.deriv, div_eq_inv_mul]
  rw [hlogt, hpdeθ, dressedEuclHamMinus_def, hdivA,
    div_remedyForwardDrift_eq_hb hdivA hA0 hA1 hA2 hθx hpos,
    remedyForwardDrift_eq_inv_grad h1θ hpos]
  simp only [inner_eq_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    grad_apply_zero, grad_apply_one, grad_apply_two, normSq_eq_coord]
  field_simp [hpos]
  ring

private lemma log_backward_hamilton_jacobi
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x)
    (hθStarx : ContDiffAt ℝ 2 (θStar t) x)
    (hθStart : DifferentiableAt ℝ (fun s ↦ θStar s x) t)
    (hposStar : θStar t x ≠ 0)
    (hpdeθStar : deriv (fun s ↦ θStar s x) t = -dressedEuclHamPlus A V (θStar t) x) :
    deriv (fun s ↦ Real.log (θStar s x)) t =
      -(1 / 2) * div (remedyBackwardDrift A θStar t) x +
        (1 / 2) * ‖remedyBackwardDrift A θStar t x‖ ^ 2 - V x := by
  have h1θ : DifferentiableAt ℝ (θStar t) x := hθStarx.differentiableAt (by norm_num)
  have hlogt : deriv (fun s ↦ Real.log (θStar s x)) t =
      deriv (fun s ↦ θStar s x) t / θStar t x := by
    have hcomp : HasDerivAt (fun s ↦ Real.log (θStar s x))
        ((θStar t x)⁻¹ * deriv (fun s ↦ θStar s x) t) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hposStar).comp t hθStart.hasDerivAt
    rw [hcomp.deriv, div_eq_inv_mul]
  rw [hlogt, hpdeθStar, dressedEuclHamPlus_def, hdivA,
    div_remedyBackwardDrift_eq_hb hdivA hA0 hA1 hA2 hθStarx hposStar,
    remedyBackwardDrift_eq_neg_inv_grad h1θ hposStar]
  simp only [inner_eq_coord, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    grad_apply_zero, grad_apply_one, grad_apply_two, normSq_eq_coord]
  field_simp [hposStar]
  ring

/-- Forward acceleration identity (Section 7.3, Eq. (117) of `arXiv:2302.10154v5`, under the
$\vec{A} \mapsto -\vec{A}$ sign convention): when $\vec{\nabla}\cdot\vec{A} = 0$, $\theta > 0$,
and $\partial_t\theta = H\theta$, the forward acceleration satisfies
$D_+ \vec{b} = \vec{b}\times\vec{B} + \frac{1}{2}\vec{\nabla}\times\vec{B} + \vec{\nabla}V$
with $\vec{B} = \vec{\nabla}\times\vec{A}$. -/
theorem forward_acceleration_eq
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {θ : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : ∀ y, div A y = 0)
    (hA0 : ContDiffAt ℝ 2 (fun y ↦ A y 0) x)
    (hA1 : ContDiffAt ℝ 2 (fun y ↦ A y 1) x)
    (hA2 : ContDiffAt ℝ 2 (fun y ↦ A y 2) x)
    (hV : DifferentiableAt ℝ V x)
    (hθ_joint : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x))
    (hθx : ContDiffAt ℝ 3 (θ t) x)
    (hpos : θ t x ≠ 0)
    (hpdeθ : ∀ᶠ y in nhds x, deriv (fun s ↦ θ s y) t = dressedEuclHamMinus A V (θ t) y) :
    forwardStochDerivVec (remedyForwardDrift A θ) (remedyForwardDrift A θ) t x =
      cross (remedyForwardDrift A θ t x) (curl A x) +
        (1 / 2 : ℝ) • curl (curl A) x + grad V x := by
  let b := remedyForwardDrift A θ t
  have hθx2 : ContDiffAt ℝ 2 (θ t) x := hθx.of_le (by norm_num)
  have hθt := differentiableAt_time_of_contDiffAt_uncurry hθ_joint
  have hcomm_t := deriv_remedyForwardDrift_comm (A := A) hθ_joint hpos
  have hb0 := contDiffAt_remedyForwardDrift hA0 hA1 hA2 hθx hpos 0
  have hb1 := contDiffAt_remedyForwardDrift hA0 hA1 hA2 hθx hpos 1
  have hb2 := contDiffAt_remedyForwardDrift hA0 hA1 hA2 hθx hpos 2
  have h1θ : DifferentiableAt ℝ (θ t) x := hθx2.differentiableAt (by norm_num)
  have h1b0 : DifferentiableAt ℝ (fun y ↦ b y 0) x := hb0.differentiableAt (by norm_num)
  have h1b1 : DifferentiableAt ℝ (fun y ↦ b y 1) x := hb1.differentiableAt (by norm_num)
  have h1b2 : DifferentiableAt ℝ (fun y ↦ b y 2) x := hb2.differentiableAt (by norm_num)
  have hhj_ev : ∀ᶠ y in nhds x,
      deriv (fun s ↦ Real.log (θ s y)) t =
        -(1 / 2) * div b y - (1 / 2) * ‖b y‖ ^ 2 + V y := by
    have hnb_θ : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (θ t) y := hθx2.eventually (by norm_num)
    have hnb_pos : ∀ᶠ y in nhds x, θ t y ≠ 0 :=
      (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
    have hnb_A0 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ A z 0) y :=
      (hA0.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb_A1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ A z 1) y :=
      (hA1.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb_A2 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ A z 2) y :=
      (hA2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hnb_θ, hnb_pos, hnb_A0, hnb_A1, hnb_A2, hθt, hpdeθ] with
      y hyθ hypos hyA0 hyA1 hyA2 hyθt hypde
    exact log_forward_hamilton_jacobi (hdivA y) hyA0 hyA1 hyA2 hyθ hyθt hypos hypde
  have hdiv_b_diff : DifferentiableAt ℝ (div b) x := by
    have hdiv : div b = fun y ↦
        partialDeriv 0 (fun z ↦ b z 0) y +
          partialDeriv 1 (fun z ↦ b z 1) y +
          partialDeriv 2 (fun z ↦ b z 2) y := by
      ext y; exact div_def b y
    rw [hdiv]
    exact ((differentiableAt_partialDeriv_hb hb0 0).add
      (differentiableAt_partialDeriv_hb hb1 1)).add (differentiableAt_partialDeriv_hb hb2 2)
  have hnorm_b_diff : DifferentiableAt ℝ (fun y ↦ ‖b y‖ ^ 2) x := by
    have hnorm : (fun y ↦ ‖b y‖ ^ 2) = fun y ↦ (b y 0) ^ 2 + (b y 1) ^ 2 + (b y 2) ^ 2 := by
      ext y; exact normSq_eq_coord (b y)
    rw [hnorm]
    exact (((h1b0.pow 2).add (h1b1.pow 2)).add (h1b2.pow 2))
  have hgrad_hj : grad (fun y ↦ deriv (fun s ↦ Real.log (θ s y)) t) x =
      -(1 / 2 : ℝ) • grad (div b) x - (1 / 2 : ℝ) • grad (fun y ↦ ‖b y‖ ^ 2) x + grad V x := by
    have heq : fderiv ℝ (fun y ↦ deriv (fun s ↦ Real.log (θ s y)) t) x =
        fderiv ℝ (fun y ↦ -(1 / 2) * div b y - (1 / 2) * ‖b y‖ ^ 2 + V y) x :=
      Filter.EventuallyEq.fderiv_eq hhj_ev
    have hd_rhs (i : Fin 3) :
        partialDeriv i (fun y ↦ -(1 / 2) * div b y - (1 / 2) * ‖b y‖ ^ 2 + V y) x =
          -(1 / 2) * partialDeriv i (div b) x -
            (1 / 2) * partialDeriv i (fun y ↦ ‖b y‖ ^ 2) x + partialDeriv i V x := by
      rw [partialDeriv_add
            (f := fun y ↦ -(1 / 2) * div b y - (1 / 2) * ‖b y‖ ^ 2) (g := V)
            (((differentiableAt_const _).mul hdiv_b_diff).sub
              ((differentiableAt_const _).mul hnorm_b_diff)) hV,
          partialDeriv_sub
            (f := fun y ↦ -(1 / 2) * div b y) (g := fun y ↦ (1 / 2) * ‖b y‖ ^ 2)
            ((differentiableAt_const _).mul hdiv_b_diff)
            ((differentiableAt_const _).mul hnorm_b_diff),
          partialDeriv_const_mul _ hdiv_b_diff, partialDeriv_const_mul _ hnorm_b_diff]
    apply vec3_ext
    · rw [grad_apply_zero, partialDeriv_def, heq, ← partialDeriv_def, hd_rhs 0]
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_zero]
    · rw [grad_apply_one, partialDeriv_def, heq, ← partialDeriv_def, hd_rhs 1]
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_one]
    · rw [grad_apply_two, partialDeriv_def, heq, ← partialDeriv_def, hd_rhs 2]
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_two]
  have hlap_b := vecLaplacian_eq_grad_div_sub_curl_curl hb0 hb1 hb2
  have hnorm_b := grad_normSq_half h1b0 h1b1 h1b2
  have hev_curl : ∀ᶠ y in nhds x, curl b y = -curl A y := by
    have hnb_θ : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (θ t) y := hθx2.eventually (by norm_num)
    have hnb_pos : ∀ᶠ y in nhds x, θ t y ≠ 0 :=
      (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
    have hnb_A0 : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (fun z ↦ A z 0) y := hA0.eventually (by norm_num)
    have hnb_A1 : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (fun z ↦ A z 1) y := hA1.eventually (by norm_num)
    have hnb_A2 : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (fun z ↦ A z 2) y := hA2.eventually (by norm_num)
    filter_upwards [hnb_θ, hnb_pos, hnb_A0, hnb_A1, hnb_A2] with y hyθ hypos hyA0 hyA1 hyA2
    have hbg : b = fun z ↦ grad (fun w ↦ Real.log (θ t w)) z - A z := by
      funext z; exact remedyForwardDrift_def A θ t z
    rw [hbg]
    exact curl_grad_log_sub_eq_hb hyθ hypos (hyA0.differentiableAt (by norm_num))
      (hyA1.differentiableAt (by norm_num)) (hyA2.differentiableAt (by norm_num))
  have hcurl_b : curl b x = -curl A x := hev_curl.self_of_nhds
  have hcurl_curl_b : curl (curl b) x = -curl (curl A) x := by
    have hev_c (i : Fin 3) : ∀ᶠ y in nhds x, curl b y i = -curl A y i :=
      hev_curl.mono fun y hy ↦ by rw [hy]; rfl
    have hpd_c (i j : Fin 3) :
        partialDeriv i (fun y ↦ curl b y j) x = -partialDeriv i (fun y ↦ curl A y j) x := by
      rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq (hev_c j), ← partialDeriv_def,
        partialDeriv_neg]
    apply vec3_ext
    · simp only [curl_apply_zero, PiLp.neg_apply, hpd_c]; ring
    · simp only [curl_apply_one, PiLp.neg_apply, hpd_c]; ring
    · simp only [curl_apply_two, PiLp.neg_apply, hpd_c]; ring
  have hcross_b : cross (b x) (curl b x) = -cross (b x) (curl A x) := by
    rw [hcurl_b]
    apply vec3_ext <;> simp <;> ring
  apply vec3_ext
  · have hdt := hcomm_t 0
    have hhj0 := congr_arg (fun v : Vec3 ↦ v 0) hgrad_hj
    have hlap0 := congr_arg (fun v : Vec3 ↦ v 0) hlap_b
    have hnorm0 := congr_arg (fun v : Vec3 ↦ v 0) hnorm_b
    have hcc0 := congr_arg (fun v : Vec3 ↦ v 0) hcurl_curl_b
    have hcr0 := congr_arg (fun v : Vec3 ↦ v 0) hcross_b
    simp only [grad_apply_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, vecLaplacian_apply_zero, advect_apply_zero] at hhj0 hlap0 hnorm0 hcc0 hcr0
    rw [forwardStochDerivVec_apply_zero, forwardStochDeriv_def, hdt]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_zero]
    change _ + inner ℝ (b x) (grad (fun y ↦ b y 0) x) + (1 / 2) * laplacian (fun y ↦ b y 0) x = _
    dsimp only [b] at *
    linarith
  · have hdt := hcomm_t 1
    have hhj1 := congr_arg (fun v : Vec3 ↦ v 1) hgrad_hj
    have hlap1 := congr_arg (fun v : Vec3 ↦ v 1) hlap_b
    have hnorm1 := congr_arg (fun v : Vec3 ↦ v 1) hnorm_b
    have hcc1 := congr_arg (fun v : Vec3 ↦ v 1) hcurl_curl_b
    have hcr1 := congr_arg (fun v : Vec3 ↦ v 1) hcross_b
    simp only [grad_apply_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, vecLaplacian_apply_one, advect_apply_one] at hhj1 hlap1 hnorm1 hcc1 hcr1
    rw [forwardStochDerivVec_apply_one, forwardStochDeriv_def, hdt]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_one]
    change _ + inner ℝ (b x) (grad (fun y ↦ b y 1) x) + (1 / 2) * laplacian (fun y ↦ b y 1) x = _
    dsimp only [b] at *
    linarith
  · have hdt := hcomm_t 2
    have hhj2 := congr_arg (fun v : Vec3 ↦ v 2) hgrad_hj
    have hlap2 := congr_arg (fun v : Vec3 ↦ v 2) hlap_b
    have hnorm2 := congr_arg (fun v : Vec3 ↦ v 2) hnorm_b
    have hcc2 := congr_arg (fun v : Vec3 ↦ v 2) hcurl_curl_b
    have hcr2 := congr_arg (fun v : Vec3 ↦ v 2) hcross_b
    simp only [grad_apply_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, vecLaplacian_apply_two, advect_apply_two] at hhj2 hlap2 hnorm2 hcc2 hcr2
    rw [forwardStochDerivVec_apply_two, forwardStochDeriv_def, hdt]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_two]
    change _ + inner ℝ (b x) (grad (fun y ↦ b y 2) x) + (1 / 2) * laplacian (fun y ↦ b y 2) x = _
    dsimp only [b] at *
    linarith

/-- Backward acceleration identity (Section 7.3, Eq. (119) of `arXiv:2302.10154v5`, under the
$\vec{A} \mapsto -\vec{A}$ sign convention): when $\vec{\nabla}\cdot\vec{A} = 0$, $\theta^* > 0$,
and $\partial_t\theta^* = -H^*\theta^*$, the backward acceleration satisfies
$D_- \vec{b}^* = \vec{b}^*\times\vec{B} - \frac{1}{2}\vec{\nabla}\times\vec{B} + \vec{\nabla}V$
with $\vec{B} = \vec{\nabla}\times\vec{A}$. -/
theorem backward_acceleration_eq
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : ∀ y, div A y = 0)
    (hA0 : ContDiffAt ℝ 2 (fun y ↦ A y 0) x)
    (hA1 : ContDiffAt ℝ 2 (fun y ↦ A y 1) x)
    (hA2 : ContDiffAt ℝ 2 (fun y ↦ A y 2) x)
    (hV : DifferentiableAt ℝ V x)
    (hθStar_joint : ContDiffAt ℝ 2 (Function.uncurry θStar) (t, x))
    (hθStarx : ContDiffAt ℝ 3 (θStar t) x)
    (hposStar : θStar t x ≠ 0)
    (hpdeθStar : ∀ᶠ y in nhds x,
      deriv (fun s ↦ θStar s y) t = -dressedEuclHamPlus A V (θStar t) y) :
    backwardStochDerivVec (remedyBackwardDrift A θStar) (remedyBackwardDrift A θStar) t x =
      cross (remedyBackwardDrift A θStar t x) (curl A x) -
        (1 / 2 : ℝ) • curl (curl A) x + grad V x := by
  let bStar := remedyBackwardDrift A θStar t
  have hθStarx2 : ContDiffAt ℝ 2 (θStar t) x := hθStarx.of_le (by norm_num)
  have hθStart := differentiableAt_time_of_contDiffAt_uncurry hθStar_joint
  have hcomm_t := deriv_remedyBackwardDrift_comm (A := A) hθStar_joint hposStar
  have hb0 := contDiffAt_remedyBackwardDrift hA0 hA1 hA2 hθStarx hposStar 0
  have hb1 := contDiffAt_remedyBackwardDrift hA0 hA1 hA2 hθStarx hposStar 1
  have hb2 := contDiffAt_remedyBackwardDrift hA0 hA1 hA2 hθStarx hposStar 2
  have h1θ : DifferentiableAt ℝ (θStar t) x := hθStarx2.differentiableAt (by norm_num)
  have h1b0 : DifferentiableAt ℝ (fun y ↦ bStar y 0) x := hb0.differentiableAt (by norm_num)
  have h1b1 : DifferentiableAt ℝ (fun y ↦ bStar y 1) x := hb1.differentiableAt (by norm_num)
  have h1b2 : DifferentiableAt ℝ (fun y ↦ bStar y 2) x := hb2.differentiableAt (by norm_num)
  have hhj_ev : ∀ᶠ y in nhds x,
      deriv (fun s ↦ Real.log (θStar s y)) t =
        -(1 / 2) * div bStar y + (1 / 2) * ‖bStar y‖ ^ 2 - V y := by
    have hnb_θ : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (θStar t) y := hθStarx2.eventually (by norm_num)
    have hnb_pos : ∀ᶠ y in nhds x, θStar t y ≠ 0 :=
      (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hposStar
    have hnb_A0 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ A z 0) y :=
      (hA0.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb_A1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ A z 1) y :=
      (hA1.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb_A2 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ A z 2) y :=
      (hA2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hnb_θ, hnb_pos, hnb_A0, hnb_A1, hnb_A2, hθStart, hpdeθStar] with
      y hyθ hypos hyA0 hyA1 hyA2 hyθt hypde
    exact log_backward_hamilton_jacobi (hdivA y) hyA0 hyA1 hyA2 hyθ hyθt hypos hypde
  have hdiv_b_diff : DifferentiableAt ℝ (div bStar) x := by
    have hdiv : div bStar = fun y ↦
        partialDeriv 0 (fun z ↦ bStar z 0) y +
          partialDeriv 1 (fun z ↦ bStar z 1) y +
          partialDeriv 2 (fun z ↦ bStar z 2) y := by
      ext y; exact div_def bStar y
    rw [hdiv]
    exact ((differentiableAt_partialDeriv_hb hb0 0).add
      (differentiableAt_partialDeriv_hb hb1 1)).add (differentiableAt_partialDeriv_hb hb2 2)
  have hnorm_b_diff : DifferentiableAt ℝ (fun y ↦ ‖bStar y‖ ^ 2) x := by
    have hnorm : (fun y ↦ ‖bStar y‖ ^ 2) =
        fun y ↦ (bStar y 0) ^ 2 + (bStar y 1) ^ 2 + (bStar y 2) ^ 2 := by
      ext y; exact normSq_eq_coord (bStar y)
    rw [hnorm]
    exact (((h1b0.pow 2).add (h1b1.pow 2)).add (h1b2.pow 2))
  have hgrad_hj : grad (fun y ↦ deriv (fun s ↦ Real.log (θStar s y)) t) x =
      -(1 / 2 : ℝ) • grad (div bStar) x +
        (1 / 2 : ℝ) • grad (fun y ↦ ‖bStar y‖ ^ 2) x - grad V x := by
    have heq : fderiv ℝ (fun y ↦ deriv (fun s ↦ Real.log (θStar s y)) t) x =
        fderiv ℝ (fun y ↦ -(1 / 2) * div bStar y + (1 / 2) * ‖bStar y‖ ^ 2 - V y) x :=
      Filter.EventuallyEq.fderiv_eq hhj_ev
    have hd_rhs (i : Fin 3) :
        partialDeriv i (fun y ↦ -(1 / 2) * div bStar y + (1 / 2) * ‖bStar y‖ ^ 2 - V y) x =
          -(1 / 2) * partialDeriv i (div bStar) x +
            (1 / 2) * partialDeriv i (fun y ↦ ‖bStar y‖ ^ 2) x - partialDeriv i V x := by
      rw [partialDeriv_sub
            (f := fun y ↦ -(1 / 2) * div bStar y + (1 / 2) * ‖bStar y‖ ^ 2) (g := V)
            (((differentiableAt_const _).mul hdiv_b_diff).add
              ((differentiableAt_const _).mul hnorm_b_diff)) hV,
          partialDeriv_add
            (f := fun y ↦ -(1 / 2) * div bStar y) (g := fun y ↦ (1 / 2) * ‖bStar y‖ ^ 2)
            ((differentiableAt_const _).mul hdiv_b_diff)
            ((differentiableAt_const _).mul hnorm_b_diff),
          partialDeriv_const_mul _ hdiv_b_diff, partialDeriv_const_mul _ hnorm_b_diff]
    apply vec3_ext
    · rw [grad_apply_zero, partialDeriv_def, heq, ← partialDeriv_def, hd_rhs 0]
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_zero]
    · rw [grad_apply_one, partialDeriv_def, heq, ← partialDeriv_def, hd_rhs 1]
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_one]
    · rw [grad_apply_two, partialDeriv_def, heq, ← partialDeriv_def, hd_rhs 2]
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_two]
  have hlap_b := vecLaplacian_eq_grad_div_sub_curl_curl hb0 hb1 hb2
  have hnorm_b := grad_normSq_half h1b0 h1b1 h1b2
  have hev_curl : ∀ᶠ y in nhds x, curl bStar y = -curl A y := by
    have hnb_θ : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (θStar t) y := hθStarx2.eventually (by norm_num)
    have hnb_pos : ∀ᶠ y in nhds x, θStar t y ≠ 0 :=
      (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hposStar
    have hnb_A0 : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (fun z ↦ A z 0) y := hA0.eventually (by norm_num)
    have hnb_A1 : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (fun z ↦ A z 1) y := hA1.eventually (by norm_num)
    have hnb_A2 : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (fun z ↦ A z 2) y := hA2.eventually (by norm_num)
    filter_upwards [hnb_θ, hnb_pos, hnb_A0, hnb_A1, hnb_A2] with y hyθ hypos hyA0 hyA1 hyA2
    have hbg : bStar = fun z ↦ -(grad (fun w ↦ Real.log (θStar t w)) z - (fun w ↦ -A w) z) := by
      ext z
      dsimp [bStar]
      rw [remedyBackwardDrift_def]
      simp
    have hneg_curl : curl (fun w ↦ -A w) y = -curl A y := by
      apply vec3_ext
      · simp [curl_apply_zero, PiLp.neg_apply, partialDeriv_neg]; ring
      · simp [curl_apply_one, PiLp.neg_apply, partialDeriv_neg]; ring
      · simp [curl_apply_two, PiLp.neg_apply, partialDeriv_neg]; ring
    have hnegA0 : DifferentiableAt ℝ (fun z ↦ (fun w ↦ -A w) z 0) y :=
      (hyA0.differentiableAt (by norm_num)).fun_neg
    have hnegA1 : DifferentiableAt ℝ (fun z ↦ (fun w ↦ -A w) z 1) y :=
      (hyA1.differentiableAt (by norm_num)).fun_neg
    have hnegA2 : DifferentiableAt ℝ (fun z ↦ (fun w ↦ -A w) z 2) y :=
      (hyA2.differentiableAt (by norm_num)).fun_neg
    have hpos_curl := curl_grad_log_sub_eq_hb hyθ hypos hnegA0 hnegA1 hnegA2
    rw [hneg_curl, neg_neg] at hpos_curl
    have hc_neg : ∀ F : Vec3 → Vec3, curl (fun z ↦ -F z) y = -curl F y := by
      intro F
      apply vec3_ext
      · simp [curl_apply_zero, PiLp.neg_apply, partialDeriv_neg]; ring
      · simp [curl_apply_one, PiLp.neg_apply, partialDeriv_neg]; ring
      · simp [curl_apply_two, PiLp.neg_apply, partialDeriv_neg]; ring
    rw [hbg, hc_neg, hpos_curl]
  have hcurl_b : curl bStar x = -curl A x := hev_curl.self_of_nhds
  have hcurl_curl_b : curl (curl bStar) x = -curl (curl A) x := by
    have hev_c (i : Fin 3) : ∀ᶠ y in nhds x, curl bStar y i = -curl A y i :=
      hev_curl.mono fun y hy ↦ by rw [hy]; rfl
    have hpd_c (i j : Fin 3) :
        partialDeriv i (fun y ↦ curl bStar y j) x = -partialDeriv i (fun y ↦ curl A y j) x := by
      rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq (hev_c j), ← partialDeriv_def,
        partialDeriv_neg]
    apply vec3_ext
    · simp only [curl_apply_zero, PiLp.neg_apply, hpd_c]; ring
    · simp only [curl_apply_one, PiLp.neg_apply, hpd_c]; ring
    · simp only [curl_apply_two, PiLp.neg_apply, hpd_c]; ring
  have hcross_b : cross (bStar x) (curl bStar x) = -cross (bStar x) (curl A x) := by
    rw [hcurl_b]
    apply vec3_ext <;> simp <;> ring
  apply vec3_ext
  · have hdt := hcomm_t 0
    have hhj0 := congr_arg (fun v : Vec3 ↦ v 0) hgrad_hj
    have hlap0 := congr_arg (fun v : Vec3 ↦ v 0) hlap_b
    have hnorm0 := congr_arg (fun v : Vec3 ↦ v 0) hnorm_b
    have hcc0 := congr_arg (fun v : Vec3 ↦ v 0) hcurl_curl_b
    have hcr0 := congr_arg (fun v : Vec3 ↦ v 0) hcross_b
    simp only [grad_apply_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, vecLaplacian_apply_zero, advect_apply_zero] at hhj0 hlap0 hnorm0 hcc0 hcr0
    rw [backwardStochDerivVec_apply_zero, backwardStochDeriv_def, hdt]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_zero]
    change -_ + inner ℝ (bStar x) (grad (fun y ↦ bStar y 0) x) -
      (1 / 2) * laplacian (fun y ↦ bStar y 0) x = _
    dsimp only [bStar] at *
    linarith
  · have hdt := hcomm_t 1
    have hhj1 := congr_arg (fun v : Vec3 ↦ v 1) hgrad_hj
    have hlap1 := congr_arg (fun v : Vec3 ↦ v 1) hlap_b
    have hnorm1 := congr_arg (fun v : Vec3 ↦ v 1) hnorm_b
    have hcc1 := congr_arg (fun v : Vec3 ↦ v 1) hcurl_curl_b
    have hcr1 := congr_arg (fun v : Vec3 ↦ v 1) hcross_b
    simp only [grad_apply_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, vecLaplacian_apply_one, advect_apply_one] at hhj1 hlap1 hnorm1 hcc1 hcr1
    rw [backwardStochDerivVec_apply_one, backwardStochDeriv_def, hdt]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_one]
    change -_ + inner ℝ (bStar x) (grad (fun y ↦ bStar y 1) x) -
      (1 / 2) * laplacian (fun y ↦ bStar y 1) x = _
    dsimp only [bStar] at *
    linarith
  · have hdt := hcomm_t 2
    have hhj2 := congr_arg (fun v : Vec3 ↦ v 2) hgrad_hj
    have hlap2 := congr_arg (fun v : Vec3 ↦ v 2) hlap_b
    have hnorm2 := congr_arg (fun v : Vec3 ↦ v 2) hnorm_b
    have hcc2 := congr_arg (fun v : Vec3 ↦ v 2) hcurl_curl_b
    have hcr2 := congr_arg (fun v : Vec3 ↦ v 2) hcross_b
    simp only [grad_apply_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, vecLaplacian_apply_two, advect_apply_two] at hhj2 hlap2 hnorm2 hcc2 hcr2
    rw [backwardStochDerivVec_apply_two, backwardStochDeriv_def, hdt]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply_two]
    change -_ + inner ℝ (bStar x) (grad (fun y ↦ bStar y 2) x) -
      (1 / 2) * laplacian (fun y ↦ bStar y 2) x = _
    dsimp only [bStar] at *
    linarith

/-! ### Continuity Equation and Repaired Euler-Nelson Hydrodynamic Momentum Equation -/

/-- Continuity equation (Section 7.3, Eqs. (114) and (129) of `arXiv:2302.10154v5`):
$\partial_t \rho(\vec{x}, t) = -\vec{\nabla}\cdot(\rho(\vec{x}, t)\vec{v}(\vec{x}, t))$. -/
theorem schrodinger_continuity_eq
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {θ θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : div A x = 0)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x)
    (hθx : ContDiffAt ℝ 2 (θ t) x)
    (hθStarx : ContDiffAt ℝ 2 (θStar t) x)
    (hθt : DifferentiableAt ℝ (fun s ↦ θ s x) t)
    (hθStart : DifferentiableAt ℝ (fun s ↦ θStar s x) t)
    (hpos : θ t x ≠ 0) (hposStar : θStar t x ≠ 0)
    (hpdeθ : deriv (fun s ↦ θ s x) t = dressedEuclHamMinus A V (θ t) x)
    (hpdeθStar : deriv (fun s ↦ θStar s x) t = -dressedEuclHamPlus A V (θStar t) x) :
    deriv (fun s ↦ schrodingerDensity θ θStar s x) t =
      -div (fun y ↦ schrodingerDensity θ θStar t y •
        currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t y) x := by
  have hfp := schrodingerDensity_solves_fokkerPlanck hdivA hA0 hA1 hA2 hθx hθStarx hθt hθStart
    hpos hpdeθ hpdeθStar
  have h1θ : DifferentiableAt ℝ (θ t) x := hθx.differentiableAt (by norm_num)
  have h1θStar : DifferentiableAt ℝ (θStar t) x := hθStarx.differentiableAt (by norm_num)
  have hdθ := differentiableAt_partialDeriv_hb hθx
  have hdθStar := differentiableAt_partialDeriv_hb hθStarx
  have hdens_fn : schrodingerDensity θ θStar t = fun y ↦ θ t y * θStar t y := by
    ext y; exact schrodingerDensity_apply θ θStar t y
  have hflux_eq : ∀ᶠ y in nhds x,
      (fun z ↦ schrodingerDensity θ θStar t z • remedyForwardDrift A θ t z) y =
        (fun z ↦ schrodingerDensity θ θStar t z •
          currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t z +
            (1 / 2 : ℝ) • grad (schrodingerDensity θ θStar t) z) y := by
    have hnb_θ : ∀ᶠ y in nhds x, DifferentiableAt ℝ (θ t) y :=
      (hθx.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb_θStar : ∀ᶠ y in nhds x, DifferentiableAt ℝ (θStar t) y :=
      (hθStarx.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hnb_pos : ∀ᶠ y in nhds x, θ t y ≠ 0 :=
      (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
    have hnb_posStar : ∀ᶠ y in nhds x, θStar t y ≠ 0 :=
      (h1θStar.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hposStar
    filter_upwards [hnb_θ, hnb_θStar, hnb_pos, hnb_posStar] with y hyθ hyθStar hypos hyposStar
    apply vec3_ext
    · simp only [schrodingerDensity_apply, currentVelocity_def,
        remedyForwardDrift_eq_inv_grad hyθ hypos,
        remedyBackwardDrift_eq_neg_inv_grad hyθStar hyposStar,
        PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        grad_apply_zero]
      rw [hdens_fn, partialDeriv_mul hyθ hyθStar]
      field_simp [hypos, hyposStar]
      ring
    · simp only [schrodingerDensity_apply, currentVelocity_def,
        remedyForwardDrift_eq_inv_grad hyθ hypos,
        remedyBackwardDrift_eq_neg_inv_grad hyθStar hyposStar,
        PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        grad_apply_one]
      rw [hdens_fn, partialDeriv_mul hyθ hyθStar]
      field_simp [hypos, hyposStar]
      ring
    · simp only [schrodingerDensity_apply, currentVelocity_def,
        remedyForwardDrift_eq_inv_grad hyθ hypos,
        remedyBackwardDrift_eq_neg_inv_grad hyθStar hyposStar,
        PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        grad_apply_two]
      rw [hdens_fn, partialDeriv_mul hyθ hyθStar]
      field_simp [hypos, hyposStar]
      ring
  have hdiv_flux :
      div (fun y ↦ schrodingerDensity θ θStar t y • remedyForwardDrift A θ t y) x =
        div (fun y ↦ schrodingerDensity θ θStar t y •
          currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t y) x +
          (1 / 2) * laplacian (schrodingerDensity θ θStar t) x := by
    have heq_c (i : Fin 3) :
        fderiv ℝ (fun y ↦ (schrodingerDensity θ θStar t y • remedyForwardDrift A θ t y) i) x =
          fderiv ℝ (fun y ↦ (schrodingerDensity θ θStar t y •
            currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t y) i +
              ((1 / 2 : ℝ) • grad (schrodingerDensity θ θStar t) y) i) x :=
      Filter.EventuallyEq.fderiv_eq (hflux_eq.mono fun y hy ↦ congr_arg (fun v : Vec3 ↦ v i) hy)
    have hv_diff (i : Fin 3) :
        DifferentiableAt ℝ (fun y ↦ (schrodingerDensity θ θStar t y •
          currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t y) i) x := by
      have hlog_v : ∀ᶠ y in nhds x,
          (schrodingerDensity θ θStar t y •
            currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t y) i =
            (1 / 2) * (partialDeriv i (θ t) y * θStar t y - θ t y * partialDeriv i (θStar t) y) -
              θ t y * θStar t y * A y i := by
        have hnb_θ : ∀ᶠ y in nhds x, DifferentiableAt ℝ (θ t) y :=
          (hθx.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
        have hnb_θStar : ∀ᶠ y in nhds x, DifferentiableAt ℝ (θStar t) y :=
          (hθStarx.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
        have hnb_pos : ∀ᶠ y in nhds x, θ t y ≠ 0 :=
          (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
        have hnb_posStar : ∀ᶠ y in nhds x, θStar t y ≠ 0 :=
          (h1θStar.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hposStar
        filter_upwards [hnb_θ, hnb_θStar, hnb_pos, hnb_posStar] with y hyθ hyθStar hypos hyposStar
        simp only [schrodingerDensity_apply, currentVelocity_def,
          remedyForwardDrift_eq_inv_grad hyθ hypos,
          remedyBackwardDrift_eq_neg_inv_grad hyθStar hyposStar,
          PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul, grad_apply]
        field_simp [hypos, hyposStar]
        ring
      have hAi : DifferentiableAt ℝ (fun y ↦ A y i) x := by fin_cases i <;> assumption
      exact (((differentiableAt_const _).mul
        (((hdθ i).mul h1θStar).sub (h1θ.mul (hdθStar i)))).sub
          ((h1θ.mul h1θStar).mul hAi)).congr_of_eventuallyEq hlog_v
    have hg_diff (i : Fin 3) :
        DifferentiableAt ℝ (fun y ↦ ((1 / 2 : ℝ) • grad (schrodingerDensity θ θStar t) y) i) x := by
      have hc : (fun y ↦ ((1 / 2 : ℝ) • grad (schrodingerDensity θ θStar t) y) i) =
          fun y ↦ (1 / 2) * partialDeriv i (schrodingerDensity θ θStar t) y := by
        ext y; simp [PiLp.smul_apply, smul_eq_mul, grad_apply]
      rw [hc, hdens_fn]
      exact (differentiableAt_const _).mul (differentiableAt_partialDeriv_hb (hθx.mul hθStarx) i)
    have hlap_d (i : Fin 3) :
        partialDeriv i (fun y ↦ ((1 / 2 : ℝ) • grad (schrodingerDensity θ θStar t) y) i) x =
          (1 / 2) * partialDeriv i (partialDeriv i (schrodingerDensity θ θStar t)) x := by
      have hc : (fun y ↦ ((1 / 2 : ℝ) • grad (schrodingerDensity θ θStar t) y) i) =
          fun y ↦ (1 / 2) * partialDeriv i (schrodingerDensity θ θStar t) y := by
        ext y; simp [PiLp.smul_apply, smul_eq_mul, grad_apply]
      rw [hc, hdens_fn,
        partialDeriv_const_mul _ (differentiableAt_partialDeriv_hb (hθx.mul hθStarx) i)]
    have hterm (i : Fin 3) :
        partialDeriv i (fun y ↦ (schrodingerDensity θ θStar t y • remedyForwardDrift A θ t y) i) x =
          partialDeriv i (fun y ↦ (schrodingerDensity θ θStar t y •
            currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t y) i) x +
            (1 / 2) * partialDeriv i (partialDeriv i (schrodingerDensity θ θStar t)) x := by
      rw [partialDeriv_def, heq_c i, ← partialDeriv_def,
        partialDeriv_add (hv_diff i) (hg_diff i), hlap_d i]
    rw [div_def, div_def, laplacian_def, hterm 0, hterm 1, hterm 2]
    ring
  rw [hfp, hdiv_flux]
  ring

/-- Euclidean Euler-Nelson hydrodynamic momentum equation (Section 7.3, Eqs. (126) and (129) of
`arXiv:2302.10154v5`, under the $\vec{A} \mapsto -\vec{A}$ sign convention, where
$\vec{\nabla}\overline{Q} = (\vec{u}\cdot\vec{\nabla})\vec{u} + \frac{1}{2}\Delta\vec{u}$):
$\partial_t\vec{v} + (\vec{v}\cdot\vec{\nabla})\vec{v} + (\vec{u}\cdot\vec{\nabla})\vec{u} +
\frac{1}{2}\Delta\vec{u} = \vec{v}\times\vec{B} + \vec{\nabla}V$. -/
theorem repaired_hydrodynamic_momentum_eq
    {A : Vec3 → Vec3} {V : Vec3 → ℝ} {θ θStar : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hdivA : ∀ y, div A y = 0)
    (hA0 : ContDiffAt ℝ 2 (fun y ↦ A y 0) x)
    (hA1 : ContDiffAt ℝ 2 (fun y ↦ A y 1) x)
    (hA2 : ContDiffAt ℝ 2 (fun y ↦ A y 2) x)
    (hV : DifferentiableAt ℝ V x)
    (hθ_joint : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x))
    (hθx : ContDiffAt ℝ 3 (θ t) x)
    (hpos : θ t x ≠ 0)
    (hpdeθ : ∀ᶠ y in nhds x, deriv (fun s ↦ θ s y) t = dressedEuclHamMinus A V (θ t) y)
    (hθStar_joint : ContDiffAt ℝ 2 (Function.uncurry θStar) (t, x))
    (hθStarx : ContDiffAt ℝ 3 (θStar t) x)
    (hposStar : θStar t x ≠ 0)
    (hpdeθStar : ∀ᶠ y in nhds x,
      deriv (fun s ↦ θStar s y) t = -dressedEuclHamPlus A V (θStar t) y) :
    vec3
        (deriv (fun s ↦
          currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) s x 0) t)
        (deriv (fun s ↦
          currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) s x 1) t)
        (deriv (fun s ↦
          currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) s x 2) t) +
      advect (currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t)
        (currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t) x +
      advect (osmoticVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t)
        (osmoticVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t) x +
      (1 / 2 : ℝ) • vecLaplacian
        (osmoticVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t) x =
      cross (currentVelocity (remedyForwardDrift A θ) (remedyBackwardDrift A θStar) t x)
        (curl A x) + grad V x := by
  let b := remedyForwardDrift A θ
  let bStar := remedyBackwardDrift A θStar
  let v := currentVelocity b bStar
  let u := osmoticVelocity b bStar
  have hfwd := forward_acceleration_eq hdivA hA0 hA1 hA2 hV hθ_joint hθx hpos hpdeθ
  have hbwd := backward_acceleration_eq hdivA hA0 hA1 hA2 hV hθStar_joint hθStarx hposStar hpdeθStar
  have hb_c2 (i : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ b t y i) x :=
    contDiffAt_remedyForwardDrift hA0 hA1 hA2 hθx hpos i
  have hbStar_c2 (i : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ bStar t y i) x :=
    contDiffAt_remedyBackwardDrift hA0 hA1 hA2 hθStarx hposStar i
  have hvt (i : Fin 3) :
      deriv (fun s ↦ v s x i) t =
        (1 / 2) * (deriv (fun s ↦ b s x i) t + deriv (fun s ↦ bStar s x i) t) := by
    have hdb := differentiableAt_time_remedyForwardDrift (A := A) hθ_joint hpos i
    have hdbS := differentiableAt_time_remedyBackwardDrift (A := A) hθStar_joint hposStar i
    have heq : (fun s ↦ v s x i) = fun s ↦ (1 / 2) * (b s x i + bStar s x i) := by
      ext s; simp [v, currentVelocity_def]; ring
    have hsum_deriv : HasDerivAt (fun s ↦ b s x i + bStar s x i)
        (deriv (fun s ↦ b s x i) t + deriv (fun s ↦ bStar s x i) t) t :=
      hdb.hasDerivAt.add hdbS.hasDerivAt
    rw [heq, deriv_const_mul (1 / 2) (hdb.fun_add hdbS), hsum_deriv.deriv]
  have hgrad_v (i : Fin 3) :
      grad (fun y ↦ v t y i) x =
        (1 / 2 : ℝ) • (grad (fun y ↦ b t y i) x + grad (fun y ↦ bStar t y i) x) := by
    have h1b := (hb_c2 i).differentiableAt (by norm_num)
    have h1bS := (hbStar_c2 i).differentiableAt (by norm_num)
    have heq : (fun y ↦ v t y i) = fun y ↦ (1 / 2) * (b t y i + bStar t y i) := by
      ext y; simp [v, currentVelocity_def]; ring
    apply vec3_ext
    · rw [grad_apply_zero, heq,
        partialDeriv_const_mul (1 / 2) (h1b.fun_add h1bS),
        partialDeriv_add (f := fun y ↦ b t y i) (g := fun y ↦ bStar t y i) h1b h1bS]
      simp [grad_apply_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    · rw [grad_apply_one, heq,
        partialDeriv_const_mul (1 / 2) (h1b.fun_add h1bS),
        partialDeriv_add (f := fun y ↦ b t y i) (g := fun y ↦ bStar t y i) h1b h1bS]
      simp [grad_apply_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    · rw [grad_apply_two, heq,
        partialDeriv_const_mul (1 / 2) (h1b.fun_add h1bS),
        partialDeriv_add (f := fun y ↦ b t y i) (g := fun y ↦ bStar t y i) h1b h1bS]
      simp [grad_apply_two, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hgrad_u (i : Fin 3) :
      grad (fun y ↦ u t y i) x =
        (1 / 2 : ℝ) • (grad (fun y ↦ b t y i) x - grad (fun y ↦ bStar t y i) x) := by
    have h1b := (hb_c2 i).differentiableAt (by norm_num)
    have h1bS := (hbStar_c2 i).differentiableAt (by norm_num)
    have heq : (fun y ↦ u t y i) = fun y ↦ (1 / 2) * (b t y i - bStar t y i) := by
      ext y; simp [u, osmoticVelocity_def]
    apply vec3_ext
    · rw [grad_apply_zero, heq,
        partialDeriv_const_mul (1 / 2) (h1b.fun_sub h1bS),
        partialDeriv_sub (f := fun y ↦ b t y i) (g := fun y ↦ bStar t y i) h1b h1bS]
      simp [grad_apply_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    · rw [grad_apply_one, heq,
        partialDeriv_const_mul (1 / 2) (h1b.fun_sub h1bS),
        partialDeriv_sub (f := fun y ↦ b t y i) (g := fun y ↦ bStar t y i) h1b h1bS]
      simp [grad_apply_one, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    · rw [grad_apply_two, heq,
        partialDeriv_const_mul (1 / 2) (h1b.fun_sub h1bS),
        partialDeriv_sub (f := fun y ↦ b t y i) (g := fun y ↦ bStar t y i) h1b h1bS]
      simp [grad_apply_two, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hlap_u (i : Fin 3) :
      laplacian (fun y ↦ u t y i) x =
        (1 / 2) * (laplacian (fun y ↦ b t y i) x - laplacian (fun y ↦ bStar t y i) x) := by
    have hdiff_c2 : ContDiffAt ℝ 2 (fun y ↦ b t y i - bStar t y i) x :=
      (hb_c2 i).sub (hbStar_c2 i)
    have heq : (fun y ↦ u t y i) = fun y ↦ (1 / 2) * (b t y i - bStar t y i) := by
      ext y; simp [u, osmoticVelocity_def]
    have hterm (k : Fin 3) :
        partialDeriv k (partialDeriv k (fun y ↦ (1 / 2) * (b t y i - bStar t y i))) x =
          (1 / 2) * (partialDeriv k (partialDeriv k (fun y ↦ b t y i)) x -
            partialDeriv k (partialDeriv k (fun y ↦ bStar t y i)) x) := by
      have hev1 : ∀ᶠ y in nhds x,
          partialDeriv k (fun z ↦ (1 / 2) * (b t z i - bStar t z i)) y =
            (1 / 2) * partialDeriv k (fun z ↦ b t z i - bStar t z i) y := by
        have hnb : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ b t z i - bStar t z i) y :=
          (hdiff_c2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
        filter_upwards [hnb] with y hy
        exact partialDeriv_const_mul _ hy
      have hev2 : ∀ᶠ y in nhds x,
          partialDeriv k (fun z ↦ b t z i - bStar t z i) y =
            partialDeriv k (fun z ↦ b t z i) y - partialDeriv k (fun z ↦ bStar t z i) y := by
        have hnb1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ b t z i) y :=
          ((hb_c2 i).eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
        have hnb2 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ bStar t z i) y :=
          ((hbStar_c2 i).eventually (by norm_num)).mono fun y hy ↦
            hy.differentiableAt (by norm_num)
        filter_upwards [hnb1, hnb2] with y hy1 hy2
        exact partialDeriv_sub hy1 hy2
      rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq hev1, ← partialDeriv_def,
        partialDeriv_const_mul _ (differentiableAt_partialDeriv_hb hdiff_c2 k),
        partialDeriv_def, Filter.EventuallyEq.fderiv_eq hev2, ← partialDeriv_def,
        partialDeriv_sub (differentiableAt_partialDeriv_hb (hb_c2 i) k)
          (differentiableAt_partialDeriv_hb (hbStar_c2 i) k)]
    rw [heq, laplacian_def, laplacian_def, laplacian_def, hterm 0, hterm 1, hterm 2]
    ring
  apply vec3_ext
  · have hf0 : forwardStochDerivVec b b t x 0 =
        (cross (b t x) (curl A x) + (1 / 2 : ℝ) • curl (curl A) x + grad V x) 0 :=
      congr_arg (fun w : Vec3 ↦ w 0) hfwd
    have hb0 : backwardStochDerivVec bStar bStar t x 0 =
        (cross (bStar t x) (curl A x) - (1 / 2 : ℝ) • curl (curl A) x + grad V x) 0 :=
      congr_arg (fun w : Vec3 ↦ w 0) hbwd
    rw [forwardStochDerivVec_apply_zero, forwardStochDeriv_def] at hf0
    rw [backwardStochDerivVec_apply_zero, backwardStochDeriv_def] at hb0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_apply_zero,
      advect_apply_zero, vecLaplacian_apply_zero]
    rw [hvt 0, hgrad_v 0, hgrad_u 0, hlap_u 0]
    simp only [currentVelocity_def, osmoticVelocity_def, inner_eq_coord, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero, grad_apply_zero,
      grad_apply_one, grad_apply_two] at hf0 hb0 ⊢
    linarith
  · have hf1 : forwardStochDerivVec b b t x 1 =
        (cross (b t x) (curl A x) + (1 / 2 : ℝ) • curl (curl A) x + grad V x) 1 :=
      congr_arg (fun w : Vec3 ↦ w 1) hfwd
    have hb1 : backwardStochDerivVec bStar bStar t x 1 =
        (cross (bStar t x) (curl A x) - (1 / 2 : ℝ) • curl (curl A) x + grad V x) 1 :=
      congr_arg (fun w : Vec3 ↦ w 1) hbwd
    rw [forwardStochDerivVec_apply_one, forwardStochDeriv_def] at hf1
    rw [backwardStochDerivVec_apply_one, backwardStochDeriv_def] at hb1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_apply_one,
      advect_apply_one, vecLaplacian_apply_one]
    rw [hvt 1, hgrad_v 1, hgrad_u 1, hlap_u 1]
    simp only [currentVelocity_def, osmoticVelocity_def, inner_eq_coord, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_one, grad_apply_zero,
      grad_apply_one, grad_apply_two] at hf1 hb1 ⊢
    linarith
  · have hf2 : forwardStochDerivVec b b t x 2 =
        (cross (b t x) (curl A x) + (1 / 2 : ℝ) • curl (curl A) x + grad V x) 2 :=
      congr_arg (fun w : Vec3 ↦ w 2) hfwd
    have hb2 : backwardStochDerivVec bStar bStar t x 2 =
        (cross (bStar t x) (curl A x) - (1 / 2 : ℝ) • curl (curl A) x + grad V x) 2 :=
      congr_arg (fun w : Vec3 ↦ w 2) hbwd
    rw [forwardStochDerivVec_apply_two, forwardStochDeriv_def] at hf2
    rw [backwardStochDerivVec_apply_two, backwardStochDeriv_def] at hb2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_apply_two,
      advect_apply_two, vecLaplacian_apply_two]
    rw [hvt 2, hgrad_v 2, hgrad_u 2, hlap_u 2]
    simp only [currentVelocity_def, osmoticVelocity_def, inner_eq_coord, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_two, grad_apply_zero,
      grad_apply_one, grad_apply_two] at hf2 hb2 ⊢
    linarith

/-! ### Non-Vacuity Witnesses and Necessity of the Osmotic Pressure Term -/

/-- Witness showing the necessity of the osmotic pressure term
$(\vec{u}\cdot\vec{\nabla})\vec{u} + \frac{1}{2}\Delta\vec{u} = \vec{\nabla}\overline{Q}$ in the
hydrodynamic momentum equation (omitted in an earlier `v1` draft of Section 7 and included as
$\vec{\nabla}\overline{Q}$ in `arXiv:2302.10154v5`, Eqs. (126) and (129)): on the 3D harmonic
oscillator ground state ($\vec{A} = \vec{0}$, $\vec{B} = \vec{0}$,
$V(\vec{x}) = \frac{1}{2}\|\vec{x}\|^2$), the current velocity is $\vec{v} = \vec{0}$, so
$\partial_t\vec{v} + (\vec{v}\cdot\vec{\nabla})\vec{v} = \vec{0} \ne \vec{x} =
\vec{v}\times\vec{B} + \vec{\nabla}V$ at $\vec{x}_0 = (1, 0, 0)$, whereas including
$(\vec{u}\cdot\vec{\nabla})\vec{u} + \frac{1}{2}\Delta\vec{u} = \vec{x}_0$ balances both sides
identically. -/
theorem errata_eq86_missing_osmotic_term :
    let A : Vec3 → Vec3 := fun _ ↦ 0
    let V : Vec3 → ℝ := harmonicPotential
    let v := currentVelocity (remedyForwardDrift A harmonicTheta)
      (remedyBackwardDrift A harmonicThetaStar)
    let u := osmoticVelocity (remedyForwardDrift A harmonicTheta)
      (remedyBackwardDrift A harmonicThetaStar)
    let x₀ : Vec3 := vec3 1 0 0
    (vec3
        (deriv (fun s ↦ v s x₀ 0) 0)
        (deriv (fun s ↦ v s x₀ 1) 0)
        (deriv (fun s ↦ v s x₀ 2) 0) +
      advect (v 0) (v 0) x₀ ≠
      cross (v 0 x₀) (curl A x₀) + grad V x₀) ∧
    (vec3
        (deriv (fun s ↦ v s x₀ 0) 0)
        (deriv (fun s ↦ v s x₀ 1) 0)
        (deriv (fun s ↦ v s x₀ 2) 0) +
      advect (v 0) (v 0) x₀ +
      advect (u 0) (u 0) x₀ + (1 / 2 : ℝ) • vecLaplacian (u 0) x₀ =
      cross (v 0 x₀) (curl A x₀) + grad V x₀) := by
  intro A V v u x₀
  have hv_zero : ∀ s y, v s y = 0 := fun s y ↦ (harmonic_velocities_eq s y).1
  have hu_eq : ∀ y, u 0 y = -y := fun y ↦ (harmonic_velocities_eq 0 y).2
  have hdt_v : ∀ i : Fin 3, deriv (fun s ↦ v s x₀ i) 0 = 0 := by
    intro i
    have hc : (fun s ↦ v s x₀ i) = fun _ ↦ (0 : ℝ) := by ext s; simp [hv_zero]
    rw [hc, deriv_const]
  have hadv_v : advect (v 0) (v 0) x₀ = 0 := by
    apply vec3_ext <;> simp [hv_zero]
  have hcross_v : cross (v 0 x₀) (curl A x₀) = 0 := by
    apply vec3_ext <;> simp [hv_zero]
  have hgrad_V : grad V x₀ = x₀ := by
    have hnorm : V =
        fun y : Vec3 ↦ (1 / 2) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) := by
      ext y; simp only [V, harmonicPotential_apply]; rw [normSq_eq_coord]
    have hcoord := fun j ↦ differentiableAt_coord_hb j x₀
    have hsum_diff :
        DifferentiableAt ℝ (fun y : Vec3 ↦ (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) x₀ :=
      (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)
    have hpd (i : Fin 3) : partialDeriv i V x₀ = x₀ i := by
      rw [hnorm,
        partialDeriv_const_mul (1 / 2) hsum_diff,
        partialDeriv_add (f := fun y : Vec3 ↦ (y 0) ^ 2 + (y 1) ^ 2) (g := fun y : Vec3 ↦ (y 2) ^ 2)
          (((hcoord 0).pow 2).add ((hcoord 1).pow 2)) ((hcoord 2).pow 2),
        partialDeriv_add (f := fun y : Vec3 ↦ (y 0) ^ 2) (g := fun y : Vec3 ↦ (y 1) ^ 2)
          ((hcoord 0).pow 2) ((hcoord 1).pow 2),
        partialDeriv_sq (hcoord 0), partialDeriv_sq (hcoord 1), partialDeriv_sq (hcoord 2),
        partialDeriv_coord_hb i 0 x₀, partialDeriv_coord_hb i 1 x₀, partialDeriv_coord_hb i 2 x₀]
      fin_cases i <;> simp
    apply vec3_ext
    · simp [grad_apply_zero, hpd 0]
    · simp [grad_apply_one, hpd 1]
    · simp [grad_apply_two, hpd 2]
  have hu_pd (i j : Fin 3) (y : Vec3) :
      partialDeriv i (fun w : Vec3 ↦ u 0 w j) y = if j = i then -1 else 0 := by
    have heq : (fun w : Vec3 ↦ u 0 w j) = fun w : Vec3 ↦ -w j := by ext w; simp [hu_eq]
    rw [heq, partialDeriv_neg, partialDeriv_coord_hb]
    split_ifs <;> ring
  have hadv_u : advect (u 0) (u 0) x₀ = x₀ := by
    apply vec3_ext
    · rw [advect_apply_zero, inner_eq_coord, grad_apply_zero, grad_apply_one, grad_apply_two,
        hu_pd 0 0 x₀, hu_pd 1 0 x₀, hu_pd 2 0 x₀]
      simp [hu_eq]
    · rw [advect_apply_one, inner_eq_coord, grad_apply_zero, grad_apply_one, grad_apply_two,
        hu_pd 0 1 x₀, hu_pd 1 1 x₀, hu_pd 2 1 x₀]
      simp [hu_eq]
    · rw [advect_apply_two, inner_eq_coord, grad_apply_zero, grad_apply_one, grad_apply_two,
        hu_pd 0 2 x₀, hu_pd 1 2 x₀, hu_pd 2 2 x₀]
      simp [hu_eq]
  have hlap_u : vecLaplacian (u 0) x₀ = 0 := by
    have hpd2 (i j : Fin 3) : partialDeriv i (partialDeriv i (fun y : Vec3 ↦ u 0 y j)) x₀ = 0 := by
      have hconst : partialDeriv i (fun y : Vec3 ↦ u 0 y j) = fun _ ↦ if j = i then -1 else 0 := by
        ext y; exact hu_pd i j y
      rw [hconst, partialDeriv_const]
    apply vec3_ext
    · simp [vecLaplacian_apply_zero, laplacian_def, hpd2 0 0, hpd2 1 0, hpd2 2 0]
    · simp [vecLaplacian_apply_one, laplacian_def, hpd2 0 1, hpd2 1 1, hpd2 2 1]
    · simp [vecLaplacian_apply_two, laplacian_def, hpd2 0 2, hpd2 1 2, hpd2 2 2]
  refine ⟨?_, ?_⟩
  · rw [hdt_v 0, hdt_v 1, hdt_v 2, hadv_v, hcross_v, hgrad_V, vec3_zero, zero_add, zero_add]
    intro heq
    have h0 := congr_arg (fun w : Vec3 ↦ w 0) heq
    simp [x₀] at h0
  · rw [hdt_v 0, hdt_v 1, hdt_v 2, hadv_v, hadv_u, hlap_u, hcross_v, hgrad_V, vec3_zero,
      smul_zero, add_zero, zero_add, zero_add]

/-- Joint non-vacuity witness on the nonconservative magnetic 3D harmonic oscillator ground
state: for every magnetic field strength $B \in \mathbb{R}$ (with rotational vector potential
$\vec{A}(\vec{x}) = \frac{B}{2}(-x_2, x_1, 0)$, $\vec{\nabla}\times\vec{A} = (0, 0, B)$) and
confining potential $V(\vec{x}) = \frac{1}{2}(\|\vec{x}\|^2 + \|\vec{A}(\vec{x})\|^2)$, the
ground-state pair $(\theta, \theta^*, V, \vec{A})$ satisfies every regularity, positivity, and
Schrödinger-heat PDE hypothesis of `repaired_hydrodynamic_momentum_eq` globally on
$\mathbb{R} \times \mathbb{R}^3$. -/
theorem magnetic_harmonic_satisfies_repaired_momentum_eq (B t : ℝ) (x : Vec3) :
    let A : Vec3 → Vec3 := fun y ↦ vec3 ((B / 2) * (-y 1)) ((B / 2) * y 0) 0
    let V : Vec3 → ℝ := fun y ↦ (1 / 2) * (‖y‖ ^ 2 + ‖A y‖ ^ 2)
    let v := currentVelocity (remedyForwardDrift A harmonicTheta)
      (remedyBackwardDrift A harmonicThetaStar)
    let u := osmoticVelocity (remedyForwardDrift A harmonicTheta)
      (remedyBackwardDrift A harmonicThetaStar)
    vec3
        (deriv (fun s ↦ v s x 0) t)
        (deriv (fun s ↦ v s x 1) t)
        (deriv (fun s ↦ v s x 2) t) +
      advect (v t) (v t) x +
      advect (u t) (u t) x +
      (1 / 2 : ℝ) • vecLaplacian (u t) x =
      cross (v t x) (curl A x) + grad V x := by
  intro A V v u
  have hc_c3 (j : Fin 3) : ContDiff ℝ 3 (fun y : Vec3 ↦ y j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap).contDiff
  have hnorm_c3 : ContDiff ℝ 3 (fun y : Vec3 ↦ ‖y‖ ^ 2) := by
    have hnorm : (fun y : Vec3 ↦ ‖y‖ ^ 2) = fun y : Vec3 ↦ (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
      ext y; exact normSq_eq_coord y
    rw [hnorm]
    exact (((hc_c3 0).pow 2).add ((hc_c3 1).pow 2)).add ((hc_c3 2).pow 2)
  have hA0_eq : (fun y : Vec3 ↦ A y 0) = fun y ↦ (-B / 2) * y 1 := by
    ext y; simp [A]; ring
  have hA1_eq : (fun y : Vec3 ↦ A y 1) = fun y ↦ (B / 2) * y 0 := by
    ext y; simp [A]
  have hA2_eq : (fun y : Vec3 ↦ A y 2) = fun _ ↦ (0 : ℝ) := by
    ext y; simp [A]
  have hAnorm_c3 : ContDiff ℝ 3 (fun y : Vec3 ↦ ‖A y‖ ^ 2) := by
    have hnorm : (fun y : Vec3 ↦ ‖A y‖ ^ 2) =
        fun y : Vec3 ↦ ((-B / 2) * y 1) ^ 2 + ((B / 2) * y 0) ^ 2 := by
      ext y; simp [A, normSq_vec3]; ring
    rw [hnorm]
    exact ((contDiff_const.mul (hc_c3 1)).pow 2).add ((contDiff_const.mul (hc_c3 0)).pow 2)
  have hθ_c3 : ContDiff ℝ 3 (harmonicTheta t) := by
    have hfun : harmonicTheta t = fun y : Vec3 ↦
        Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖y‖ ^ 2 / 2 + (3 / 2) * t) := by
      ext y; exact harmonicTheta_apply t y
    rw [hfun]
    exact contDiff_const.mul (((hnorm_c3.neg.div_const 2).add contDiff_const).exp)
  have hθStar_c3 : ContDiff ℝ 3 (harmonicThetaStar t) := by
    have hfun : harmonicThetaStar t = fun y : Vec3 ↦
        Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖y‖ ^ 2 / 2 - (3 / 2) * t) := by
      ext y; exact harmonicThetaStar_apply t y
    rw [hfun]
    exact contDiff_const.mul (((hnorm_c3.neg.div_const 2).sub contDiff_const).exp)
  have hθ_joint : ContDiff ℝ 2 (Function.uncurry harmonicTheta) := by
    have hnorm_p : ContDiff ℝ 2 (fun p : ℝ × Vec3 ↦ ‖p.2‖ ^ 2) :=
      (hnorm_c3.of_le (by norm_num)).comp contDiff_snd
    have hfun : Function.uncurry harmonicTheta = fun p : ℝ × Vec3 ↦
        Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖p.2‖ ^ 2 / 2 + (3 / 2) * p.1) := by
      ext p; exact harmonicTheta_apply p.1 p.2
    rw [hfun]
    exact contDiff_const.mul
      (((hnorm_p.neg.div_const 2).add (contDiff_const.mul contDiff_fst)).exp)
  have hθStar_joint : ContDiff ℝ 2 (Function.uncurry harmonicThetaStar) := by
    have hnorm_p : ContDiff ℝ 2 (fun p : ℝ × Vec3 ↦ ‖p.2‖ ^ 2) :=
      (hnorm_c3.of_le (by norm_num)).comp contDiff_snd
    have hfun : Function.uncurry harmonicThetaStar = fun p : ℝ × Vec3 ↦
        Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖p.2‖ ^ 2 / 2 - (3 / 2) * p.1) := by
      ext p; exact harmonicThetaStar_apply p.1 p.2
    rw [hfun]
    exact contDiff_const.mul
      (((hnorm_p.neg.div_const 2).sub (contDiff_const.mul contDiff_fst)).exp)
  have hθ_pos : ∀ s y, 0 < harmonicTheta s y := fun s y ↦ by
    rw [harmonicTheta_apply]
    exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)
  have hθStar_pos : ∀ s y, 0 < harmonicThetaStar s y := fun s y ↦ by
    rw [harmonicThetaStar_apply]
    exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)
  have hθ_grad (y : Vec3) : grad (harmonicTheta t) y = (-harmonicTheta t y) • y := by
    have h1θ := (hθ_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num) y
    have hb := harmonic_forwardDrift_eq t y
    rw [remedyForwardDrift_eq_inv_grad (t := t) h1θ (hθ_pos t y).ne', sub_zero] at hb
    calc grad (harmonicTheta t) y
        = harmonicTheta t y • ((harmonicTheta t y)⁻¹ • grad (harmonicTheta t) y) := by
            rw [smul_smul, mul_inv_cancel₀ (hθ_pos t y).ne', one_smul]
      _ = harmonicTheta t y • (-y) := by rw [hb]
      _ = (-harmonicTheta t y) • y := by rw [smul_neg, neg_smul]
  have hθStar_grad (y : Vec3) :
      grad (harmonicThetaStar t) y = (-harmonicThetaStar t y) • y := by
    have h1θ := (hθStar_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable
      (by norm_num) y
    have hb := harmonic_backwardDrift_eq t y
    rw [remedyBackwardDrift_eq_neg_inv_grad (t := t) h1θ (hθStar_pos t y).ne', add_zero] at hb
    calc grad (harmonicThetaStar t) y
        = (-harmonicThetaStar t y) •
            (-((harmonicThetaStar t y)⁻¹ • grad (harmonicThetaStar t) y)) := by
            rw [smul_neg, neg_smul, neg_neg, smul_smul,
              mul_inv_cancel₀ (hθStar_pos t y).ne', one_smul]
      _ = (-harmonicThetaStar t y) • y := by rw [hb]
  have hlap_θ (y : Vec3) : laplacian (harmonicTheta t) y = (‖y‖ ^ 2 - 3) * harmonicTheta t y := by
    have hpd (i : Fin 3) :
        partialDeriv i (partialDeriv i (harmonicTheta t)) y =
          (y i ^ 2 - 1) * harmonicTheta t y := by
      have heq : partialDeriv i (harmonicTheta t) = fun z ↦ -(z i * harmonicTheta t z) := by
        ext z
        have hg := congr_arg (fun w : Vec3 ↦ w i) (hθ_grad z)
        simp only [grad_apply, PiLp.smul_apply, smul_eq_mul] at hg
        linarith
      have h1θ := (hθ_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num) y
      have hgi := congr_arg (fun w : Vec3 ↦ w i) (hθ_grad y)
      simp only [grad_apply, PiLp.smul_apply, smul_eq_mul] at hgi
      rw [heq, partialDeriv_neg, partialDeriv_mul (differentiableAt_coord_hb i y) h1θ,
        partialDeriv_coord_hb, hgi]
      simp; ring
    rw [laplacian_def, hpd 0, hpd 1, hpd 2, normSq_eq_coord]
    ring
  have hlap_θStar (y : Vec3) :
      laplacian (harmonicThetaStar t) y = (‖y‖ ^ 2 - 3) * harmonicThetaStar t y := by
    have hpd (i : Fin 3) :
        partialDeriv i (partialDeriv i (harmonicThetaStar t)) y =
          (y i ^ 2 - 1) * harmonicThetaStar t y := by
      have heq : partialDeriv i (harmonicThetaStar t) = fun z ↦ -(z i * harmonicThetaStar t z) := by
        ext z
        have hg := congr_arg (fun w : Vec3 ↦ w i) (hθStar_grad z)
        simp only [grad_apply, PiLp.smul_apply, smul_eq_mul] at hg
        linarith
      have h1θ := (hθStar_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable
        (by norm_num) y
      have hgi := congr_arg (fun w : Vec3 ↦ w i) (hθStar_grad y)
      simp only [grad_apply, PiLp.smul_apply, smul_eq_mul] at hgi
      rw [heq, partialDeriv_neg, partialDeriv_mul (differentiableAt_coord_hb i y) h1θ,
        partialDeriv_coord_hb, hgi]
      simp; ring
    rw [laplacian_def, hpd 0, hpd 1, hpd 2, normSq_eq_coord]
    ring
  have hdivA : ∀ y : Vec3, div A y = 0 := by
    intro y
    rw [div_def, hA0_eq, hA1_eq, hA2_eq,
      partialDeriv_const_mul _ (differentiableAt_coord_hb 1 y),
      partialDeriv_const_mul _ (differentiableAt_coord_hb 0 y),
      partialDeriv_const, partialDeriv_coord_hb, partialDeriv_coord_hb]
    simp
  have hA0_c2 : ContDiffAt ℝ 2 (fun y ↦ A y 0) x := by
    rw [hA0_eq]; exact (contDiff_const.mul ((hc_c3 1).of_le (by norm_num))).contDiffAt
  have hA1_c2 : ContDiffAt ℝ 2 (fun y ↦ A y 1) x := by
    rw [hA1_eq]; exact (contDiff_const.mul ((hc_c3 0).of_le (by norm_num))).contDiffAt
  have hA2_c2 : ContDiffAt ℝ 2 (fun y ↦ A y 2) x := by
    rw [hA2_eq]; exact contDiffAt_const
  have hV_diff : DifferentiableAt ℝ V x := by
    have hV_c3 : ContDiff ℝ 3 V := contDiff_const.mul (hnorm_c3.add hAnorm_c3)
    exact (hV_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num) x
  have horth_A (y : Vec3) : inner ℝ (A y) y = 0 := by
    rw [inner_eq_coord]; simp [A]; ring
  refine repaired_hydrodynamic_momentum_eq (A := A) (V := V)
    (θ := harmonicTheta) (θStar := harmonicThetaStar) (t := t) (x := x)
    hdivA hA0_c2 hA1_c2 hA2_c2 hV_diff
    hθ_joint.contDiffAt hθ_c3.contDiffAt (hθ_pos t x).ne'
    (Filter.Eventually.of_forall fun y ↦ ?_)
    hθStar_joint.contDiffAt hθStar_c3.contDiffAt (hθStar_pos t x).ne'
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · have hd : HasDerivAt (fun s ↦ harmonicTheta s y) ((3 / 2) * harmonicTheta t y) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -‖y‖ ^ 2 / 2 + (3 / 2) * s) (3 / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_add (-‖y‖ ^ 2 / 2)
      have hcomp := ((Real.hasDerivAt_exp _).comp t hlin).const_mul (Real.pi ^ (-(3 : ℝ) / 4))
      have hfun : (fun s ↦ Real.pi ^ (-(3 : ℝ) / 4) *
          (Real.exp ∘ fun s ↦ -‖y‖ ^ 2 / 2 + (3 / 2) * s) s) =
          fun s ↦ harmonicTheta s y := by
        ext s; simp only [Function.comp_apply, harmonicTheta_apply]
      rw [hfun] at hcomp
      convert hcomp using 1
      rw [harmonicTheta_apply]; ring
    rw [hd.deriv, dressedEuclHamMinus_def, hlap_θ y, hθ_grad y, inner_smul_right,
      horth_A y, hdivA y]
    dsimp only [V]
    ring
  · have hd : HasDerivAt (fun s ↦ harmonicThetaStar s y) (-(3 / 2) * harmonicThetaStar t y) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -‖y‖ ^ 2 / 2 - (3 / 2) * s) (-(3 / 2)) t := by
        convert ((hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))).const_add (-‖y‖ ^ 2 / 2) using 1
        · ext s; simp; ring
        · ring
      have hcomp := ((Real.hasDerivAt_exp _).comp t hlin).const_mul (Real.pi ^ (-(3 : ℝ) / 4))
      have hfun : (fun s ↦ Real.pi ^ (-(3 : ℝ) / 4) *
          (Real.exp ∘ fun s ↦ -‖y‖ ^ 2 / 2 - (3 / 2) * s) s) =
          fun s ↦ harmonicThetaStar s y := by
        ext s; simp only [Function.comp_apply, harmonicThetaStar_apply]
      rw [hfun] at hcomp
      convert hcomp using 1
      rw [harmonicThetaStar_apply]; ring
    rw [hd.deriv, dressedEuclHamPlus_def, hlap_θStar y, hθStar_grad y, inner_smul_right,
      horth_A y, hdivA y]
    dsimp only [V]
    ring

/-- Joint non-vacuity witness on the isotropic ($B = 0$) 3D harmonic oscillator ground state. -/
theorem harmonic_satisfies_repaired_momentum_eq (t : ℝ) (x : Vec3) :
    let A : Vec3 → Vec3 := fun _ ↦ 0
    let V : Vec3 → ℝ := harmonicPotential
    let v := currentVelocity (remedyForwardDrift A harmonicTheta)
      (remedyBackwardDrift A harmonicThetaStar)
    let u := osmoticVelocity (remedyForwardDrift A harmonicTheta)
      (remedyBackwardDrift A harmonicThetaStar)
    vec3
        (deriv (fun s ↦ v s x 0) t)
        (deriv (fun s ↦ v s x 1) t)
        (deriv (fun s ↦ v s x 2) t) +
      advect (v t) (v t) x +
      advect (u t) (u t) x +
      (1 / 2 : ℝ) • vecLaplacian (u t) x =
      cross (v t x) (curl A x) + grad V x := by
  have hA : (fun y : Vec3 ↦ vec3 (((0 : ℝ) / 2) * (-y 1)) (((0 : ℝ) / 2) * y 0) 0) =
      fun _ ↦ 0 := by
    ext y i; fin_cases i <;> simp
  have hV : (fun y : Vec3 ↦
      (1 / 2) * (‖y‖ ^ 2 + ‖vec3 ((0 : ℝ) / 2 * -y 1) ((0 : ℝ) / 2 * y 0) 0‖ ^ 2)) =
      harmonicPotential := by
    ext y; simp [harmonicPotential_apply]
  simpa only [hA, hV] using magnetic_harmonic_satisfies_repaired_momentum_eq 0 t x

end Papers.arxiv_2302_10154
