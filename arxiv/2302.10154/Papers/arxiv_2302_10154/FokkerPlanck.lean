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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2302_10154.VectorCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fokker-Planck Operators, Euclidean Minimal Coupling, and Magnetic Lagrangian Dynamics

Formalizes the three-dimensional diffusion generator, Fokker-Planck operator, backward Kolmogorov
duality for transition densities, Euclidean minimal-coupling factorization, and magnetic
Euler-Lagrange equations for drifted diffusions in $\mathbb{R}^3$, proved under standard Lean
axioms.

## Main declarations

- `diffusionGen`, `fokkerPlanckOp`, `fokkerPlanckOp_adjoint_divergence`: backward diffusion
  generator $L u = \nu\Delta u + \vec{F}\cdot\vec{\nabla}u$, forward Fokker-Planck operator
  $L^*\rho = \nu\Delta\rho - \vec{\nabla}\cdot(\vec{F}\rho)$, and formal $L^2(\mathbb{R}^3)$ adjoint
  divergence identity.
- `backward_expectation_pde`: backward parabolic PDE $-\partial_s u = L_y u$ for conditional
  expectations $u(y, s) = \int f(x) p(y, s, x, t)\,d^3x$ under dominated differentiation.
- `auxPotential`, `euclMagSqMinus`, `euclMagSqPlus`, `euclHamMinus`, `euclHamPlus`: auxiliary
  potential $\mathcal{V} = \frac{1}{2}(\vec{\nabla}\cdot\vec{F} + \|\vec{F}\|^2)$ and Euclidean
  minimal-coupling operators $(\vec{\nabla} \mp \vec{F})^2$ and $H^{\mp}_{\mathrm{Eucl}}$.
- `fokkerPlanckOp_half_eq`, `diffusionGen_half_eq`, `fokkerPlanckOp_half_eq_diffusionGen_neg`:
  minimal-coupling decompositions of $L^*$ and $L$ at $\nu = 1/2$ and divergenceless sign
  symmetry.
- `curl_sub_rotational_eq_zero`, `auxPotential_conservative`: Helmholtz-type decomposition and
  conservative specialization $\mathcal{V} = \frac{1}{2}(\|\vec{\nabla}\phi\|^2 - \Delta\phi)$.
- `auxPotentialTD`, `euclLagrangian`, `euclLagrangian_eq_expanded`, `magneticMatrix`,
  `magneticMatrix_mulVec_eq_neg_cross_curl`, `euclEulerLagrange_iff`,
  `magneticForce_perp_velocity`: Euclidean path-integral Lagrangian, magnetic matrix $B_{ij} =
  \partial_j F_i - \partial_i F_j$, and Lorentz-type Euler-Lagrange equations.
- `classLagrangian`, `classEulerLagrange_iff`, `electromagnetic_gauge_invariance`: classical
  Lagrangian sign reversal and electromagnetic gauge invariance of $\vec{E}$ and $\vec{B}$.

## Source correspondence

- `main.tex` (`arXiv:2302.10154v5`), Sections 1.2–1.3, 2, and 3.1
  (Eqs. (2)–(9), (12), (15)–(24), Remarks 2–3).
-/

public section

namespace Papers.arxiv_2302_10154

open MeasureTheory

/-! ### Private Calculus Helpers -/

private theorem differentiableAt_partialDeriv {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heq : partialDeriv i f = fun y ↦ fderiv ℝ f y (stdBasis i) := by
    ext y; exact partialDeriv_def i f y
  rw [heq]
  exact hd.clm_apply (differentiableAt_const _)

private theorem differentiableAt_div {F : Vec3 → Vec3} {x : Vec3}
    (hF0 : ContDiffAt ℝ 2 (fun y ↦ F y 0) x)
    (hF1 : ContDiffAt ℝ 2 (fun y ↦ F y 1) x)
    (hF2 : ContDiffAt ℝ 2 (fun y ↦ F y 2) x) :
    DifferentiableAt ℝ (div F) x := by
  have hdiv : div F = fun y ↦
      partialDeriv 0 (fun z ↦ F z 0) y +
        partialDeriv 1 (fun z ↦ F z 1) y +
        partialDeriv 2 (fun z ↦ F z 2) y := by
    ext y; exact div_def F y
  rw [hdiv]
  exact ((differentiableAt_partialDeriv hF0 0).fun_add
    (differentiableAt_partialDeriv hF1 1)).fun_add
    (differentiableAt_partialDeriv hF2 2)

private theorem differentiableAt_normSq_field {F : Vec3 → Vec3} {x : Vec3}
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x) :
    DifferentiableAt ℝ (fun y ↦ ‖F y‖ ^ 2) x := by
  have hnorm : (fun y ↦ ‖F y‖ ^ 2) =
      (fun y ↦ (F y 0) ^ 2 + (F y 1) ^ 2 + (F y 2) ^ 2) := by
    ext y; exact normSq_eq_coord (F y)
  rw [hnorm]
  exact ((hF0.fun_pow 2).fun_add (hF1.fun_pow 2)).fun_add (hF2.fun_pow 2)

private theorem differentiableAt_coord_proj (j : Fin 3) (v : Vec3) :
    DifferentiableAt ℝ (fun w : Vec3 ↦ w j) v :=
  (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt

private theorem partialDeriv_coord_proj (i j : Fin 3) (v : Vec3) :
    partialDeriv i (fun w : Vec3 ↦ w j) v = if j = i then 1 else 0 := by
  have hp : HasFDerivAt (fun w : Vec3 ↦ w j) (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt
  rw [partialDeriv_def, hp.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [stdBasis_zero, stdBasis_one, stdBasis_two,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]

private theorem differentiableAt_normSq_vec (v : Vec3) :
    DifferentiableAt ℝ (fun w : Vec3 ↦ ‖w‖ ^ 2) v := by
  have h : (fun w : Vec3 ↦ ‖w‖ ^ 2) =
      (fun w ↦ (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) := by
    ext w; exact normSq_eq_coord w
  rw [h]
  exact (((differentiableAt_coord_proj 0 v).fun_pow 2).fun_add
    ((differentiableAt_coord_proj 1 v).fun_pow 2)).fun_add
    ((differentiableAt_coord_proj 2 v).fun_pow 2)

private theorem partialDeriv_normSq_coord (i : Fin 3) (v : Vec3) :
    partialDeriv i (fun w : Vec3 ↦ ‖w‖ ^ 2) v = 2 * v i := by
  have hnorm : (fun w : Vec3 ↦ ‖w‖ ^ 2) =
      (fun w ↦ (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) := by
    ext w; exact normSq_eq_coord w
  have hd (j : Fin 3) := differentiableAt_coord_proj j v
  rw [hnorm,
    partialDeriv_add (f := fun w : Vec3 ↦ (w 0) ^ 2 + (w 1) ^ 2)
      (g := fun w : Vec3 ↦ (w 2) ^ 2)
      ((hd 0).fun_pow 2 |>.fun_add ((hd 1).fun_pow 2)) ((hd 2).fun_pow 2),
    partialDeriv_add (f := fun w : Vec3 ↦ (w 0) ^ 2) (g := fun w : Vec3 ↦ (w 1) ^ 2)
      ((hd 0).fun_pow 2) ((hd 1).fun_pow 2),
    partialDeriv_sq (hd 0), partialDeriv_sq (hd 1), partialDeriv_sq (hd 2),
    partialDeriv_coord_proj i 0 v, partialDeriv_coord_proj i 1 v,
    partialDeriv_coord_proj i 2 v]
  fin_cases i <;> simp

private theorem differentiableAt_inner_right (u v : Vec3) :
    DifferentiableAt ℝ (fun w : Vec3 ↦ inner ℝ w u) v := by
  have h : (fun w : Vec3 ↦ inner ℝ w u) =
      (fun w ↦ w 0 * u 0 + w 1 * u 1 + w 2 * u 2) := by
    ext w; exact inner_eq_coord w u
  rw [h]
  exact (((differentiableAt_coord_proj 0 v).fun_mul (differentiableAt_const _)).fun_add
    ((differentiableAt_coord_proj 1 v).fun_mul (differentiableAt_const _))).fun_add
    ((differentiableAt_coord_proj 2 v).fun_mul (differentiableAt_const _))

private theorem partialDeriv_inner_right (i : Fin 3) (u v : Vec3) :
    partialDeriv i (fun w : Vec3 ↦ inner ℝ w u) v = u i := by
  have hin : (fun w : Vec3 ↦ inner ℝ w u) =
      (fun w ↦ w 0 * u 0 + w 1 * u 1 + w 2 * u 2) := by
    ext w; exact inner_eq_coord w u
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun w : Vec3 ↦ w j * u j) v :=
    (differentiableAt_coord_proj j v).fun_mul (differentiableAt_const _)
  have hmul (j : Fin 3) :
      partialDeriv i (fun w : Vec3 ↦ w j * u j) v = (if j = i then 1 else 0) * u j := by
    rw [partialDeriv_mul (differentiableAt_coord_proj j v) (differentiableAt_const _),
      partialDeriv_const, mul_zero, add_zero, partialDeriv_coord_proj]
  rw [hin, partialDeriv_add ((hd 0).fun_add (hd 1)) (hd 2), partialDeriv_add (hd 0) (hd 1),
    hmul 0, hmul 1, hmul 2]
  fin_cases i <;> simp

private theorem deriv_coord_eq {x : ℝ → Vec3} {t : ℝ} (hx : DifferentiableAt ℝ x t) (i : Fin 3) :
    deriv (fun s ↦ x s i) t = deriv x t i := by
  have hp : HasFDerivAt (fun w : Vec3 ↦ w i) (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (x t) :=
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ x s i) (deriv x t i) t := by
    simpa [Function.comp_def] using hp.comp_hasDerivAt t hx.hasDerivAt
  exact hcomp.deriv

private theorem timeDeriv_eq_fderiv_of_contDiffAt {g : ℝ × Vec3 → ℝ} {t : ℝ} {y : Vec3}
    (hg : ContDiffAt ℝ 2 g (t, y)) :
    deriv (fun s ↦ g (s, y)) t = fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3)) := by
  have hd : HasDerivAt (fun s ↦ g (s, y)) (fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3))) t := by
    simpa [Function.comp_def] using
      (hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)).hasDerivAt)
  exact hd.deriv

private theorem partialDeriv_eq_fderiv_of_contDiffAt {g : ℝ × Vec3 → ℝ} {s : ℝ} {x : Vec3}
    (hg : ContDiffAt ℝ 2 g (s, x)) (i : Fin 3) :
    partialDeriv i (fun y ↦ g (s, y)) x = fderiv ℝ g (s, x) ((0 : ℝ), stdBasis i) := by
  have hf : HasFDerivAt (fun y ↦ g (s, y))
      ((fderiv ℝ g (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x :=
    (hg.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (HasFDerivAt.prodMk (hasFDerivAt_const s x) (hasFDerivAt_id x))
  rw [partialDeriv_def, hf.fderiv]
  simp

private theorem deriv_comp_curve {g : ℝ × Vec3 → ℝ} {x : ℝ → Vec3} {t : ℝ}
    (hg : DifferentiableAt ℝ g (t, x t)) (hx : DifferentiableAt ℝ x t) :
    deriv (fun s ↦ g (s, x s)) t =
      deriv (fun s ↦ g (s, x t)) t +
        (partialDeriv 0 (fun y ↦ g (t, y)) (x t) * deriv x t 0 +
         partialDeriv 1 (fun y ↦ g (t, y)) (x t) * deriv x t 1 +
         partialDeriv 2 (fun y ↦ g (t, y)) (x t) * deriv x t 2) := by
  have hcurve : HasDerivAt (fun s ↦ (s, x s)) (1, deriv x t) t := by
    simpa [Function.comp_def] using ((hasFDerivAt_id t).prodMk hx.hasFDerivAt).hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ g (s, x s)) (fderiv ℝ g (t, x t) (1, deriv x t)) t := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt t hcurve
  have ht0 : HasDerivAt (fun s ↦ g (s, x t)) (fderiv ℝ g (t, x t) (1, (0 : Vec3))) t := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt t
      (((hasFDerivAt_id t).prodMk (hasFDerivAt_const (x t) t)).hasDerivAt)
  have hy0 : HasFDerivAt (fun y ↦ g (t, y))
      ((fderiv ℝ g (t, x t)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) (x t) :=
    hg.hasFDerivAt.comp (x t)
      (HasFDerivAt.prodMk (hasFDerivAt_const t (x t)) (hasFDerivAt_id (x t)))
  have hpd (j : Fin 3) :
      partialDeriv j (fun y ↦ g (t, y)) (x t) = fderiv ℝ g (t, x t) ((0 : ℝ), stdBasis j) := by
    rw [partialDeriv_def, hy0.fderiv]
    simp
  have hsplit : ((1 : ℝ), deriv x t) =
      ((1 : ℝ), (0 : Vec3)) +
        (deriv x t 0 • ((0 : ℝ), stdBasis 0) +
         deriv x t 1 • ((0 : ℝ), stdBasis 1) +
         deriv x t 2 • ((0 : ℝ), stdBasis 2)) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, zero_add]
    exact vec3_eq_sum_stdBasis (deriv x t)
  rw [hcomp.deriv, ht0.deriv, hpd 0, hpd 1, hpd 2, hsplit,
    map_add, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private theorem partialDeriv_timeDeriv_comm {η : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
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
    exact timeDeriv_eq_fderiv_of_contDiffAt hy
  have heq_s : ∀ᶠ s in nhds t,
      partialDeriv i (η s) x = fderiv ℝ g (s, x) ((0 : ℝ), stdBasis i) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnb] with s hs
    exact partialDeriv_eq_fderiv_of_contDiffAt hs i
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

private theorem partialDeriv_integral_eq
    {f : Vec3 → ℝ} {g : Vec3 → Vec3 → ℝ} {U_y : Set Vec3} {bound : Vec3 → ℝ}
    (hy_open : IsOpen U_y)
    (h_int_y : ∀ y' ∈ U_y, Integrable (fun x ↦ f x * g y' x) volume)
    (h_meas_fderiv : ∀ y' ∈ U_y,
      AEStronglyMeasurable (fun x ↦ f x • fderiv ℝ (fun z ↦ g z x) y') volume)
    (h_diff_y : ∀ᵐ x ∂volume, ∀ y' ∈ U_y, DifferentiableAt ℝ (fun z ↦ g z x) y')
    (h_bound : ∀ᵐ x ∂volume, ∀ y' ∈ U_y,
      ‖f x • fderiv ℝ (fun z ↦ g z x) y'‖ ≤ bound x)
    (h_int_bound : Integrable bound volume)
    (y' : Vec3) (hy' : y' ∈ U_y) (i : Fin 3) :
    partialDeriv i (fun z ↦ ∫ x, f x * g z x) y' =
      ∫ x, f x * partialDeriv i (fun z ↦ g z x) y' := by
  have h_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (hy_open.mem_nhds hy')
    (Filter.eventually_of_mem (hy_open.mem_nhds hy')
      fun z hz ↦ (h_int_y z hz).aestronglyMeasurable)
    (h_int_y y' hy') (h_meas_fderiv y' hy') h_bound h_int_bound
    (by
      filter_upwards [h_diff_y] with x hx z hz
      exact (hx z hz).hasFDerivAt.const_smul (f x))
  have h_int_fderiv : Integrable (fun x ↦ f x • fderiv ℝ (fun z ↦ g z x) y') volume := by
    refine Integrable.mono' h_int_bound (h_meas_fderiv y' hy') ?_
    filter_upwards [h_bound] with x hx
    exact hx y' hy'
  have h_eval :
      (∫ x, f x • fderiv ℝ (fun z ↦ g z x) y') (stdBasis i) =
        ∫ x, f x * partialDeriv i (fun z ↦ g z x) y' := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).integral_comp_comm h_int_fderiv
    refine hc.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    simp [partialDeriv_def, smul_eq_mul]
  rw [partialDeriv_def, h_fderiv.fderiv]
  exact h_eval

/-! ### Section 1.2: Drifted Diffusion Generator and Fokker-Planck Operator -/

/-- Backward diffusion generator $L u(x) = \nu \Delta u(x) + \vec{F}(x)\cdot \vec{\nabla} u(x)$. -/
noncomputable def diffusionGen (ν : ℝ) (F : Vec3 → Vec3) (u : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ν * laplacian u x + inner ℝ (F x) (grad u x)

theorem diffusionGen_def (ν : ℝ) (F : Vec3 → Vec3) (u : Vec3 → ℝ) (x : Vec3) :
    diffusionGen ν F u x = ν * laplacian u x + inner ℝ (F x) (grad u x) := by rfl

@[simp]
theorem diffusionGen_apply (ν : ℝ) (F : Vec3 → Vec3) (u : Vec3 → ℝ) (x : Vec3) :
    diffusionGen ν F u x = ν * laplacian u x + inner ℝ (F x) (grad u x) := by rfl

/-- Forward Fokker-Planck operator
$L^* \rho(x) = \nu \Delta \rho(x) - \vec{\nabla}\cdot(\rho(x)\vec{F}(x))$. -/
noncomputable def fokkerPlanckOp (ν : ℝ) (F : Vec3 → Vec3) (ρ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ν * laplacian ρ x - div (fun y ↦ ρ y • F y) x

theorem fokkerPlanckOp_def (ν : ℝ) (F : Vec3 → Vec3) (ρ : Vec3 → ℝ) (x : Vec3) :
    fokkerPlanckOp ν F ρ x = ν * laplacian ρ x - div (fun y ↦ ρ y • F y) x := by rfl

@[simp]
theorem fokkerPlanckOp_apply (ν : ℝ) (F : Vec3 → Vec3) (ρ : Vec3 → ℝ) (x : Vec3) :
    fokkerPlanckOp ν F ρ x = ν * laplacian ρ x - div (fun y ↦ ρ y • F y) x := by rfl

/-- Expanded form of the Fokker-Planck operator:
$L^* \rho(x) = \nu \Delta \rho(x) - (\vec{\nabla}\cdot\vec{F}(x))\rho(x) -
\vec{F}(x)\cdot\vec{\nabla}\rho(x)$. -/
theorem fokkerPlanckOp_eq_sub {ν : ℝ} {F : Vec3 → Vec3} {ρ : Vec3 → ℝ} {x : Vec3}
    (hρ : DifferentiableAt ℝ ρ x)
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x) :
    fokkerPlanckOp ν F ρ x =
      ν * laplacian ρ x - div F x * ρ x - inner ℝ (F x) (grad ρ x) := by
  rw [fokkerPlanckOp_def, div_smul_eq hρ hF0 hF1 hF2]
  ring

/-- Formal $L^2(\mathbb{R}^3)$ adjoint divergence identity relating the Fokker-Planck operator $L^*$
and the backward diffusion generator $L$:
$u L^*\rho - \rho L u = \vec{\nabla}\cdot[\nu(u\vec{\nabla}\rho - \rho\vec{\nabla}u) -
(u\rho)\vec{F}]$. -/
theorem fokkerPlanckOp_adjoint_divergence {ν : ℝ} {F : Vec3 → Vec3} {u ρ : Vec3 → ℝ} {x : Vec3}
    (hu : ContDiffAt ℝ 2 u x) (hρ : ContDiffAt ℝ 2 ρ x)
    (hF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    u x * fokkerPlanckOp ν F ρ x - ρ x * diffusionGen ν F u x =
      div (fun y ↦ ν • (u y • grad ρ y - ρ y • grad u y) - (u y * ρ y) • F y) x := by
  have h1u : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have h1ρ : DifferentiableAt ℝ ρ x := hρ.differentiableAt (by norm_num)
  have hdu (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i u) x :=
    differentiableAt_partialDeriv hu i
  have hdρ (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i ρ) x :=
    differentiableAt_partialDeriv hρ i
  have hcoord (i : Fin 3) :
      partialDeriv i (fun y ↦ (ν • (u y • grad ρ y - ρ y • grad u y) - (u y * ρ y) • F y) i) x =
        ν * (u x * partialDeriv i (partialDeriv i ρ) x -
          ρ x * partialDeriv i (partialDeriv i u) x) -
          (partialDeriv i u x * ρ x + u x * partialDeriv i ρ x) * F x i -
          u x * ρ x * partialDeriv i (fun y ↦ F y i) x := by
    have heq :
        (fun y ↦ (ν • (u y • grad ρ y - ρ y • grad u y) - (u y * ρ y) • F y) i) =
          fun y ↦ ν * (u y * partialDeriv i ρ y - ρ y * partialDeriv i u y) -
            (u y * ρ y) * F y i := by
      ext y
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, grad_apply]
    have h_urho : DifferentiableAt ℝ (fun y ↦ u y * partialDeriv i ρ y) x := h1u.fun_mul (hdρ i)
    have h_rhou : DifferentiableAt ℝ (fun y ↦ ρ y * partialDeriv i u y) x := h1ρ.fun_mul (hdu i)
    have h_prod : DifferentiableAt ℝ (fun y ↦ u y * ρ y) x := h1u.fun_mul h1ρ
    rw [heq,
      partialDeriv_sub
        ((h_urho.fun_sub h_rhou).const_mul ν)
        (h_prod.fun_mul (hF i)),
      partialDeriv_const_mul ν (h_urho.fun_sub h_rhou),
      partialDeriv_sub h_urho h_rhou,
      partialDeriv_mul h1u (hdρ i),
      partialDeriv_mul h1ρ (hdu i),
      partialDeriv_mul h_prod (hF i),
      partialDeriv_mul h1u h1ρ]
    ring
  rw [div_def (fun y ↦ ν • (u y • grad ρ y - ρ y • grad u y) - (u y * ρ y) • F y),
    hcoord 0, hcoord 1, hcoord 2,
    fokkerPlanckOp_eq_sub h1ρ (hF 0) (hF 1) (hF 2), diffusionGen_def,
    laplacian_def, laplacian_def, div_def, inner_eq_coord, inner_eq_coord,
    grad_apply_zero, grad_apply_one, grad_apply_two,
    grad_apply_zero, grad_apply_one, grad_apply_two]
  ring

/-- Backward parabolic PDE for conditional expectations
$u(y, s) = \int_{\mathbb{R}^3} f(x) p(y, s, x, t)\,d^3x$: when the transition probability density
$p(y, s, x, t)$ satisfies $-\partial_s p(y, s, x, t) = L_y p(y, s, x, t)$ and satisfies standard
local $L^1$ domination bounds in $s$ and $y$, $u(y, s)$ solves $-\partial_s u(y, s) = L_y u(y, s)$.
-/
theorem backward_expectation_pde
    {ν : ℝ} {F : Vec3 → Vec3} {f : Vec3 → ℝ} {p : Vec3 → ℝ → Vec3 → ℝ → ℝ}
    {y : Vec3} {s t : ℝ} {U_s : Set ℝ} {U_y : Set Vec3}
    {bound_s bound_y1 : Vec3 → ℝ} {bound_y2 : Fin 3 → Vec3 → ℝ}
    (hs_mem : U_s ∈ nhds s)
    (h_meas_s : ∀ᶠ s' in nhds s, AEStronglyMeasurable (fun x ↦ f x * p y s' x t) volume)
    (h_meas_ds : AEStronglyMeasurable (fun x ↦ f x * deriv (fun r ↦ p y r x t) s) volume)
    (h_diff_s : ∀ᵐ x ∂volume, ∀ s' ∈ U_s, DifferentiableAt ℝ (fun r ↦ p y r x t) s')
    (h_bound_s : ∀ᵐ x ∂volume, ∀ s' ∈ U_s, ‖f x * deriv (fun r ↦ p y r x t) s'‖ ≤ bound_s x)
    (h_int_bound_s : Integrable bound_s volume)
    (hy_open : IsOpen U_y) (hy_mem : y ∈ U_y)
    (h_int_y : ∀ y' ∈ U_y, Integrable (fun x ↦ f x * p y' s x t) volume)
    (h_meas_fderiv1 : ∀ y' ∈ U_y,
      AEStronglyMeasurable (fun x ↦ f x • fderiv ℝ (fun z ↦ p z s x t) y') volume)
    (h_diff_y : ∀ᵐ x ∂volume, ∀ y' ∈ U_y, DifferentiableAt ℝ (fun z ↦ p z s x t) y')
    (h_bound_dy : ∀ᵐ x ∂volume, ∀ y' ∈ U_y,
      ‖f x • fderiv ℝ (fun z ↦ p z s x t) y'‖ ≤ bound_y1 x)
    (h_int_bound_dy : Integrable bound_y1 volume)
    (h_int_dy : ∀ i : Fin 3, ∀ y' ∈ U_y,
      Integrable (fun x ↦ f x * partialDeriv i (fun z ↦ p z s x t) y') volume)
    (h_meas_fderiv2 : ∀ i : Fin 3, ∀ y' ∈ U_y,
      AEStronglyMeasurable
        (fun x ↦ f x • fderiv ℝ (partialDeriv i (fun z ↦ p z s x t)) y') volume)
    (h_diff_dy : ∀ i : Fin 3, ∀ᵐ x ∂volume, ∀ y' ∈ U_y,
      DifferentiableAt ℝ (partialDeriv i (fun z ↦ p z s x t)) y')
    (h_bound_d2y : ∀ i : Fin 3, ∀ᵐ x ∂volume, ∀ y' ∈ U_y,
      ‖f x • fderiv ℝ (partialDeriv i (fun z ↦ p z s x t)) y'‖ ≤ bound_y2 i x)
    (h_int_bound_d2y : ∀ i : Fin 3, Integrable (bound_y2 i) volume)
    (h_backward_p : ∀ x,
      -deriv (fun s' ↦ p y s' x t) s = diffusionGen ν F (fun z ↦ p z s x t) y) :
    -deriv (fun s' ↦ ∫ x, f x * p y s' x t) s =
      diffusionGen ν F (fun z ↦ ∫ x, f x * p z s x t) y := by
  have h_s_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem h_meas_s
    (h_int_y y hy_mem) h_meas_ds h_bound_s h_int_bound_s
    (by
      filter_upwards [h_diff_s] with x hx s' hs'
      simpa using ((hx s' hs').hasDerivAt).const_mul (f x))
  have h_dy_all (y' : Vec3) (hy' : y' ∈ U_y) (i : Fin 3) :
      partialDeriv i (fun z ↦ ∫ x, f x * p z s x t) y' =
        ∫ x, f x * partialDeriv i (fun z ↦ p z s x t) y' :=
    partialDeriv_integral_eq hy_open h_int_y h_meas_fderiv1
      h_diff_y h_bound_dy h_int_bound_dy y' hy' i
  have h_d2y (i : Fin 3) :
      partialDeriv i (partialDeriv i (fun z ↦ ∫ x, f x * p z s x t)) y =
        ∫ x, f x * partialDeriv i (partialDeriv i (fun z ↦ p z s x t)) y := by
    have hev : ∀ᶠ y' in nhds y,
        partialDeriv i (fun z ↦ ∫ x, f x * p z s x t) y' =
          ∫ x, f x * partialDeriv i (fun z ↦ p z s x t) y' :=
      Filter.eventually_of_mem (hy_open.mem_nhds hy_mem) fun y' hy' ↦ h_dy_all y' hy' i
    rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq hev, ← partialDeriv_def]
    exact partialDeriv_integral_eq hy_open (h_int_dy i) (h_meas_fderiv2 i)
      (h_diff_dy i) (h_bound_d2y i) (h_int_bound_d2y i) y hy_mem i
  have h_int_d2y (i : Fin 3) :
      Integrable (fun x ↦ f x * partialDeriv i (partialDeriv i (fun z ↦ p z s x t)) y) volume := by
    have h_int_fderiv2 :
        Integrable (fun x ↦ f x • fderiv ℝ (partialDeriv i (fun z ↦ p z s x t)) y) volume := by
      refine Integrable.mono' (h_int_bound_d2y i) (h_meas_fderiv2 i y hy_mem) ?_
      filter_upwards [h_bound_d2y i] with x hx
      exact hx y hy_mem
    have heq : (fun x ↦ f x * partialDeriv i (partialDeriv i (fun z ↦ p z s x t)) y) =
        (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (stdBasis i))
          (f x • fderiv ℝ (partialDeriv i (fun z ↦ p z s x t)) y)) := by
      ext x; simp [partialDeriv_def, smul_eq_mul]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).integrable_comp h_int_fderiv2
  have h_gen_eq :
      diffusionGen ν F (fun z ↦ ∫ x, f x * p z s x t) y =
        ∫ x, f x * diffusionGen ν F (fun z ↦ p z s x t) y := by
    let t0 : Vec3 → ℝ := fun x ↦ ν * (f x * partialDeriv 0 (partialDeriv 0 (fun z ↦ p z s x t)) y)
    let t1 : Vec3 → ℝ := fun x ↦ ν * (f x * partialDeriv 1 (partialDeriv 1 (fun z ↦ p z s x t)) y)
    let t2 : Vec3 → ℝ := fun x ↦ ν * (f x * partialDeriv 2 (partialDeriv 2 (fun z ↦ p z s x t)) y)
    let g0 : Vec3 → ℝ := fun x ↦ F y 0 * (f x * partialDeriv 0 (fun z ↦ p z s x t) y)
    let g1 : Vec3 → ℝ := fun x ↦ F y 1 * (f x * partialDeriv 1 (fun z ↦ p z s x t) y)
    let g2 : Vec3 → ℝ := fun x ↦ F y 2 * (f x * partialDeriv 2 (fun z ↦ p z s x t) y)
    have ht0 : Integrable t0 volume := (h_int_d2y 0).const_mul ν
    have ht1 : Integrable t1 volume := (h_int_d2y 1).const_mul ν
    have ht2 : Integrable t2 volume := (h_int_d2y 2).const_mul ν
    have hg0 : Integrable g0 volume := (h_int_dy 0 y hy_mem).const_mul (F y 0)
    have hg1 : Integrable g1 volume := (h_int_dy 1 y hy_mem).const_mul (F y 1)
    have hg2 : Integrable g2 volume := (h_int_dy 2 y hy_mem).const_mul (F y 2)
    have h_eq : (fun x ↦ f x * diffusionGen ν F (fun z ↦ p z s x t) y) =
        (fun x ↦ (t0 x + t1 x + t2 x) + (g0 x + g1 x + g2 x)) := by
      ext x
      simp only [t0, t1, t2, g0, g1, g2, diffusionGen_def, laplacian_def, inner_eq_coord,
        grad_apply_zero, grad_apply_one, grad_apply_two]
      ring
    rw [h_eq,
      integral_add (f := fun x ↦ t0 x + t1 x + t2 x) (g := fun x ↦ g0 x + g1 x + g2 x)
        ((ht0.add ht1).add ht2) ((hg0.add hg1).add hg2),
      integral_add (f := fun x ↦ t0 x + t1 x) (g := t2) (ht0.add ht1) ht2,
      integral_add (f := t0) (g := t1) ht0 ht1,
      integral_add (f := fun x ↦ g0 x + g1 x) (g := g2) (hg0.add hg1) hg2,
      integral_add (f := g0) (g := g1) hg0 hg1]
    simp only [t0, t1, t2, g0, g1, g2, integral_const_mul,
      diffusionGen_def, laplacian_def, inner_eq_coord,
      grad_apply_zero, grad_apply_one, grad_apply_two, h_dy_all y hy_mem, h_d2y]
    ring
  rw [h_s_pair.2.deriv, ← integral_neg, h_gen_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx := h_backward_p x
  linear_combination f x * hx

/-! ### Sections 1.3 and 2: Auxiliary Potential and Euclidean Minimal Coupling -/

/-- Auxiliary potential $\mathcal{V}(\vec{x}) = \frac{1}{2}[(\vec{\nabla}\cdot\vec{F})(\vec{x}) +
\|\vec{F}(\vec{x})\|^2]$ associated with a drift field $\vec{F}$. -/
noncomputable def auxPotential (F : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (div F x + ‖F x‖ ^ 2)

theorem auxPotential_def (F : Vec3 → Vec3) (x : Vec3) :
    auxPotential F x = (1 / 2 : ℝ) * (div F x + ‖F x‖ ^ 2) := by rfl

@[simp]
theorem auxPotential_apply (F : Vec3 → Vec3) (x : Vec3) :
    auxPotential F x = (1 / 2 : ℝ) * (div F x + ‖F x‖ ^ 2) := by rfl

/-- Componentwise Euclidean minimal-coupling squared operator
$(\vec{\nabla} - \vec{F})^2 \psi(x) = \sum_{i=0}^2 (\partial_i - F_i)(\partial_i\psi - F_i\psi)(x)$.
-/
noncomputable def euclMagSqMinus (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  partialDeriv 0 (fun y ↦ partialDeriv 0 ψ y - F y 0 * ψ y) x -
      F x 0 * (partialDeriv 0 ψ x - F x 0 * ψ x) +
    (partialDeriv 1 (fun y ↦ partialDeriv 1 ψ y - F y 1 * ψ y) x -
      F x 1 * (partialDeriv 1 ψ x - F x 1 * ψ x)) +
    (partialDeriv 2 (fun y ↦ partialDeriv 2 ψ y - F y 2 * ψ y) x -
      F x 2 * (partialDeriv 2 ψ x - F x 2 * ψ x))

theorem euclMagSqMinus_def (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    euclMagSqMinus F ψ x =
      partialDeriv 0 (fun y ↦ partialDeriv 0 ψ y - F y 0 * ψ y) x -
          F x 0 * (partialDeriv 0 ψ x - F x 0 * ψ x) +
        (partialDeriv 1 (fun y ↦ partialDeriv 1 ψ y - F y 1 * ψ y) x -
          F x 1 * (partialDeriv 1 ψ x - F x 1 * ψ x)) +
        (partialDeriv 2 (fun y ↦ partialDeriv 2 ψ y - F y 2 * ψ y) x -
          F x 2 * (partialDeriv 2 ψ x - F x 2 * ψ x)) := by rfl

/-- Componentwise Euclidean minimal-coupling squared operator
$(\vec{\nabla} + \vec{F})^2 \psi(x) = \sum_{i=0}^2 (\partial_i + F_i)(\partial_i\psi + F_i\psi)(x)$.
-/
noncomputable def euclMagSqPlus (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  partialDeriv 0 (fun y ↦ partialDeriv 0 ψ y + F y 0 * ψ y) x +
      F x 0 * (partialDeriv 0 ψ x + F x 0 * ψ x) +
    (partialDeriv 1 (fun y ↦ partialDeriv 1 ψ y + F y 1 * ψ y) x +
      F x 1 * (partialDeriv 1 ψ x + F x 1 * ψ x)) +
    (partialDeriv 2 (fun y ↦ partialDeriv 2 ψ y + F y 2 * ψ y) x +
      F x 2 * (partialDeriv 2 ψ x + F x 2 * ψ x))

theorem euclMagSqPlus_def (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    euclMagSqPlus F ψ x =
      partialDeriv 0 (fun y ↦ partialDeriv 0 ψ y + F y 0 * ψ y) x +
          F x 0 * (partialDeriv 0 ψ x + F x 0 * ψ x) +
        (partialDeriv 1 (fun y ↦ partialDeriv 1 ψ y + F y 1 * ψ y) x +
          F x 1 * (partialDeriv 1 ψ x + F x 1 * ψ x)) +
        (partialDeriv 2 (fun y ↦ partialDeriv 2 ψ y + F y 2 * ψ y) x +
          F x 2 * (partialDeriv 2 ψ x + F x 2 * ψ x)) := by rfl

/-- Non-Hermitian Euclidean minimal-coupling Hamiltonian $H^-_{\mathrm{Eucl}} =
-\frac{1}{2}(\vec{\nabla} - \vec{F})^2$. -/
noncomputable def euclHamMinus (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  -(1 / 2 : ℝ) * euclMagSqMinus F ψ x

theorem euclHamMinus_def (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    euclHamMinus F ψ x = -(1 / 2 : ℝ) * euclMagSqMinus F ψ x := by rfl

@[simp]
theorem euclHamMinus_apply (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    euclHamMinus F ψ x = -(1 / 2 : ℝ) * euclMagSqMinus F ψ x := by rfl

/-- Adjoint Euclidean minimal-coupling Hamiltonian $H^+_{\mathrm{Eucl}} =
-\frac{1}{2}(\vec{\nabla} + \vec{F})^2$. -/
noncomputable def euclHamPlus (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  -(1 / 2 : ℝ) * euclMagSqPlus F ψ x

theorem euclHamPlus_def (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    euclHamPlus F ψ x = -(1 / 2 : ℝ) * euclMagSqPlus F ψ x := by rfl

@[simp]
theorem euclHamPlus_apply (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    euclHamPlus F ψ x = -(1 / 2 : ℝ) * euclMagSqPlus F ψ x := by rfl

/-- Sign-flip relation $(\vec{\nabla} + \vec{F})^2 \psi = (\vec{\nabla} - (-\vec{F}))^2 \psi$. -/
theorem euclMagSqPlus_eq_euclMagSqMinus_neg (F : Vec3 → Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    euclMagSqPlus F ψ x = euclMagSqMinus (fun y ↦ -F y) ψ x := by
  have hc (i : Fin 3) :
      (fun y ↦ partialDeriv i ψ y + F y i * ψ y) =
        (fun y ↦ partialDeriv i ψ y - (-F y) i * ψ y) := by
    ext y; simp [sub_eq_add_neg]
  rw [euclMagSqPlus_def, euclMagSqMinus_def, hc 0, hc 1, hc 2]
  simp [sub_eq_add_neg]

/-- Expansion of the Euclidean minimal-coupling square $(\vec{\nabla} - \vec{F})^2 \psi$ for $C^2$
$\psi$ and differentiable $\vec{F}$. -/
theorem euclMagSqMinus_eq {F : Vec3 → Vec3} {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x) :
    euclMagSqMinus F ψ x =
      laplacian ψ x - 2 * inner ℝ (F x) (grad ψ x) - div F x * ψ x + ‖F x‖ ^ 2 * ψ x := by
  have h1ψ : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hterm (i : Fin 3) (hFi : DifferentiableAt ℝ (fun y ↦ F y i) x) :
      partialDeriv i (fun y ↦ partialDeriv i ψ y - F y i * ψ y) x -
        F x i * (partialDeriv i ψ x - F x i * ψ x) =
      partialDeriv i (partialDeriv i ψ) x -
        2 * F x i * partialDeriv i ψ x -
        partialDeriv i (fun y ↦ F y i) x * ψ x +
        (F x i) ^ 2 * ψ x := by
    rw [partialDeriv_sub (f := partialDeriv i ψ) (g := fun y ↦ F y i * ψ y)
          (differentiableAt_partialDeriv hψ i) (hFi.fun_mul h1ψ),
      partialDeriv_mul hFi h1ψ]
    ring
  rw [euclMagSqMinus_def, hterm 0 hF0, hterm 1 hF1, hterm 2 hF2,
    laplacian_def, inner_eq_coord, div_def, normSq_eq_coord,
    grad_apply_zero, grad_apply_one, grad_apply_two]
  ring

/-- Expansion of the adjoint Euclidean minimal-coupling square $(\vec{\nabla} + \vec{F})^2 \psi$ for
$C^2$ $\psi$ and differentiable $\vec{F}$. -/
theorem euclMagSqPlus_eq {F : Vec3 → Vec3} {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x) :
    euclMagSqPlus F ψ x =
      laplacian ψ x + 2 * inner ℝ (F x) (grad ψ x) + div F x * ψ x + ‖F x‖ ^ 2 * ψ x := by
  rw [euclMagSqPlus_eq_euclMagSqMinus_neg,
    euclMagSqMinus_eq hψ hF0.fun_neg hF1.fun_neg hF2.fun_neg]
  have hdiv : div (fun y ↦ -F y) x = -div F x := by
    simp only [div_def, PiLp.neg_apply, partialDeriv_neg]
    ring
  rw [hdiv, inner_neg_left, norm_neg]
  ring

/-- Minimal-coupling decomposition of the Fokker-Planck operator at $\nu = 1/2$:
$L^* \rho = \frac{1}{2}(\vec{\nabla} - \vec{F})^2 \rho - \mathcal{V}\rho$. -/
theorem fokkerPlanckOp_half_eq {F : Vec3 → Vec3} {ρ : Vec3 → ℝ} {x : Vec3}
    (hρ : ContDiffAt ℝ 2 ρ x)
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x) :
    fokkerPlanckOp (1 / 2) F ρ x =
      (1 / 2 : ℝ) * euclMagSqMinus F ρ x - auxPotential F x * ρ x := by
  have h1ρ : DifferentiableAt ℝ ρ x := hρ.differentiableAt (by norm_num)
  rw [fokkerPlanckOp_eq_sub h1ρ hF0 hF1 hF2,
    euclMagSqMinus_eq hρ hF0 hF1 hF2, auxPotential_def]
  ring

/-- Minimal-coupling decomposition of the diffusion generator at $\nu = 1/2$:
$L u = \frac{1}{2}(\vec{\nabla} + \vec{F})^2 u - \mathcal{V} u$. -/
theorem diffusionGen_half_eq {F : Vec3 → Vec3} {u : Vec3 → ℝ} {x : Vec3}
    (hu : ContDiffAt ℝ 2 u x)
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x) :
    diffusionGen (1 / 2) F u x =
      (1 / 2 : ℝ) * euclMagSqPlus F u x - auxPotential F x * u x := by
  rw [diffusionGen_def, euclMagSqPlus_eq hu hF0 hF1 hF2, auxPotential_def]
  ring

/-- Divergenceless drift symmetry: when $\vec{\nabla}\cdot\vec{F}(x) = 0$, the Fokker-Planck
operator at $\nu = 1/2$ coincides with the diffusion generator for $-\vec{F}$. -/
theorem fokkerPlanckOp_half_eq_diffusionGen_neg {F : Vec3 → Vec3} {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : DifferentiableAt ℝ ψ x)
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x)
    (hdiv : div F x = 0) :
    fokkerPlanckOp (1 / 2) F ψ x = diffusionGen (1 / 2) (fun y ↦ -F y) ψ x := by
  rw [fokkerPlanckOp_eq_sub hψ hF0 hF1 hF2, diffusionGen_def, hdiv, inner_neg_left]
  ring

/-- Helmholtz-type decomposition $\vec{F} = -\vec{\nabla}\phi + \vec{A}$ implies
$\vec{\nabla}\times(\vec{F} - \vec{A}) = \vec{0}$ for any $C^2$ scalar potential $\phi$. -/
theorem curl_sub_rotational_eq_zero {F A : Vec3 → Vec3} {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hdecomp : ∀ y, F y = -grad φ y + A y) :
    curl (fun y ↦ F y - A y) x = 0 := by
  have heq : (fun y ↦ F y - A y) = (fun y ↦ -grad φ y) := by
    ext y
    rw [hdecomp y]
    abel_nf
  rw [heq]
  have hc := curl_grad_eq_zero hφ
  apply vec3_ext
  · have hc0 : curl (grad φ) x 0 = 0 := by simp [hc]
    simp only [curl_apply_zero] at hc0
    simp only [curl_apply_zero, PiLp.neg_apply, PiLp.zero_apply, partialDeriv_neg]
    linarith
  · have hc1 : curl (grad φ) x 1 = 0 := by simp [hc]
    simp only [curl_apply_one] at hc1
    simp only [curl_apply_one, PiLp.neg_apply, PiLp.zero_apply, partialDeriv_neg]
    linarith
  · have hc2 : curl (grad φ) x 2 = 0 := by simp [hc]
    simp only [curl_apply_two] at hc2
    simp only [curl_apply_two, PiLp.neg_apply, PiLp.zero_apply, partialDeriv_neg]
    linarith

/-- Conservative specialization: when $\vec{F} = -\vec{\nabla}\phi$, the auxiliary potential
simplifies to
$\mathcal{V}(\vec{x}) = \frac{1}{2}[\|\vec{\nabla}\phi(\vec{x})\|^2 - \Delta\phi(\vec{x})]$. -/
theorem auxPotential_conservative {F : Vec3 → Vec3} {φ : Vec3 → ℝ} {x : Vec3}
    (hcons : ∀ y, F y = -grad φ y) :
    auxPotential F x = (1 / 2 : ℝ) * (‖grad φ x‖ ^ 2 - laplacian φ x) := by
  have heq : F = (fun y ↦ -grad φ y) := funext hcons
  rw [auxPotential_def, heq, norm_neg]
  have hdiv : div (fun y ↦ -grad φ y) x = -laplacian φ x := by
    simp only [div_def, laplacian_def, PiLp.neg_apply,
      grad_apply_zero, grad_apply_one, grad_apply_two, partialDeriv_neg]
    ring
  rw [hdiv]
  ring

/-! ### Section 3.1: Euclidean Path-Integral Lagrangian and Magnetic Dynamics -/

/-- Time-dependent auxiliary potential $\mathcal{V}(t, x) = \frac{1}{2}[(\vec{\nabla}\cdot\vec{F})
(t, x) + \|\vec{F}(t, x)\|^2]$. -/
noncomputable def auxPotentialTD (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  auxPotential (F t) x

theorem auxPotentialTD_def (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    auxPotentialTD F t x = auxPotential (F t) x := by rfl

@[simp]
theorem auxPotentialTD_apply (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    auxPotentialTD F t x = auxPotential (F t) x := by rfl

/-- Euclidean path-integral Lagrangian
$\mathcal{L}(t, x, v) = \frac{1}{2}\|v - \vec{F}(t, x)\|^2 +
\frac{1}{2}\vec{\nabla}\cdot\vec{F}(t, x)$. -/
noncomputable def euclLagrangian (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3) : ℝ :=
  (1 / 2 : ℝ) * ‖v - F t x‖ ^ 2 + (1 / 2 : ℝ) * div (F t) x

theorem euclLagrangian_def (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3) :
    euclLagrangian F t x v =
      (1 / 2 : ℝ) * ‖v - F t x‖ ^ 2 + (1 / 2 : ℝ) * div (F t) x := by rfl

/-- Expanded form of the Euclidean Lagrangian:
$\mathcal{L}(t, x, v) = \frac{1}{2}\|v\|^2 - v\cdot\vec{F}(t, x) + \mathcal{V}(t, x)$. -/
theorem euclLagrangian_eq_expanded (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3) :
    euclLagrangian F t x v =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - inner ℝ v (F t x) + auxPotentialTD F t x := by
  rw [euclLagrangian_def, auxPotentialTD_def, auxPotential_def,
    normSq_eq_coord (v - F t x), normSq_eq_coord v, normSq_eq_coord (F t x), inner_eq_coord]
  simp only [PiLp.sub_apply]
  ring

/-- Antisymmetric magnetic matrix $B_{ij}(x) = \partial_j F_i(x) - \partial_i F_j(x)$. -/
noncomputable def magneticMatrix (F : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun y ↦ F y i) x - partialDeriv i (fun y ↦ F y j) x

theorem magneticMatrix_def (F : Vec3 → Vec3) (x : Vec3) :
    magneticMatrix F x =
      Matrix.of fun i j ↦ partialDeriv j (fun y ↦ F y i) x - partialDeriv i (fun y ↦ F y j) x := by
  rfl

@[simp]
theorem magneticMatrix_apply (F : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    magneticMatrix F x i j =
      partialDeriv j (fun y ↦ F y i) x - partialDeriv i (fun y ↦ F y j) x := by rfl

/-- Skew-symmetry $B_{ji}(x) = -B_{ij}(x)$ of the magnetic matrix. -/
theorem magneticMatrix_skew (F : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    magneticMatrix F x j i = -magneticMatrix F x i j := by
  simp only [magneticMatrix_apply]
  ring

/-- Action of the magnetic matrix $B(x)$ on a velocity vector $v \in \mathbb{R}^3$ equals
$-\vec{v} \times (\vec{\nabla}\times\vec{F})(x)$ componentwise. -/
theorem magneticMatrix_mulVec_apply (F : Vec3 → Vec3) (x v : Vec3) (i : Fin 3) :
    Matrix.mulVec (magneticMatrix F x) v i = (-cross v (curl F x)) i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      magneticMatrix_apply, PiLp.neg_apply,
      cross_apply_zero, cross_apply_one, cross_apply_two,
      curl_apply_zero, curl_apply_one, curl_apply_two] <;>
    ring

/-- Vector form of $B(x) v = -\vec{v} \times (\vec{\nabla}\times\vec{F})(x)$. -/
theorem magneticMatrix_mulVec_eq_neg_cross_curl (F : Vec3 → Vec3) (x v : Vec3) :
    vec3
      (Matrix.mulVec (magneticMatrix F x) v 0)
      (Matrix.mulVec (magneticMatrix F x) v 1)
      (Matrix.mulVec (magneticMatrix F x) v 2) =
    -cross v (curl F x) := by
  apply vec3_ext <;> simp [magneticMatrix_mulVec_apply]

/-- Orthogonality of the Euclidean magnetic force $-\vec{v} \times (\vec{\nabla}\times\vec{F})(x)$
to the velocity $\vec{v}$. -/
theorem magneticForce_perp_velocity (F : Vec3 → Vec3) (x v : Vec3) :
    inner ℝ (-cross v (curl F x)) v = 0 := by
  rw [inner_neg_left, cross_self_dot_zero, neg_zero]

/-- Partial time derivative $\partial_t \vec{F}(t, x)$ of a time-dependent vector field. -/
noncomputable def timeDerivVec (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Vec3 :=
  vec3
    (deriv (fun s ↦ F s x 0) t)
    (deriv (fun s ↦ F s x 1) t)
    (deriv (fun s ↦ F s x 2) t)

theorem timeDerivVec_def (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    timeDerivVec F t x =
      vec3
        (deriv (fun s ↦ F s x 0) t)
        (deriv (fun s ↦ F s x 1) t)
        (deriv (fun s ↦ F s x 2) t) := by rfl

@[simp]
theorem timeDerivVec_apply_zero (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    timeDerivVec F t x 0 = deriv (fun s ↦ F s x 0) t := by
  rw [timeDerivVec_def, vec3_apply_zero]

@[simp]
theorem timeDerivVec_apply_one (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    timeDerivVec F t x 1 = deriv (fun s ↦ F s x 1) t := by
  rw [timeDerivVec_def, vec3_apply_one]

@[simp]
theorem timeDerivVec_apply_two (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    timeDerivVec F t x 2 = deriv (fun s ↦ F s x 2) t := by
  rw [timeDerivVec_def, vec3_apply_two]

private theorem differentiableAt_auxPotentialTD {F : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hF0 : ContDiffAt ℝ 2 (fun y ↦ F t y 0) x)
    (hF1 : ContDiffAt ℝ 2 (fun y ↦ F t y 1) x)
    (hF2 : ContDiffAt ℝ 2 (fun y ↦ F t y 2) x) :
    DifferentiableAt ℝ (auxPotentialTD F t) x :=
  ((differentiableAt_div hF0 hF1 hF2).fun_add
    (differentiableAt_normSq_field
      (hF0.differentiableAt (by norm_num))
      (hF1.differentiableAt (by norm_num))
      (hF2.differentiableAt (by norm_num)))).const_mul (1 / 2 : ℝ)

private theorem differentiableAt_euclLagrangian_pos {F : ℝ → Vec3 → Vec3} {t : ℝ} {x v : Vec3}
    (hF0 : ContDiffAt ℝ 2 (fun y ↦ F t y 0) x)
    (hF1 : ContDiffAt ℝ 2 (fun y ↦ F t y 1) x)
    (hF2 : ContDiffAt ℝ 2 (fun y ↦ F t y 2) x) :
    DifferentiableAt ℝ (fun y ↦ euclLagrangian F t y v) x := by
  have hexp : (fun y ↦ euclLagrangian F t y v) =
      (fun y ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2 -
        (v 0 * F t y 0 + v 1 * F t y 1 + v 2 * F t y 2)) + auxPotentialTD F t y) := by
    ext y; rw [euclLagrangian_eq_expanded, inner_eq_coord]
  have hd0 := (differentiableAt_const (v 0)).fun_mul (hF0.differentiableAt (by norm_num))
  have hd1 := (differentiableAt_const (v 1)).fun_mul (hF1.differentiableAt (by norm_num))
  have hd2 := (differentiableAt_const (v 2)).fun_mul (hF2.differentiableAt (by norm_num))
  rw [hexp]
  exact ((differentiableAt_const _).fun_sub ((hd0.fun_add hd1).fun_add hd2)).fun_add
    (differentiableAt_auxPotentialTD hF0 hF1 hF2)

private theorem partialDeriv_euclLagrangian_pos {F : ℝ → Vec3 → Vec3} {t : ℝ} {x v : Vec3}
    (hF0 : ContDiffAt ℝ 2 (fun y ↦ F t y 0) x)
    (hF1 : ContDiffAt ℝ 2 (fun y ↦ F t y 1) x)
    (hF2 : ContDiffAt ℝ 2 (fun y ↦ F t y 2) x)
    (i : Fin 3) :
    partialDeriv i (fun y ↦ euclLagrangian F t y v) x =
      partialDeriv i (auxPotentialTD F t) x -
        (v 0 * partialDeriv i (fun y ↦ F t y 0) x +
         v 1 * partialDeriv i (fun y ↦ F t y 1) x +
         v 2 * partialDeriv i (fun y ↦ F t y 2) x) := by
  have hexp : (fun y ↦ euclLagrangian F t y v) =
      (fun y ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2 -
        (v 0 * F t y 0 + v 1 * F t y 1 + v 2 * F t y 2)) + auxPotentialTD F t y) := by
    ext y; rw [euclLagrangian_eq_expanded, inner_eq_coord]
  have hd0 := (differentiableAt_const (v 0)).fun_mul (hF0.differentiableAt (by norm_num))
  have hd1 := (differentiableAt_const (v 1)).fun_mul (hF1.differentiableAt (by norm_num))
  have hd2 := (differentiableAt_const (v 2)).fun_mul (hF2.differentiableAt (by norm_num))
  rw [hexp,
    partialDeriv_add
      ((differentiableAt_const _).fun_sub ((hd0.fun_add hd1).fun_add hd2))
      (differentiableAt_auxPotentialTD hF0 hF1 hF2),
    partialDeriv_sub (differentiableAt_const _) ((hd0.fun_add hd1).fun_add hd2),
    partialDeriv_const,
    partialDeriv_add (hd0.fun_add hd1) hd2, partialDeriv_add hd0 hd1,
    partialDeriv_const_mul _ (hF0.differentiableAt (by norm_num)),
    partialDeriv_const_mul _ (hF1.differentiableAt (by norm_num)),
    partialDeriv_const_mul _ (hF2.differentiableAt (by norm_num))]
  ring

private theorem differentiableAt_euclLagrangian_vel (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3) :
    DifferentiableAt ℝ (fun w ↦ euclLagrangian F t x w) v := by
  have hexp : (fun w ↦ euclLagrangian F t x w) =
      (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - inner ℝ w (F t x) + auxPotentialTD F t x) := by
    ext w; exact euclLagrangian_eq_expanded F t x w
  rw [hexp]
  exact (((differentiableAt_normSq_vec v).const_mul (1 / 2 : ℝ)).fun_sub
    (differentiableAt_inner_right (F t x) v)).fun_add (differentiableAt_const _)

private theorem partialDeriv_euclLagrangian_vel (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3)
    (i : Fin 3) :
    partialDeriv i (fun w ↦ euclLagrangian F t x w) v = v i - F t x i := by
  have hexp : (fun w ↦ euclLagrangian F t x w) =
      (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - inner ℝ w (F t x) + auxPotentialTD F t x) := by
    ext w; exact euclLagrangian_eq_expanded F t x w
  rw [hexp,
    partialDeriv_add
      (((differentiableAt_normSq_vec v).const_mul (1 / 2 : ℝ)).fun_sub
        (differentiableAt_inner_right (F t x) v))
      (differentiableAt_const _),
    partialDeriv_sub ((differentiableAt_normSq_vec v).const_mul (1 / 2 : ℝ))
      (differentiableAt_inner_right (F t x) v),
    partialDeriv_const_mul _ (differentiableAt_normSq_vec v),
    partialDeriv_normSq_coord, partialDeriv_inner_right, partialDeriv_const]
  ring

private theorem euclEulerLagrange_residual
    {F : ℝ → Vec3 → Vec3} {x : ℝ → Vec3} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t)
    (hF_joint : ∀ i : Fin 3, DifferentiableAt ℝ (fun p : ℝ × Vec3 ↦ F p.1 p.2 i) (t, x t))
    (hF_space : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y ↦ F t y i) (x t)) (i : Fin 3) :
    partialDeriv i (fun y ↦ euclLagrangian F t y (deriv x t)) (x t) -
      deriv (fun s ↦ partialDeriv i (fun w ↦ euclLagrangian F s (x s) w) (deriv x s)) t =
    -(deriv (deriv x) t i) +
      (grad (auxPotentialTD F t) (x t) + timeDerivVec F t (x t) -
        cross (deriv x t) (curl (F t) (x t))) i := by
  have hx1 : DifferentiableAt ℝ x t := hx.differentiableAt (by norm_num)
  have hdx1 : DifferentiableAt ℝ (deriv x) t :=
    ((hx.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hvel_eq :
      (fun s ↦ partialDeriv i (fun w ↦ euclLagrangian F s (x s) w) (deriv x s)) =
        (fun s ↦ deriv x s i - F s (x s) i) := by
    ext s; exact partialDeriv_euclLagrangian_vel F s (x s) (deriv x s) i
  have hdxi_hd : HasDerivAt (fun s ↦ deriv x s i)
      ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (deriv (deriv x) t)) t := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hdx1.hasDerivAt
  have hFsi_hd : HasDerivAt (fun s ↦ F s (x s) i)
      (fderiv ℝ (fun p : ℝ × Vec3 ↦ F p.1 p.2 i) (t, x t) (1, deriv x t)) t := by
    simpa [Function.comp_def] using (hF_joint i).hasFDerivAt.comp_hasDerivAt t
      (((hasFDerivAt_id t).prodMk hx1.hasFDerivAt).hasDerivAt)
  rw [partialDeriv_euclLagrangian_pos (hF_space 0) (hF_space 1) (hF_space 2) i, hvel_eq,
    (hdxi_hd.differentiableAt.hasDerivAt.fun_sub hFsi_hd.differentiableAt.hasDerivAt).deriv,
    deriv_coord_eq hdx1 i, deriv_comp_curve (hF_joint i) hx1]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.sub_apply,
      grad_apply_zero, grad_apply_one, grad_apply_two,
      timeDerivVec_apply_zero, timeDerivVec_apply_one, timeDerivVec_apply_two,
      cross_apply_zero, cross_apply_one, cross_apply_two,
      curl_apply_zero, curl_apply_one, curl_apply_two] <;>
    ring

/-- Euclidean Euler-Lagrange equations for the path-integral Lagrangian $\mathcal{L}$:
$\frac{\partial\mathcal{L}}{\partial x_i} -
\frac{d}{dt}\frac{\partial\mathcal{L}}{\partial\dot{x}_i} = 0$ ($i = 0, 1, 2$) holds if and
only if $\ddot{x}(t) = \vec{\nabla}\mathcal{V}(t, x(t)) + \partial_t\vec{F}(t, x(t)) -
\dot{x}(t)\times(\vec{\nabla}\times\vec{F}(t))(x(t))$. -/
theorem euclEulerLagrange_iff
    {F : ℝ → Vec3 → Vec3} {x : ℝ → Vec3} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t)
    (hF_joint : ∀ i : Fin 3, DifferentiableAt ℝ (fun p : ℝ × Vec3 ↦ F p.1 p.2 i) (t, x t))
    (hF_space : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y ↦ F t y i) (x t)) :
    (∀ i : Fin 3,
      partialDeriv i (fun y ↦ euclLagrangian F t y (deriv x t)) (x t) -
        deriv (fun s ↦ partialDeriv i (fun w ↦ euclLagrangian F s (x s) w) (deriv x s)) t = 0) ↔
    deriv (deriv x) t =
      grad (auxPotentialTD F t) (x t) + timeDerivVec F t (x t) -
        cross (deriv x t) (curl (F t) (x t)) := by
  have hres := euclEulerLagrange_residual hx hF_joint hF_space
  constructor
  · intro h
    apply vec3_ext
    · have h0 := h 0; rw [hres 0] at h0; linarith
    · have h1 := h 1; rw [hres 1] at h1; linarith
    · have h2 := h 2; rw [hres 2] at h2; linarith
  · intro h i
    rw [hres i, h]
    ring

/-! ### Classical Sign Reversal and Remark 3: Electromagnetic Gauge Invariance -/

/-- Classical (non-Euclidean) Lagrangian
$L_{\mathrm{class}}(t, x, v) = \frac{1}{2}\|v\|^2 - [\mathcal{V}(t, x) - v\cdot\vec{F}(t, x)]$. -/
noncomputable def classLagrangian (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - (auxPotentialTD F t x - inner ℝ v (F t x))

theorem classLagrangian_def (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3) :
    classLagrangian F t x v =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - (auxPotentialTD F t x - inner ℝ v (F t x)) := by rfl

/-- Relation $L_{\mathrm{class}}(t, x, v) = \|v\|^2 - \mathcal{L}(t, x, v)$ between the classical
and Euclidean Lagrangians. -/
theorem classLagrangian_eq_sub_euclLagrangian (F : ℝ → Vec3 → Vec3) (t : ℝ) (x v : Vec3) :
    classLagrangian F t x v = ‖v‖ ^ 2 - euclLagrangian F t x v := by
  rw [classLagrangian_def, euclLagrangian_eq_expanded]
  ring

/-- Classical Euler-Lagrange equations yield the opposite-sign Lorentz-type acceleration:
$\ddot{x}(t) = -[\vec{\nabla}\mathcal{V}(t, x(t)) + \partial_t\vec{F}(t, x(t)) -
\dot{x}(t)\times(\vec{\nabla}\times\vec{F}(t))(x(t))]$. -/
theorem classEulerLagrange_iff
    {F : ℝ → Vec3 → Vec3} {x : ℝ → Vec3} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t)
    (hF_joint : ∀ i : Fin 3, DifferentiableAt ℝ (fun p : ℝ × Vec3 ↦ F p.1 p.2 i) (t, x t))
    (hF_space : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y ↦ F t y i) (x t)) :
    (∀ i : Fin 3,
      partialDeriv i (fun y ↦ classLagrangian F t y (deriv x t)) (x t) -
        deriv (fun s ↦ partialDeriv i (fun w ↦ classLagrangian F s (x s) w) (deriv x s)) t = 0) ↔
    deriv (deriv x) t =
      -(grad (auxPotentialTD F t) (x t) + timeDerivVec F t (x t) -
        cross (deriv x t) (curl (F t) (x t))) := by
  have hx1 : DifferentiableAt ℝ x t := hx.differentiableAt (by norm_num)
  have hdx1 : DifferentiableAt ℝ (deriv x) t :=
    ((hx.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hres (i : Fin 3) :
      partialDeriv i (fun y ↦ classLagrangian F t y (deriv x t)) (x t) -
        deriv (fun s ↦ partialDeriv i (fun w ↦ classLagrangian F s (x s) w) (deriv x s)) t =
      -(deriv (deriv x) t i) -
        (grad (auxPotentialTD F t) (x t) + timeDerivVec F t (x t) -
          cross (deriv x t) (curl (F t) (x t))) i := by
    have hpos_eq : (fun y ↦ classLagrangian F t y (deriv x t)) =
        (fun y ↦ ‖deriv x t‖ ^ 2 - euclLagrangian F t y (deriv x t)) := by
      ext y; exact classLagrangian_eq_sub_euclLagrangian F t y (deriv x t)
    have hvel_eq :
        (fun s ↦ partialDeriv i (fun w ↦ classLagrangian F s (x s) w) (deriv x s)) =
          (fun s ↦ 2 * deriv x s i -
            partialDeriv i (fun w ↦ euclLagrangian F s (x s) w) (deriv x s)) := by
      ext s
      have hw : (fun w ↦ classLagrangian F s (x s) w) =
          (fun w ↦ ‖w‖ ^ 2 - euclLagrangian F s (x s) w) := by
        ext w; exact classLagrangian_eq_sub_euclLagrangian F s (x s) w
      rw [hw, partialDeriv_sub (differentiableAt_normSq_vec _)
        (differentiableAt_euclLagrangian_vel F s (x s) (deriv x s)), partialDeriv_normSq_coord]
    have hdxi_hd : HasDerivAt (fun s ↦ deriv x s i)
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (deriv (deriv x) t)) t := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hdx1.hasDerivAt
    have hFsi_hd : HasDerivAt (fun s ↦ F s (x s) i)
        (fderiv ℝ (fun p : ℝ × Vec3 ↦ F p.1 p.2 i) (t, x t) (1, deriv x t)) t := by
      simpa [Function.comp_def] using (hF_joint i).hasFDerivAt.comp_hasDerivAt t
        (((hasFDerivAt_id t).prodMk hx1.hasFDerivAt).hasDerivAt)
    have hvel_eucl_diff : DifferentiableAt ℝ
        (fun s ↦ partialDeriv i (fun w ↦ euclLagrangian F s (x s) w) (deriv x s)) t := by
      have he : (fun s ↦ partialDeriv i (fun w ↦ euclLagrangian F s (x s) w) (deriv x s)) =
          (fun s ↦ deriv x s i - F s (x s) i) := by
        ext s; exact partialDeriv_euclLagrangian_vel F s (x s) (deriv x s) i
      rw [he]
      exact hdxi_hd.differentiableAt.fun_sub hFsi_hd.differentiableAt
    have heucl := euclEulerLagrange_residual hx hF_joint hF_space i
    rw [hpos_eq, partialDeriv_sub (differentiableAt_const _)
        (differentiableAt_euclLagrangian_pos (hF_space 0) (hF_space 1) (hF_space 2)),
      partialDeriv_const, hvel_eq,
      ((hdxi_hd.differentiableAt.const_mul 2).hasDerivAt.fun_sub hvel_eucl_diff.hasDerivAt).deriv,
      deriv_const_mul 2 hdxi_hd.differentiableAt, deriv_coord_eq hdx1 i]
    linarith
  constructor
  · intro h
    apply vec3_ext
    · have h0 := h 0; rw [hres 0] at h0; simp only [PiLp.neg_apply]; linarith
    · have h1 := h 1; rw [hres 1] at h1; simp only [PiLp.neg_apply]; linarith
    · have h2 := h 2; rw [hres 2] at h2; simp only [PiLp.neg_apply]; linarith
  · intro h i
    rw [hres i, h]
    simp only [PiLp.neg_apply]
    ring

/-- Electric field $\vec{E}(t, x) = -\vec{\nabla}\phi(t, x) - \partial_t \vec{F}(t, x)$
associated with potentials $(\vec{F}, \phi)$. -/
noncomputable def electricField (F : ℝ → Vec3 → Vec3) (φ : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : Vec3 :=
  -grad (φ t) x - timeDerivVec F t x

theorem electricField_def (F : ℝ → Vec3 → Vec3) (φ : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    electricField F φ t x = -grad (φ t) x - timeDerivVec F t x := by rfl

/-- Magnetic field $\vec{B}(t, x) = (\vec{\nabla}\times\vec{F})(t, x)$ associated with vector
potential $\vec{F}$. -/
noncomputable def magneticField (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Vec3 :=
  curl (F t) x

theorem magneticField_def (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    magneticField F t x = curl (F t) x := by rfl

/-- Gauge-transformed vector potential $\vec{G}(t, x) = \vec{F}(t, x) + \vec{\nabla}\eta(t, x)$. -/
noncomputable def gaugeTransformVec (F : ℝ → Vec3 → Vec3) (η : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : Vec3 :=
  F t x + grad (η t) x

theorem gaugeTransformVec_def (F : ℝ → Vec3 → Vec3) (η : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    gaugeTransformVec F η t x = F t x + grad (η t) x := by rfl

/-- Gauge-transformed scalar potential $\Phi(t, x) = \phi(t, x) - \partial_t\eta(t, x)$. -/
noncomputable def gaugeTransformScalar (φ η : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : ℝ :=
  φ t x - deriv (fun s ↦ η s x) t

theorem gaugeTransformScalar_def (φ η : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    gaugeTransformScalar φ η t x = φ t x - deriv (fun s ↦ η s x) t := by rfl

/-- Electromagnetic gauge invariance: under $\vec{G} = \vec{F} + \vec{\nabla}\eta$ and
$\Phi = \phi - \partial_t\eta$ with $C^2$ gauge function $\eta$, both the electric field
$\vec{E} = -\vec{\nabla}\Phi - \partial_t\vec{G}$ and the magnetic field
$\vec{B} = \vec{\nabla}\times\vec{G}$ remain invariant. -/
theorem electromagnetic_gauge_invariance
    {F : ℝ → Vec3 → Vec3} {φ η : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hφ : DifferentiableAt ℝ (φ t) x)
    (hFt : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F t y i) x)
    (hFs : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ F s x i) t)
    (hη : ContDiffAt ℝ 2 (Function.uncurry η) (t, x)) :
    electricField (gaugeTransformVec F η) (gaugeTransformScalar φ η) t x =
      electricField F φ t x ∧
    magneticField (gaugeTransformVec F η) t x = magneticField F t x := by
  let g : ℝ × Vec3 → ℝ := Function.uncurry η
  have hnb : ∀ᶠ p in nhds (t, x), ContDiffAt ℝ 2 g p := hη.eventually (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) (t, x) :=
    (hη.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hηt : ContDiffAt ℝ 2 (η t) x :=
    hη.comp x ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
  have hd_dt_η : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ η s y) t) x := by
    have hev : ∀ᶠ y in nhds x,
        deriv (fun s ↦ η s y) t = fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3)) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hnb] with y hy
      exact timeDeriv_eq_fderiv_of_contDiffAt hy
    have hf1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g (t, y) ((1 : ℝ), (0 : Vec3))) x :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).differentiableAt).comp x
        (hdiff.comp x (HasFDerivAt.prodMk (hasFDerivAt_const t x)
          (hasFDerivAt_id x)).differentiableAt)
    exact hf1.congr_of_eventuallyEq hev
  have hd_grad_η : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ partialDeriv i (η s) x) t := by
    intro i
    have hev : ∀ᶠ s in nhds t,
        partialDeriv i (η s) x = fderiv ℝ g (s, x) ((0 : ℝ), stdBasis i) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnb] with s hs
      exact partialDeriv_eq_fderiv_of_contDiffAt hs i
    have hf1 : DifferentiableAt ℝ (fun s ↦ fderiv ℝ g (s, x) ((0 : ℝ), stdBasis i)) t :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), stdBasis i)).differentiableAt).comp t
        (hdiff.comp t (((hasFDerivAt_id t).prodMk
          (hasFDerivAt_const x t)).hasDerivAt).differentiableAt)
    exact hf1.congr_of_eventuallyEq hev
  have hgs : gaugeTransformScalar φ η t = fun y ↦ φ t y - deriv (fun s ↦ η s y) t := by
    ext y; exact gaugeTransformScalar_def φ η t y
  have hgrad0 : (fun y ↦ grad (η t) y 0) = partialDeriv 0 (η t) := by
    ext y; exact grad_apply_zero (η t) y
  have hgrad1 : (fun y ↦ grad (η t) y 1) = partialDeriv 1 (η t) := by
    ext y; exact grad_apply_one (η t) y
  have hgrad2 : (fun y ↦ grad (η t) y 2) = partialDeriv 2 (η t) := by
    ext y; exact grad_apply_two (η t) y
  have hE : ∀ i : Fin 3,
      electricField (gaugeTransformVec F η) (gaugeTransformScalar φ η) t x i =
        electricField F φ t x i := by
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        electricField_def, gaugeTransformVec_def, hgs,
        PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply,
        grad_apply_zero, grad_apply_one, grad_apply_two,
        timeDerivVec_apply_zero, timeDerivVec_apply_one, timeDerivVec_apply_two]
    · rw [partialDeriv_sub (f := φ t) (g := fun y ↦ deriv (fun s ↦ η s y) t) hφ hd_dt_η,
        ((hFs 0).hasDerivAt.fun_add (hd_grad_η 0).hasDerivAt).deriv,
        partialDeriv_timeDeriv_comm hη 0]
      ring
    · rw [partialDeriv_sub (f := φ t) (g := fun y ↦ deriv (fun s ↦ η s y) t) hφ hd_dt_η,
        ((hFs 1).hasDerivAt.fun_add (hd_grad_η 1).hasDerivAt).deriv,
        partialDeriv_timeDeriv_comm hη 1]
      ring
    · rw [partialDeriv_sub (f := φ t) (g := fun y ↦ deriv (fun s ↦ η s y) t) hφ hd_dt_η,
        ((hFs 2).hasDerivAt.fun_add (hd_grad_η 2).hasDerivAt).deriv,
        partialDeriv_timeDeriv_comm hη 2]
      ring
  have hc0 : curl (grad (η t)) x 0 = 0 := by simp [curl_grad_eq_zero hηt]
  have hc1 : curl (grad (η t)) x 1 = 0 := by simp [curl_grad_eq_zero hηt]
  have hc2 : curl (grad (η t)) x 2 = 0 := by simp [curl_grad_eq_zero hηt]
  simp only [curl_apply_zero, curl_apply_one, curl_apply_two, hgrad0, hgrad1, hgrad2] at hc0 hc1 hc2
  have hB : ∀ i : Fin 3,
      magneticField (gaugeTransformVec F η) t x i = magneticField F t x i := by
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        magneticField_def, gaugeTransformVec_def, PiLp.add_apply,
        curl_apply_zero, curl_apply_one, curl_apply_two,
        grad_apply_zero, grad_apply_one, grad_apply_two]
    · rw [partialDeriv_add (f := fun y ↦ F t y 2) (g := partialDeriv 2 (η t))
            (hFt 2) (differentiableAt_partialDeriv hηt 2),
        partialDeriv_add (f := fun y ↦ F t y 1) (g := partialDeriv 1 (η t))
            (hFt 1) (differentiableAt_partialDeriv hηt 1)]
      linarith
    · rw [partialDeriv_add (f := fun y ↦ F t y 0) (g := partialDeriv 0 (η t))
            (hFt 0) (differentiableAt_partialDeriv hηt 0),
        partialDeriv_add (f := fun y ↦ F t y 2) (g := partialDeriv 2 (η t))
            (hFt 2) (differentiableAt_partialDeriv hηt 2)]
      linarith
    · rw [partialDeriv_add (f := fun y ↦ F t y 1) (g := partialDeriv 1 (η t))
            (hFt 1) (differentiableAt_partialDeriv hηt 1),
        partialDeriv_add (f := fun y ↦ F t y 0) (g := partialDeriv 0 (η t))
            (hFt 0) (differentiableAt_partialDeriv hηt 0)]
      linarith
  exact ⟨vec3_ext (hE 0) (hE 1) (hE 2), vec3_ext (hB 0) (hB 1) (hB 2)⟩

/-- Remark 3 gauge sensitivity of the backward diffusion generator: replacing $\vec{F}$ by
$\vec{F} + \vec{\nabla}\eta$ shifts $L u$ by $\vec{\nabla}\eta \cdot \vec{\nabla} u$. -/
theorem diffusionGen_gauge_shift (ν : ℝ) (F : Vec3 → Vec3) (η u : Vec3 → ℝ) (x : Vec3) :
    diffusionGen ν (fun y ↦ F y + grad η y) u x =
      diffusionGen ν F u x + inner ℝ (grad η x) (grad u x) := by
  rw [diffusionGen_def, diffusionGen_def, inner_add_left]
  ring

/-- Remark 3 gauge sensitivity of the Fokker-Planck operator: replacing $\vec{F}$ by
$\vec{F} + \vec{\nabla}\eta$ shifts $L^*\rho$ by $-\vec{\nabla}\cdot(\rho\vec{\nabla}\eta)$
for differentiable $\rho, \vec{F}$ and $C^2$ $\eta$. -/
theorem fokkerPlanckOp_gauge_shift {ν : ℝ} {F : Vec3 → Vec3} {η ρ : Vec3 → ℝ} {x : Vec3}
    (hρ : DifferentiableAt ℝ ρ x)
    (hF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hη : ContDiffAt ℝ 2 η x) :
    fokkerPlanckOp ν (fun y ↦ F y + grad η y) ρ x =
      fokkerPlanckOp ν F ρ x - div (fun y ↦ ρ y • grad η y) x := by
  have hd_grad (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ grad η y i) x := by
    have hc : (fun y ↦ grad η y i) = partialDeriv i η := by
      ext y; exact grad_apply η y i
    rw [hc]
    exact differentiableAt_partialDeriv hη i
  have hsplit (i : Fin 3) :
      partialDeriv i (fun y ↦ (ρ y • (F y + grad η y)) i) x =
        partialDeriv i (fun y ↦ (ρ y • F y) i) x +
          partialDeriv i (fun y ↦ (ρ y • grad η y) i) x := by
    have heq : (fun y ↦ (ρ y • (F y + grad η y)) i) =
        fun y ↦ ρ y * F y i + ρ y * grad η y i := by
      ext y; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    have h1 : (fun y ↦ (ρ y • F y) i) = fun y ↦ ρ y * F y i := funext fun _ ↦ rfl
    have h2 : (fun y ↦ (ρ y • grad η y) i) = fun y ↦ ρ y * grad η y i := funext fun _ ↦ rfl
    rw [heq, h1, h2, partialDeriv_add (hρ.fun_mul (hF i)) (hρ.fun_mul (hd_grad i))]
  rw [fokkerPlanckOp_def, fokkerPlanckOp_def, div_def, div_def, div_def,
    hsplit 0, hsplit 1, hsplit 2]
  ring

/-- Non-invariance witness for Remark 3: under the nontrivial gauge shift $\eta(x) = x_0$,
the diffusion generator $L u$ changes at $u(x) = x_0$. -/
theorem diffusionGen_gauge_sensitive :
    let η : Vec3 → ℝ := fun y ↦ y 0
    let u : Vec3 → ℝ := fun y ↦ y 0
    diffusionGen (1 / 2) (fun y ↦ (0 : Vec3) + grad η y) u 0 ≠
      diffusionGen (1 / 2) (fun _ ↦ 0) u 0 := by
  dsimp only
  rw [diffusionGen_gauge_shift]
  have hgrad : grad (fun y : Vec3 ↦ y 0) 0 = vec3 1 0 0 := by
    apply vec3_ext
    · simp [grad_apply_zero, partialDeriv_coord_proj]
    · simp [grad_apply_one, partialDeriv_coord_proj]
    · simp [grad_apply_two, partialDeriv_coord_proj]
  rw [hgrad, inner_vec3]
  norm_num

end Papers.arxiv_2302_10154
