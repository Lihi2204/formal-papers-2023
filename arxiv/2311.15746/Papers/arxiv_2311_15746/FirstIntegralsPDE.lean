module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.KeplerModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heisenberg Kepler System: First-Integral Lie Derivative, PDE, and Splitting

Formalization of the first-integral Lie derivative and coordinate PDE for the cylindrical
Heisenberg Kepler system, trajectory conservation, non-existence of non-trivial linear-in-momenta
(and affine-linear) first integrals, and parity splitting of non-homogeneous quadratic first
integrals.

## Main declarations

- **Lie derivative & PDE**: `HeisenbergKepler.keplerIntegralLieDeriv`,
  `HeisenbergKepler.keplerIntegralLieDeriv_eq_coord`,
  `HeisenbergKepler.keplerIntegralLieDeriv_eq_coord_rpow`,
  `HeisenbergKepler.const_on_trajectory_of_keplerIntegralLieDeriv_eq_zero`.
- **Linear integrals & quadratic splitting**: `HeisenbergKepler.eq_zero_of_linear_firstIntegral`,
  `HeisenbergKepler.quadratic_firstIntegral_splitting`,
  `HeisenbergKepler.eq_zero_of_quadratic_firstIntegral_linear_part`,
  `HeisenbergKepler.eq_zero_and_const_of_affine_firstIntegral`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`):
- `\label{PropFirstOrder}`: `eq_zero_of_linear_firstIntegral`,
  `eq_zero_and_const_of_affine_firstIntegral`.
- `\label{AppendixIntegrals}` & `\eqref{EqForIntegral}`: `keplerIntegralLieDeriv`,
  `keplerIntegralLieDeriv_eq_coord`, `keplerIntegralLieDeriv_eq_coord_rpow`,
  `const_on_trajectory_of_keplerIntegralLieDeriv_eq_zero`, `quadratic_firstIntegral_splitting`,
  `eq_zero_of_quadratic_firstIntegral_linear_part`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

/-! ### Private Calculus Helpers -/

section Helpers

private lemma fderiv_apply_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} {d : F}
    (hf : DifferentiableAt ℝ f x) (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) :
    fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v)
    ).comp_hasDerivAt (0 : ℝ) hline).unique hd

private lemma partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {i : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single i 1)) d 0) :
    Dynamics.partialDeriv i f x = d := by
  rw [Dynamics.partialDeriv_apply]; exact fderiv_apply_eq_of_hasDerivAt hf hd

private lemma hasDerivAt_coord_add_smul {n : ℕ} (u v : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (u + t • v) j) (v j) 0 := by
  rw [show (fun t : ℝ ↦ (u + t • v) j) = fun t : ℝ ↦ u j + t * v j from
    funext fun t ↦ by simp [smul_eq_mul]]
  simpa using (hasDerivAt_const (0 : ℝ) (u j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v j))

private lemma differentiableAt_fin5 (u : Fin 5 → ℝ) (i : Fin 5) :
    DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt

private lemma is_const_on_isPreconnected_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : f t = f t₀ := by
  have hord := isPreconnected_iff_ordConnected.mp hs
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousWithinAt
  have hseg : ∀ a b, a ∈ s → b ∈ s → a < b → f b = f a := fun a b ha hb hab ↦ by
    have hsub : Icc a b ⊆ s := hord.out ha hb
    refine constant_of_has_deriv_right_zero (hcont.mono hsub) (fun x hx ↦ ?_) b
      (right_mem_Icc.mpr hab.le)
    exact ((hf x (hsub (mem_Icc_of_Ico hx))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · exact hseg t₀ t ht₀ ht hlt
  · rfl
  · exact (hseg t t₀ ht ht₀ hgt).symm

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x * √x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one]

end Helpers

/-! ### 1. First-Integral Lie Derivative, Coordinate PDE, and Conservation -/

section LieDerivativeAndPDE

/-- Lie derivative `dF/dt = ∇F(u) · cylKeplerField k u` of an observable `F : (Fin 5 → ℝ) → ℝ`
along the cylindrical Kepler vector field `cylKeplerField k`. -/
noncomputable def keplerIntegralLieDeriv (k : ℝ) (F : (Fin 5 → ℝ) → ℝ) (u : Fin 5 → ℝ) : ℝ :=
  fderiv ℝ F u (cylKeplerField k u)

lemma keplerIntegralLieDeriv_def (k : ℝ) (F : (Fin 5 → ℝ) → ℝ) (u : Fin 5 → ℝ) :
    keplerIntegralLieDeriv k F u = fderiv ℝ F u (cylKeplerField k u) := rfl

@[simp, grind =] lemma keplerIntegralLieDeriv_apply (k : ℝ) (F : (Fin 5 → ℝ) → ℝ)
    (u : Fin 5 → ℝ) : keplerIntegralLieDeriv k F u = fderiv ℝ F u (cylKeplerField k u) := rfl

/-- Coordinate PDE expansion of `keplerIntegralLieDeriv k F u` with denominator `d * √d` where
`d = r^4 + 16 z^2`. -/
theorem keplerIntegralLieDeriv_eq_coord (k : ℝ) (F : (Fin 5 → ℝ) → ℝ) (u : Fin 5 → ℝ) :
    keplerIntegralLieDeriv k F u = Dynamics.partialDeriv 0 F u * u 3 +
      Dynamics.partialDeriv 1 F u * (u 4 / (u 0) ^ 2) + Dynamics.partialDeriv 2 F u * (u 4 / 2) +
      Dynamics.partialDeriv 3 F u * ((u 4) ^ 2 / (u 0) ^ 3 - 2 * k * (u 0) ^ 3 /
        (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2))) -
      Dynamics.partialDeriv 4 F u * (8 * k * (u 0) ^ 2 * u 2 /
        (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2))) := by
  rw [keplerIntegralLieDeriv_apply, Dynamics.fderiv_apply_eq_dotProduct_grad, dotProduct,
    Fin.sum_univ_five]
  simp only [Dynamics.grad_apply, cylKeplerField_zero, cylKeplerField_one, cylKeplerField_two,
    cylKeplerField_three, cylKeplerField_four]; ring

/-- Coordinate PDE expansion of `keplerIntegralLieDeriv k F u` with `(3 / 2)`-power denominator
`(r^4 + 16 z^2)^(3/2)`. -/
theorem keplerIntegralLieDeriv_eq_coord_rpow (k : ℝ) (F : (Fin 5 → ℝ) → ℝ) (u : Fin 5 → ℝ) :
    keplerIntegralLieDeriv k F u = Dynamics.partialDeriv 0 F u * u 3 +
      Dynamics.partialDeriv 1 F u * (u 4 / (u 0) ^ 2) + Dynamics.partialDeriv 2 F u * (u 4 / 2) +
      Dynamics.partialDeriv 3 F u * ((u 4) ^ 2 / (u 0) ^ 3 -
        2 * k * (u 0) ^ 3 / ((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ ((3 : ℝ) / 2)) -
      Dynamics.partialDeriv 4 F u *
        (8 * k * (u 0) ^ 2 * u 2 / ((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [keplerIntegralLieDeriv_eq_coord, mul_sqrt_eq_rpow_three_halves (by positivity)]

private lemma keplerIntegralLieDeriv_add (k : ℝ) {F G : (Fin 5 → ℝ) → ℝ} {u : Fin 5 → ℝ}
    (hF : DifferentiableAt ℝ F u) (hG : DifferentiableAt ℝ G u) :
    keplerIntegralLieDeriv k (fun w ↦ F w + G w) u =
      keplerIntegralLieDeriv k F u + keplerIntegralLieDeriv k G u := by
  simp only [keplerIntegralLieDeriv_apply, fderiv_fun_add hF hG, add_apply]

/-- Trajectory conservation: any observable `F` differentiable on `{u | u 0 ≠ 0}` whose Lie
derivative along `cylKeplerField k` vanishes on `{u | u 0 ≠ 0}` is constant along every
trajectory `γ` solving `cylKeplerField k` on a preconnected set `s` avoiding `r = 0`. -/
theorem const_on_trajectory_of_keplerIntegralLieDeriv_eq_zero (k : ℝ) {F : (Fin 5 → ℝ) → ℝ}
    (hFd : DifferentiableOn ℝ F {u : Fin 5 → ℝ | u 0 ≠ 0})
    (hF0 : ∀ u : Fin 5 → ℝ, u 0 ≠ 0 → keplerIntegralLieDeriv k F u = 0)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    F (γ t) = F (γ t₀) := by
  have hopen : IsOpen {u : Fin 5 → ℝ | u 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero (f := fun τ ↦ F (γ τ)) hs
    (fun τ hτ ↦ ?_) ht₀ ht
  have hcomp := (hFd.differentiableAt (hopen.mem_nhds (hr τ hτ))).hasFDerivAt.comp_hasDerivWithinAt
    τ (hγ τ hτ)
  have hz := hF0 (γ τ) (hr τ hτ); rw [keplerIntegralLieDeriv_apply] at hz; rwa [hz] at hcomp

end LieDerivativeAndPDE

/-! ### 2. Non-Existence of Linear First Integrals and Quadratic Parity Splitting -/

section LinearAndQuadraticSplitting

private lemma prod3_diffAt {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1}) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    DifferentiableAt ℝ f (r, θ, z) :=
  hf.differentiableAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hr)

private lemma hasDerivAt_prod3_dir {f : ℝ × ℝ × ℝ → ℝ} {p v : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : HasDerivAt (fun t : ℝ ↦ f (p + t • v)) (fderiv ℝ f p v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v)
    ).comp_hasDerivAt (0 : ℝ) hline)

private lemma hasDerivAt_prod3_axis {f : ℝ × ℝ × ℝ → ℝ} (r θ z : ℝ)
    (hf : DifferentiableAt ℝ f (r, θ, z)) :
    HasDerivAt (fun s : ℝ ↦ f (s, θ, z)) (fderiv ℝ f (r, θ, z) (1, 0, 0)) r ∧
      HasDerivAt (fun s : ℝ ↦ f (r, s, z)) (fderiv ℝ f (r, θ, z) (0, 1, 0)) θ ∧
      HasDerivAt (fun s : ℝ ↦ f (r, θ, s)) (fderiv ℝ f (r, θ, z) (0, 0, 1)) z :=
  ⟨hf.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk ((hasDerivAt_const r θ).prodMk (hasDerivAt_const r z))),
    hf.hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ r).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ z))),
    hf.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z r).prodMk ((hasDerivAt_const z θ).prodMk (hasDerivAt_id z)))⟩

private lemma prod3_const_of_deriv1_zero {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1})
    (h1 : ∀ {r : ℝ}, 0 < r → ∀ θ z, fderiv ℝ f (r, θ, z) (1, 0, 0) = 0)
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) : f (r, θ, z) = f (1, θ, z) := by
  refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero (f := fun s ↦ f (s, θ, z))
    isPreconnected_Ioi (fun s hs ↦ ?_) (by norm_num : (1 : ℝ) ∈ Ioi 0) hr
  have hd := (hasDerivAt_prod3_axis s θ z (prod3_diffAt hf hs θ z)).1
  rw [h1 hs θ z] at hd; exact hd.hasDerivWithinAt

private lemma prod3_eval_tendsto_zero {f : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1}) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hz : ∀ z ≠ 0, f (r, θ, z) = 0) : f (r, θ, 0) = 0 := by
  have hcont : ContinuousAt (fun z : ℝ ↦ f (r, θ, z)) 0 := ContinuousAt.comp
    (f := fun z : ℝ ↦ (r, θ, z)) (g := f) (prod3_diffAt hf hr θ 0).continuousAt
    (by fun_prop : Continuous (fun z : ℝ ↦ (r, θ, z))).continuousAt
  have htend : Filter.Tendsto (fun n : ℕ ↦ f (r, θ, 1 / ((n : ℝ) + 1))) Filter.atTop
      (𝓝 (f (r, θ, 0))) := hcont.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [show (fun n : ℕ ↦ f (r, θ, 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 from funext fun n ↦
    hz _ (by positivity)] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma prod3_affine_lieDeriv_eval (k : ℝ) {f g c : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hg : DifferentiableOn ℝ g {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hc : DifferentiableOn ℝ c {p : ℝ × ℝ × ℝ | 0 < p.1})
    {r : ℝ} (hr : 0 < r) (θ z pR pS : ℝ) :
    keplerIntegralLieDeriv k
        (fun w ↦ f (w 0, w 1, w 2) * w 3 + g (w 0, w 1, w 2) * w 4 + c (w 0, w 1, w 2))
        ![r, θ, z, pR, pS] =
      fderiv ℝ f (r, θ, z) (1, 0, 0) * pR ^ 2 +
        (fderiv ℝ g (r, θ, z) (1, 0, 0) + fderiv ℝ f (r, θ, z) (0, 1, 0) / r ^ 2 +
          fderiv ℝ f (r, θ, z) (0, 0, 1) / 2) * pR * pS +
        (fderiv ℝ g (r, θ, z) (0, 1, 0) / r ^ 2 + fderiv ℝ g (r, θ, z) (0, 0, 1) / 2 +
          f (r, θ, z) / r ^ 3) * pS ^ 2 + fderiv ℝ c (r, θ, z) (1, 0, 0) * pR +
        (fderiv ℝ c (r, θ, z) (0, 1, 0) / r ^ 2 + fderiv ℝ c (r, θ, z) (0, 0, 1) / 2) * pS -
        (2 * k * r ^ 2 * (r * f (r, θ, z) + 4 * z * g (r, θ, z))) /
          ((r ^ 4 + 16 * z ^ 2) * √(r ^ 4 + 16 * z ^ 2)) := by
  let u : Fin 5 → ℝ := ![r, θ, z, pR, pS]
  let F : (Fin 5 → ℝ) → ℝ :=
    fun w ↦ f (w 0, w 1, w 2) * w 3 + g (w 0, w 1, w 2) * w 4 + c (w 0, w 1, w 2)
  have hfp := prod3_diffAt hf hr θ z; have hgp := prod3_diffAt hg hr θ z
  have hcp := prod3_diffAt hc hr θ z
  have hpos : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ (w 0, w 1, w 2)) u :=
    (differentiableAt_fin5 u 0).prodMk
      ((differentiableAt_fin5 u 1).prodMk (differentiableAt_fin5 u 2))
  have hF : DifferentiableAt ℝ F u := (((hfp.comp u hpos).fun_mul
    (differentiableAt_fin5 u 3)).fun_add ((hgp.comp u hpos).fun_mul
      (differentiableAt_fin5 u 4))).fun_add (hcp.comp u hpos)
  have hpd : ∀ (i : Fin 5) (v : ℝ × ℝ × ℝ), (∀ t : ℝ, ((u + t • (Pi.single i 1 : Fin 5 → ℝ)) 0,
      (u + t • (Pi.single i 1 : Fin 5 → ℝ)) 1,
      (u + t • (Pi.single i 1 : Fin 5 → ℝ)) 2) = (r, θ, z) + t • v) →
      Dynamics.partialDeriv i F u = fderiv ℝ f (r, θ, z) v * pR +
        f (r, θ, z) * (Pi.single i (1 : ℝ) : Fin 5 → ℝ) 3 + (fderiv ℝ g (r, θ, z) v * pS +
        g (r, θ, z) * (Pi.single i (1 : ℝ) : Fin 5 → ℝ) 4) + fderiv ℝ c (r, θ, z) v := by
    intro i v hp; refine partialDeriv_eq_of_hasDerivAt hF ?_
    have hft := by simpa only [hp] using hasDerivAt_prod3_dir (v := v) hfp
    have hgt := by simpa only [hp] using hasDerivAt_prod3_dir (v := v) hgp
    have hct := by simpa only [hp] using hasDerivAt_prod3_dir (v := v) hcp
    simpa only [F, hp, zero_smul, add_zero, u, Matrix.cons_val] using
      ((hft.fun_mul (hasDerivAt_coord_add_smul u (Pi.single i 1) 3)).fun_add
        (hgt.fun_mul (hasDerivAt_coord_add_smul u (Pi.single i 1) 4))).fun_add hct
  have h0 := hpd 0 (1, 0, 0) (fun _ ↦ by ext <;> simp [u, smul_eq_mul])
  have h1 := hpd 1 (0, 1, 0) (fun _ ↦ by ext <;> simp [u, smul_eq_mul])
  have h2 := hpd 2 (0, 0, 1) (fun _ ↦ by ext <;> simp [u, smul_eq_mul])
  have h3 := hpd 3 0 (fun _ ↦ by ext <;> simp [u]); have h4 := hpd 4 0 (fun _ ↦ by ext <;> simp [u])
  rw [keplerIntegralLieDeriv_eq_coord]
  change Dynamics.partialDeriv 0 F u * u 3 + Dynamics.partialDeriv 1 F u * (u 4 / (u 0) ^ 2) +
    Dynamics.partialDeriv 2 F u * (u 4 / 2) + Dynamics.partialDeriv 3 F u * ((u 4) ^ 2 / (u 0) ^ 3 -
      2 * k * (u 0) ^ 3 / (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2))) -
    Dynamics.partialDeriv 4 F u * (8 * k * (u 0) ^ 2 * u 2 /
      (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2))) = _
  rw [h0, h1, h2, h3, h4]
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val, map_zero, zero_mul, add_zero,
    Pi.single_apply]; norm_num; ring

/-- Non-existence of linear-in-momenta first integrals: for `k ≠ 0`, any differentiable
functions `f, g` on `{p | 0 < p.1}` whose linear momentum combination `f p_R + g p_S` has
vanishing Lie derivative along `cylKeplerField k` on `{u | 0 < u 0}` must vanish identically on
`{p | 0 < p.1}`. -/
theorem eq_zero_of_linear_firstIntegral {k : ℝ} (hk : k ≠ 0) {f g : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hg : DifferentiableOn ℝ g {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hF : ∀ u : Fin 5 → ℝ, 0 < u 0 → keplerIntegralLieDeriv k (fun w ↦
      f (w 0, w 1, w 2) * w 3 + g (w 0, w 1, w 2) * w 4) u = 0) :
    ∀ r > 0, ∀ θ z : ℝ, f (r, θ, z) = 0 ∧ g (r, θ, z) = 0 := by
  have hlin : ∀ {r : ℝ} (hr : 0 < r) (θ z pR pS : ℝ),
      fderiv ℝ f (r, θ, z) (1, 0, 0) * pR ^ 2 + (fderiv ℝ g (r, θ, z) (1, 0, 0) +
          fderiv ℝ f (r, θ, z) (0, 1, 0) / r ^ 2 + fderiv ℝ f (r, θ, z) (0, 0, 1) / 2) * pR * pS +
        (fderiv ℝ g (r, θ, z) (0, 1, 0) / r ^ 2 + fderiv ℝ g (r, θ, z) (0, 0, 1) / 2 +
          f (r, θ, z) / r ^ 3) * pS ^ 2 -
        (2 * k * r ^ 2 * (r * f (r, θ, z) + 4 * z * g (r, θ, z))) /
          ((r ^ 4 + 16 * z ^ 2) * √(r ^ 4 + 16 * z ^ 2)) = 0 := by
    intro r hr θ z pR pS
    have heval := prod3_affine_lieDeriv_eval k hf hg (differentiableOn_const (0 : ℝ)) hr θ z pR pS
    simp only [add_zero, fderiv_const_apply, zero_apply, zero_div, zero_mul] at heval
    rw [← heval]; exact hF ![r, θ, z, pR, pS] hr
  have hrel : ∀ {r : ℝ} (hr : 0 < r) (θ z : ℝ), r * f (r, θ, z) + 4 * z * g (r, θ, z) = 0 := by
    intro r hr θ z; have h00 := hlin hr θ z 0 0; have hpos : 0 < r ^ 4 + 16 * z ^ 2 := by positivity
    have hzero : -((2 * k * r ^ 2 * (r * f (r, θ, z) + 4 * z * g (r, θ, z))) /
        ((r ^ 4 + 16 * z ^ 2) * √(r ^ 4 + 16 * z ^ 2))) = 0 := by simpa using h00
    rw [neg_eq_zero, div_eq_zero_iff] at hzero
    exact (mul_eq_zero.mp (hzero.resolve_right (mul_ne_zero hpos.ne'
      (Real.sqrt_ne_zero'.mpr hpos)))).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hk)
        (pow_ne_zero 2 hr.ne'))
  have hfr : ∀ {r : ℝ}, 0 < r → ∀ θ z : ℝ, fderiv ℝ f (r, θ, z) (1, 0, 0) = 0 := by
    intro r hr θ z; have h10 := hlin hr θ z 1 0; rw [hrel hr θ z] at h10; simpa using h10
  have hf_indep := fun {r : ℝ} (hr : 0 < r) θ z ↦ prod3_const_of_deriv1_zero hf hfr hr θ z
  have hpS2 : ∀ {r : ℝ} (hr : 0 < r) (θ z : ℝ), fderiv ℝ g (r, θ, z) (0, 1, 0) / r ^ 2 +
      fderiv ℝ g (r, θ, z) (0, 0, 1) / 2 + f (r, θ, z) / r ^ 3 = 0 := by
    intro r hr θ z; have h01 := hlin hr θ z 0 1; rw [hrel hr θ z] at h01; simpa using h01
  have hg_formula : ∀ {r : ℝ} (hr : 0 < r) (θ : ℝ) {z : ℝ} (hz : z ≠ 0),
      g (r, θ, z) = -r * f (1, θ, z) / (4 * z) := by
    intro r hr θ z hz; have h := hrel hr θ z; rw [hf_indep hr θ z] at h
    field_simp [mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hz]; linarith
  have hf1_zero_ne : ∀ (θ : ℝ) {z : ℝ} (hz : z ≠ 0), f (1, θ, z) = 0 := by
    intro θ z hz
    have hpoly : ∀ {r : ℝ} (hr : 0 < r),
        (-(fderiv ℝ f (1, θ, z) (0, 0, 1) * z - f (1, θ, z)) / (8 * z ^ 2)) * r ^ 4 +
          (-fderiv ℝ f (1, θ, z) (0, 1, 0) / (4 * z)) * r ^ 2 + f (1, θ, z) = 0 := by
      intro r hr
      have hg_th : fderiv ℝ g (r, θ, z) (0, 1, 0) =
          -r * fderiv ℝ f (1, θ, z) (0, 1, 0) / (4 * z) := by
        have hd1 := (hasDerivAt_prod3_axis r θ z (prod3_diffAt hg hr θ z)).2.1
        have hd2 := (hasDerivAt_prod3_axis 1 θ z (prod3_diffAt hf one_pos θ z)).2.1
        rw [show (fun s ↦ g (r, s, z)) = fun s ↦ -r * f (1, s, z) / (4 * z) from
          funext fun s ↦ hg_formula hr s hz] at hd1
        exact hd1.unique ((hd2.const_mul (-r)).div_const _)
      have hg_z : fderiv ℝ g (r, θ, z) (0, 0, 1) =
          -(r / 4) * (fderiv ℝ f (1, θ, z) (0, 0, 1) * z - f (1, θ, z)) / z ^ 2 := by
        have hd1 := (hasDerivAt_prod3_axis r θ z (prod3_diffAt hg hr θ z)).2.2
        have hd2 := (hasDerivAt_prod3_axis 1 θ z (prod3_diffAt hf one_pos θ z)).2.2
        have hev : (fun s ↦ g (r, θ, s)) =ᶠ[𝓝 z] fun s ↦ -r * f (1, θ, s) / (4 * s) :=
          Filter.mem_of_superset (isOpen_ne.mem_nhds hz) fun s hs ↦ hg_formula hr θ hs
        have hquot := (hd2.const_mul (-r)).fun_div ((hasDerivAt_id z).const_mul 4)
          (mul_ne_zero (by norm_num) hz)
        exact (hd1.congr_of_eventuallyEq hev.symm).unique (hquot.congr_deriv (by
          simp only [id_eq]; field_simp [hz]; ring))
      have hmul := congrArg (fun t ↦ t * r ^ 3) (hpS2 hr θ z)
      rw [hg_th, hg_z, hf_indep hr θ z, zero_mul] at hmul
      calc _ = (-r * fderiv ℝ f (1, θ, z) (0, 1, 0) / (4 * z) / r ^ 2 + -(r / 4) *
            (fderiv ℝ f (1, θ, z) (0, 0, 1) * z - f (1, θ, z)) / z ^ 2 / 2 +
            f (1, θ, z) / r ^ 3) * r ^ 3 := by field_simp [hr.ne', hz]; ring
        _ = 0 := hmul
    have h1 := hpoly (by norm_num : (0 : ℝ) < 1); have h2 := hpoly (by norm_num : (0 : ℝ) < 2)
    have h3 := hpoly (by norm_num : (0 : ℝ) < 3); linarith
  have hf_zero : ∀ {r : ℝ} (hr : 0 < r) (θ z : ℝ), f (r, θ, z) = 0 := fun hr θ z ↦ by
    rw [hf_indep hr θ z]; by_cases hz : z = 0
    · subst hz; exact prod3_eval_tendsto_zero hf one_pos θ fun z' hz' ↦ hf1_zero_ne θ hz'
    · exact hf1_zero_ne θ hz
  intro r hr θ z; refine ⟨hf_zero hr θ z, ?_⟩
  have hg_ne : ∀ z' ≠ 0, g (r, θ, z') = 0 := fun z' hz' ↦ by
    have h := hrel hr θ z'; rw [hf_zero hr θ z', mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hz')
  by_cases hz : z = 0
  · subst hz; exact prod3_eval_tendsto_zero hg hr θ hg_ne
  · exact hg_ne z hz

private def negMomCLM : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0,
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1,
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2,
    -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3,
    -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4]
@[simp] private lemma negMomCLM_zero (u : Fin 5 → ℝ) : negMomCLM u 0 = u 0 := rfl
@[simp] private lemma negMomCLM_one (u : Fin 5 → ℝ) : negMomCLM u 1 = u 1 := rfl
@[simp] private lemma negMomCLM_two (u : Fin 5 → ℝ) : negMomCLM u 2 = u 2 := rfl
@[simp] private lemma negMomCLM_three (u : Fin 5 → ℝ) : negMomCLM u 3 = -u 3 := rfl
@[simp] private lemma negMomCLM_four (u : Fin 5 → ℝ) : negMomCLM u 4 = -u 4 := rfl
private lemma cylKeplerField_negMomCLM (k : ℝ) (u : Fin 5 → ℝ) :
    cylKeplerField k (negMomCLM u) = -negMomCLM (cylKeplerField k u) := by
  ext i; fin_cases i <;> simp [cylKeplerField_zero, cylKeplerField_one, cylKeplerField_two,
    cylKeplerField_three, cylKeplerField_four, neg_div]
private lemma keplerIntegralLieDeriv_negMom_even (k : ℝ) {Q : (Fin 5 → ℝ) → ℝ} {u : Fin 5 → ℝ}
    (hQ_diff : DifferentiableAt ℝ Q (negMomCLM u))
    (hQ_even : ∀ w : Fin 5 → ℝ, Q (negMomCLM w) = Q w) :
    keplerIntegralLieDeriv k Q (negMomCLM u) = -keplerIntegralLieDeriv k Q u := by
  have heq : Q ∘ negMomCLM = Q := funext hQ_even
  have hcomp := (hQ_diff.hasFDerivAt.comp u negMomCLM.hasFDerivAt).fderiv; rw [heq] at hcomp
  rw [keplerIntegralLieDeriv_apply, cylKeplerField_negMomCLM, map_neg,
    ← ContinuousLinearMap.comp_apply, ← hcomp, keplerIntegralLieDeriv_apply]
private lemma keplerIntegralLieDeriv_negMom_odd (k : ℝ) {L : (Fin 5 → ℝ) → ℝ} {u : Fin 5 → ℝ}
    (hL_diff : DifferentiableAt ℝ L (negMomCLM u))
    (hL_odd : ∀ w : Fin 5 → ℝ, L (negMomCLM w) = -L w) :
    keplerIntegralLieDeriv k L (negMomCLM u) = keplerIntegralLieDeriv k L u := by
  have heq : L ∘ negMomCLM = fun w ↦ -L w := funext hL_odd
  have hcomp := (hL_diff.hasFDerivAt.comp u negMomCLM.hasFDerivAt).fderiv
  rw [heq, fderiv_fun_neg] at hcomp
  rw [keplerIntegralLieDeriv_apply, cylKeplerField_negMomCLM, map_neg,
    ← ContinuousLinearMap.comp_apply, ← hcomp, neg_apply, neg_neg, keplerIntegralLieDeriv_apply]

/-- Parity splitting of non-homogeneous quadratic first integrals: if
`F = a p_R^2 + d p_R p_S + b p_S^2 + f p_R + g p_S + h` has vanishing Lie derivative along
`cylKeplerField k` on `{u | 0 < u 0}` with coefficients differentiable on `{p | 0 < p.1}`, then
both the momentum-even part `a p_R^2 + d p_R p_S + b p_S^2 + h` and the momentum-odd part
`f p_R + g p_S` separately have vanishing Lie derivative on `{u | 0 < u 0}`. -/
theorem quadratic_firstIntegral_splitting (k : ℝ) {a d b f g h : ℝ × ℝ × ℝ → ℝ}
    (ha : DifferentiableOn ℝ a {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hd : DifferentiableOn ℝ d {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hb : DifferentiableOn ℝ b {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hg : DifferentiableOn ℝ g {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hh : DifferentiableOn ℝ h {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hF : ∀ u : Fin 5 → ℝ, 0 < u 0 → keplerIntegralLieDeriv k (fun w ↦
      a (w 0, w 1, w 2) * (w 3) ^ 2 + d (w 0, w 1, w 2) * w 3 * w 4 +
        b (w 0, w 1, w 2) * (w 4) ^ 2 + f (w 0, w 1, w 2) * w 3 +
        g (w 0, w 1, w 2) * w 4 + h (w 0, w 1, w 2)) u = 0) :
    ∀ u : Fin 5 → ℝ, 0 < u 0 →
      keplerIntegralLieDeriv k (fun w ↦ a (w 0, w 1, w 2) * (w 3) ^ 2 +
        d (w 0, w 1, w 2) * w 3 * w 4 + b (w 0, w 1, w 2) * (w 4) ^ 2 + h (w 0, w 1, w 2)) u = 0 ∧
      keplerIntegralLieDeriv k (fun w ↦ f (w 0, w 1, w 2) * w 3 + g (w 0, w 1, w 2) * w 4) u =
        0 := by
  let Q : (Fin 5 → ℝ) → ℝ := fun w ↦ a (w 0, w 1, w 2) * (w 3) ^ 2 +
    d (w 0, w 1, w 2) * w 3 * w 4 + b (w 0, w 1, w 2) * (w 4) ^ 2 + h (w 0, w 1, w 2)
  let L : (Fin 5 → ℝ) → ℝ := fun w ↦ f (w 0, w 1, w 2) * w 3 + g (w 0, w 1, w 2) * w 4
  have hQ_diff : ∀ {w : Fin 5 → ℝ}, 0 < w 0 → DifferentiableAt ℝ Q w := fun {w} hw ↦ by
    have hpos : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ (y 0, y 1, y 2)) w :=
      (differentiableAt_fin5 w 0).prodMk
        ((differentiableAt_fin5 w 1).prodMk (differentiableAt_fin5 w 2))
    exact ((((prod3_diffAt ha hw (w 1) (w 2)).comp w hpos).fun_mul
      ((differentiableAt_fin5 w 3).fun_pow 2)).fun_add ((((prod3_diffAt hd hw (w 1) (w 2)).comp w
        hpos).fun_mul (differentiableAt_fin5 w 3)).fun_mul (differentiableAt_fin5 w 4))).fun_add
      (((prod3_diffAt hb hw (w 1) (w 2)).comp w hpos).fun_mul
        ((differentiableAt_fin5 w 4).fun_pow 2)) |>.fun_add
      ((prod3_diffAt hh hw (w 1) (w 2)).comp w hpos)
  have hL_diff : ∀ {w : Fin 5 → ℝ}, 0 < w 0 → DifferentiableAt ℝ L w := fun {w} hw ↦ by
    have hpos : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ (y 0, y 1, y 2)) w :=
      (differentiableAt_fin5 w 0).prodMk
        ((differentiableAt_fin5 w 1).prodMk (differentiableAt_fin5 w 2))
    exact (((prod3_diffAt hf hw (w 1) (w 2)).comp w hpos).fun_mul
      (differentiableAt_fin5 w 3)).fun_add (((prod3_diffAt hg hw (w 1) (w 2)).comp w hpos).fun_mul
        (differentiableAt_fin5 w 4))
  have hF_eq : (fun w ↦ a (w 0, w 1, w 2) * (w 3) ^ 2 + d (w 0, w 1, w 2) * w 3 * w 4 +
        b (w 0, w 1, w 2) * (w 4) ^ 2 + f (w 0, w 1, w 2) * w 3 +
        g (w 0, w 1, w 2) * w 4 + h (w 0, w 1, w 2)) = fun w ↦ Q w + L w := by
    funext w; dsimp only [Q, L]; ring
  intro u hu; have hu_neg : 0 < (negMomCLM u) 0 := by simpa using hu
  have h1 : keplerIntegralLieDeriv k Q u + keplerIntegralLieDeriv k L u = 0 := by
    rw [← keplerIntegralLieDeriv_add k (hQ_diff hu) (hL_diff hu), ← hF_eq]; exact hF u hu
  have h2 : -keplerIntegralLieDeriv k Q u + keplerIntegralLieDeriv k L u = 0 := by
    rw [← keplerIntegralLieDeriv_negMom_even k (hQ_diff hu_neg) (fun w ↦ by dsimp only [Q]; simp),
      ← keplerIntegralLieDeriv_negMom_odd k (hL_diff hu_neg) (fun w ↦ by
        dsimp only [L]; simp; ring),
      ← keplerIntegralLieDeriv_add k (hQ_diff hu_neg) (hL_diff hu_neg), ← hF_eq]
    exact hF (negMomCLM u) hu_neg
  exact ⟨by linarith, by linarith⟩

/-- Vanishing of the linear momentum part of any non-homogeneous quadratic first integral when
`k ≠ 0`: if `a p_R^2 + d p_R p_S + b p_S^2 + f p_R + g p_S + h` has vanishing Lie derivative along
`cylKeplerField k` on `{u | 0 < u 0}`, then `f = 0` and `g = 0` on `{p | 0 < p.1}`. -/
theorem eq_zero_of_quadratic_firstIntegral_linear_part {k : ℝ} (hk : k ≠ 0)
    {a d b f g h : ℝ × ℝ × ℝ → ℝ} (ha : DifferentiableOn ℝ a {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hd : DifferentiableOn ℝ d {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hb : DifferentiableOn ℝ b {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hg : DifferentiableOn ℝ g {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hh : DifferentiableOn ℝ h {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hF : ∀ u : Fin 5 → ℝ, 0 < u 0 → keplerIntegralLieDeriv k (fun w ↦
      a (w 0, w 1, w 2) * (w 3) ^ 2 + d (w 0, w 1, w 2) * w 3 * w 4 +
        b (w 0, w 1, w 2) * (w 4) ^ 2 + f (w 0, w 1, w 2) * w 3 +
        g (w 0, w 1, w 2) * w 4 + h (w 0, w 1, w 2)) u = 0) :
    ∀ r > 0, ∀ θ z : ℝ, f (r, θ, z) = 0 ∧ g (r, θ, z) = 0 :=
  eq_zero_of_linear_firstIntegral hk hf hg fun u hu ↦
    (quadratic_firstIntegral_splitting k ha hd hb hf hg hh hF u hu).2

/-- Affine-linear version: for `k ≠ 0`, any affine-linear-in-momenta first integral
`f p_R + g p_S + c` with differentiable coefficients on `{p | 0 < p.1}` has `f = 0`, `g = 0`,
and `c` constant on `{p | 0 < p.1}`. -/
theorem eq_zero_and_const_of_affine_firstIntegral {k : ℝ} (hk : k ≠ 0) {f g c : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hg : DifferentiableOn ℝ g {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hc : DifferentiableOn ℝ c {p : ℝ × ℝ × ℝ | 0 < p.1})
    (hF : ∀ u : Fin 5 → ℝ, 0 < u 0 → keplerIntegralLieDeriv k (fun w ↦
      f (w 0, w 1, w 2) * w 3 + g (w 0, w 1, w 2) * w 4 + c (w 0, w 1, w 2)) u = 0) :
    (∀ r > 0, ∀ θ z : ℝ, f (r, θ, z) = 0 ∧ g (r, θ, z) = 0) ∧
      ∀ p q : ℝ × ℝ × ℝ, 0 < p.1 → 0 < q.1 → c p = c q := by
  have hz_diff : DifferentiableOn ℝ (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) {p : ℝ × ℝ × ℝ | 0 < p.1} :=
    differentiableOn_const (0 : ℝ)
  have hsplit := quadratic_firstIntegral_splitting k hz_diff hz_diff hz_diff hf hg hc
    (fun u hu ↦ by simpa only [zero_mul, zero_add] using hF u hu)
  refine ⟨eq_zero_of_linear_firstIntegral hk hf hg fun u hu ↦ (hsplit u hu).2, ?_⟩
  have hc0 : ∀ u : Fin 5 → ℝ, 0 < u 0 → keplerIntegralLieDeriv k (fun w ↦ c (w 0, w 1, w 2)) u =
      0 := fun u hu ↦ by simpa only [zero_mul, zero_add] using (hsplit u hu).1
  have hc_eval : ∀ {r : ℝ} (hr : 0 < r) (θ z pR pS : ℝ), fderiv ℝ c (r, θ, z) (1, 0, 0) * pR +
      (fderiv ℝ c (r, θ, z) (0, 1, 0) / r ^ 2 + fderiv ℝ c (r, θ, z) (0, 0, 1) / 2) * pS = 0 := by
    intro r hr θ z pR pS
    have hev := prod3_affine_lieDeriv_eval k hz_diff hz_diff hc hr θ z pR pS
    simp only [zero_mul, zero_add, add_zero, fderiv_const_apply, zero_apply, mul_zero, zero_div,
      sub_zero] at hev
    rw [← hev]; exact hc0 ![r, θ, z, pR, pS] hr
  have hcr : ∀ {r : ℝ}, 0 < r → ∀ θ z : ℝ, fderiv ℝ c (r, θ, z) (1, 0, 0) = 0 := fun hr θ z ↦ by
    simpa using hc_eval hr θ z 1 0
  have hc_indep := fun {r : ℝ} (hr : 0 < r) θ z ↦ prod3_const_of_deriv1_zero hc hcr hr θ z
  have hcth_z : ∀ {r : ℝ} (hr : 0 < r) (θ z : ℝ),
      fderiv ℝ c (r, θ, z) (0, 1, 0) = 0 ∧ fderiv ℝ c (r, θ, z) (0, 0, 1) = 0 := by
    intro r hr θ z
    have hth : ∀ {r' : ℝ}, 0 < r' → fderiv ℝ c (r', θ, z) (0, 1, 0) =
        fderiv ℝ c (1, θ, z) (0, 1, 0) := fun {r'} hr' ↦ by
      have hd1 := (hasDerivAt_prod3_axis r' θ z (prod3_diffAt hc hr' θ z)).2.1
      have hd2 := (hasDerivAt_prod3_axis 1 θ z (prod3_diffAt hc one_pos θ z)).2.1
      rw [show (fun s ↦ c (r', s, z)) = fun s ↦ c (1, s, z) from
        funext fun s ↦ hc_indep hr' s z] at hd1; exact hd1.unique hd2
    have hz : ∀ {r' : ℝ}, 0 < r' → fderiv ℝ c (r', θ, z) (0, 0, 1) =
        fderiv ℝ c (1, θ, z) (0, 0, 1) := fun {r'} hr' ↦ by
      have hd1 := (hasDerivAt_prod3_axis r' θ z (prod3_diffAt hc hr' θ z)).2.2
      have hd2 := (hasDerivAt_prod3_axis 1 θ z (prod3_diffAt hc one_pos θ z)).2.2
      rw [show (fun s ↦ c (r', θ, s)) = fun s ↦ c (1, θ, s) from
        funext fun s ↦ hc_indep hr' θ s] at hd1; exact hd1.unique hd2
    have heq1 := hc_eval (by norm_num : (0 : ℝ) < 1) θ z 0 1
    have heq2 := hc_eval (by norm_num : (0 : ℝ) < 2) θ z 0 1
    rw [hth (by norm_num : (0 : ℝ) < 2), hz (by norm_num : (0 : ℝ) < 2)] at heq2
    norm_num at heq1 heq2; rw [hth hr, hz hr]; exact ⟨by linarith, by linarith⟩
  have hfderiv_zero : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → fderiv ℝ c p = 0 := fun p hp ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) := by ext <;> simp
    conv_lhs => rw [hv]
    obtain ⟨hth, hz⟩ := hcth_z hp p.2.1 p.2.2
    simp only [map_add, map_smul, hcr hp p.2.1 p.2.2, hth, hz, smul_zero, add_zero, zero_apply]
  intro p q hp hq; let φ : ℝ → ℝ := fun t ↦ c ((1 - t) • p + t • q)
  have hconst : φ 0 = φ 1 := by
    refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero (f := φ) isPreconnected_Icc
      (fun t ht ↦ ?_) (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    have hpos_t : 0 < ((1 - t) • p + t • q).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hp
      · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; nlinarith
    have hline : HasDerivAt (fun s : ℝ ↦ (1 - s) • p + s • q) (q - p) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const p |>.fun_add
        ((hasDerivAt_id t).smul_const q)).congr_deriv ?_
      ext <;> simp <;> ring
    have hcomp := (hc.differentiableAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      hpos_t)).hasFDerivAt.comp_hasDerivAt t hline
    rw [hfderiv_zero _ hpos_t, zero_apply] at hcomp; exact hcomp.hasDerivWithinAt
  simpa [φ] using hconst

end LinearAndQuadraticSplitting

end HeisenbergKepler

end Papers.arxiv_2311_15746
