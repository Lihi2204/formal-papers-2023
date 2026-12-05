module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.QuintanillaModel

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Moore--Gibson--Thompson Temperature PDE, Routh--Hurwitz Stability, and Cubic Discriminant

Formalization of the MGT temperature equation subsection of Section 5.3 (`main.tex:1134-1167`) of
Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models of heat conduction in continuum
thermodynamics* (`arXiv:2312.09892v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.09892».mgt_temperature_pde`: derivation of the third-order MGT temperature
  PDE (`\eqref{eqqui1}`) from rigid energy balance and Quintanilla's isotropic rate law.
* `Papers.«arxiv-2312.09892».mgt_separation_of_variables`: modal reduction (`\eqref{Tqui}`) on
  spatial Laplacian eigenfunctions (`\eqref{X_qui}`).
* `Papers.«arxiv-2312.09892».mgt_exp_mode_iff`,
  `Papers.«arxiv-2312.09892».mgt_routh_hurwitz_iff`: cubic dispersion relation (`\eqref{wqui}`)
  and Routh--Hurwitz stability equivalence (`\eqref{quicase}`).
* `Papers.«arxiv-2312.09892».mgt_cubic_discriminant_eq`,
  `Papers.«arxiv-2312.09892».mgt_cubic_discriminant_eventually_neg`,
  `Papers.«arxiv-2312.09892».counterexample_mgt_cubic_discriminant`: exact MGT cubic discriminant
  identity (including $+b^2 c^2 = +\kappa^2 \tilde{\Lambda}^2$), large-$\tilde{\Lambda}$
  negativity, and explicit counterexample to `main.tex:1164`.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 5.3, MGT subsection (`main.tex:1134-1167`): `\eqref{eqqui1}`, `\eqref{Tqui}`,
    `\eqref{wqui}`, `\eqref{quicase}`, and the cubic discriminant (`main.tex:1164`).

## Formalization notes

* **Cubic discriminant (`main.tex:1164`)**: Expanding $18abcd - 4b^3d + b^2c^2 - 4ac^3 - 27a^2d^2$
  for $(a,b,c,d) = (\tau, 1, \tilde{\Lambda}\kappa, \tilde{\Lambda}\xi)$ includes the $+b^2c^2 =
  +\kappa^2\tilde{\Lambda}^2$ term omitted in `main.tex:1164`, giving
  $\mathrm{Discr}_w = -\tilde{\Lambda}(4\kappa^3\tau\tilde{\Lambda}^2 +
  (9\tau\xi(3\tau\xi - 2\kappa) - \kappa^2)\tilde{\Lambda} + 4\xi)$ (`mgt_cubic_discriminant_eq`),
  disproved at $\tau = \xi = \kappa = \tilde{\Lambda} = 1$ (`-16 ≠ -17`) in
  `counterexample_mgt_cubic_discriminant`, and remaining strictly negative for all sufficiently
  large $\tilde{\Lambda}$ (`mgt_cubic_discriminant_eventually_neg`).
-/

public section

namespace Papers.arxiv_2312_09892

open scoped ContDiff InnerProductSpace Matrix

private lemma mgt_hasDerivAt_vec3_of_coords {u : ℝ → Vec3} {u' : Vec3} {t : ℝ}
    (hu : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) t) :
    HasDerivAt u u' t := by
  have hfn : u = fun s ↦ ∑ i : Fin 3, u s i • EuclideanSpace.single i (1 : ℝ) := by
    ext s j; simp [Pi.single_apply]
  have hu' : u' = ∑ i : Fin 3, u' i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hfn, hu']
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun i s ↦ u s i • EuclideanSpace.single i (1 : ℝ))
    fun i _ ↦ (hu i).smul_const (EuclideanSpace.single i (1 : ℝ))
  convert hsum using 1; ext s j; simp

private lemma mgt_differentiableAt_vec3_iff {u : ℝ → Vec3} {t : ℝ} :
    DifferentiableAt ℝ u t ↔ ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s i) t := by
  refine ⟨fun hu i ↦
      ((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).differentiableAt,
    fun h ↦ (mgt_hasDerivAt_vec3_of_coords
      (u' := WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u s i) t)
      fun i ↦ (h i).hasDerivAt).differentiableAt⟩

private lemma mgt_deriv_vec3_apply {u : ℝ → Vec3} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (i : Fin 3) :
    deriv u t i = deriv (fun s ↦ u s i) t :=
  (((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).deriv).symm

private lemma mgt_differentiableAt_fderiv_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x :=
  ((hf.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by simp)

private lemma mgt_deriv_divVec3_comm {q : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hq : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ q p.1 p.2 j)) :
    deriv (fun s ↦ divVec3 (fun Y ↦ q Y s) X) t =
      divVec3 (fun Y ↦ deriv (fun s ↦ q Y s) t) X := by
  have hpart_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) t := by
    intro j
    let Gj : Vec3 × ℝ → ℝ := fun p ↦ q p.1 p.2 j
    let ej : Vec3 × ℝ := (EuclideanSpace.single j 1, 0)
    have hGj : ContDiffAt ℝ 2 Gj (X, t) := (hq j).contDiffAt
    have hfn : (fun s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) =
        fun s ↦ fderiv ℝ Gj (X, s) ej := by
      ext s
      have hs : DifferentiableAt ℝ Gj (X, s) := ((hq j).contDiffAt).differentiableAt (by simp)
      have h1 := hs.hasFDerivAt.comp X (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
      rw [partialScalar3_def]
      change fderiv ℝ (Gj ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single j 1) = _
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hfn]
    have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ (X, s)) t :=
      (differentiableAt_const X).prodMk differentiableAt_id
    exact (mgt_differentiableAt_fderiv_apply hGj ej).comp t hcomp
  have hdiv_fn : (fun s ↦ divVec3 (fun Y ↦ q Y s) X) =
      fun s ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ q Y s j) X :=
    funext fun s ↦ divVec3_apply (fun Y ↦ q Y s) X
  have hsum_d := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun j s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) fun j _ ↦ (hpart_diff j).hasDerivAt
  have hsum_fn : (∑ j ∈ (Finset.univ : Finset (Fin 3)),
      fun s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) =
      fun s ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ q Y s j) X := by ext s; simp
  rw [hsum_fn] at hsum_d; rw [hdiv_fn, hsum_d.deriv, divVec3_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← partialScalar3_deriv_comm (hq j).contDiffAt j]
  congr 1; ext Y
  have hqY : DifferentiableAt ℝ (fun s ↦ q Y s) t := by
    rw [mgt_differentiableAt_vec3_iff]
    exact fun k ↦ ((hq k).contDiffAt.differentiableAt (by simp)).comp t
      ((differentiableAt_const Y).prodMk differentiableAt_id)
  exact (mgt_deriv_vec3_apply hqY j).symm

/-- **Moore--Gibson--Thompson third-order temperature PDE** (`\eqref{eqqui1}`,
`main.tex:1136-1138`): combining the rigid energy balance $\rho_{\mathrm{R}} c_v \dot{\theta} =
-\nabla_{\mathrm{R}} \cdot \mathbf{q}_{\mathrm{R}}$ (with zero heat supply) and the isotropic
Quintanilla rate law $\tau \ddot{\mathbf{q}}_{\mathrm{R}} + \dot{\mathbf{q}}_{\mathrm{R}} =
-\xi \nabla_{\mathrm{R}} \theta - \kappa \nabla_{\mathrm{R}}\dot{\theta}$ yields
$\tau \dddot{\theta} + \ddot{\theta} = (\rho_{\mathrm{R}} c_v)^{-1}(\xi \nabla_{\mathrm{R}}^2
\theta + \kappa \nabla_{\mathrm{R}}^2 \dot{\theta})$. -/
theorem mgt_temperature_pde
    {θ : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3}
    {τ ξ κ ρR cv : ℝ} {X : Vec3} {t : ℝ}
    (hρcv : ρR * cv ≠ 0)
    (hθ : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ θ p.1 p.2))
    (hqR : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ qR p.1 p.2))
    (henergy : ∀ Y s, ρR * cv * deriv (fun u ↦ θ Y u) s = -divVec3 (fun Z ↦ qR Z s) Y)
    (hQ : ∀ Y, τ • deriv (deriv (fun s ↦ qR Y s)) t + deriv (fun s ↦ qR Y s) t =
      -ξ • gradScalar3 (fun Z ↦ θ Z t) Y -
        κ • gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y) :
    τ * deriv (deriv (deriv (fun s ↦ θ X s))) t + deriv (deriv (fun s ↦ θ X s)) t =
      (ρR * cv)⁻¹ * (ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        κ * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X) := by
  have hqj_c3 : ∀ j : Fin 3, ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ qR p.1 p.2 j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.comp hqR
  have hqjt_c2 : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ qR p.1 u j) p.2) := by
    intro j
    have hfn : (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ qR p.1 u j) p.2) =
        fun p : Vec3 × ℝ ↦ fderiv ℝ (fun r : Vec3 × ℝ ↦ qR r.1 r.2 j) p (0, 1) := by
      ext p
      have hp : HasDerivAt (fun u : ℝ ↦ (p.1, u)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((((hqj_c3 j).differentiable (by decide)).differentiableAt).hasFDerivAt.comp_hasDerivAt
        p.2 hp).deriv
    rw [hfn]
    exact ((hqj_c3 j).fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hq_diff_s : ∀ (Y : Vec3) (s : ℝ), DifferentiableAt ℝ (fun u ↦ qR Y u) s := fun Y s ↦
    ((hqR.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)).differentiableAt
  have hq_diff2_s : ∀ (Y : Vec3) (s : ℝ), DifferentiableAt ℝ (deriv (fun u ↦ qR Y u)) s := by
    intro Y s
    have hc : ContDiff ℝ 2 (fun u ↦ qR Y u) :=
      (hqR.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)
    exact mgt_differentiableAt_fderiv_apply hc.contDiffAt (1 : ℝ)
  have hdiv_q_eq : ∀ s, divVec3 (fun Z ↦ qR Z s) X = -(ρR * cv * deriv (fun u ↦ θ X u) s) :=
    fun s ↦ by linarith [henergy X s]
  have hθX_c3 : ContDiff ℝ 3 (fun u ↦ θ X u) := hθ.comp (contDiff_const.prodMk contDiff_id)
  have hθX_d1 : ∀ s, DifferentiableAt ℝ (deriv (fun u ↦ θ X u)) s := fun s ↦
    mgt_differentiableAt_fderiv_apply ((hθX_c3.of_le (by decide)).contDiffAt (x := s)) (1 : ℝ)
  have hθX_d2 : DifferentiableAt ℝ (deriv (deriv (fun u ↦ θ X u))) t := by
    have hd1_c2 : ContDiff ℝ 2 (deriv (fun u ↦ θ X u)) := by
      change ContDiff ℝ 2 (fun s ↦ fderiv ℝ (fun u ↦ θ X u) s 1)
      exact (hθX_c3.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
    exact mgt_differentiableAt_fderiv_apply hd1_c2.contDiffAt (1 : ℝ)
  have hdiv_d1 : ∀ s, divVec3 (fun Y ↦ deriv (fun u ↦ qR Y u) s) X =
      -(ρR * cv * deriv (deriv (fun u ↦ θ X u)) s) := by
    intro s
    have hcomm := mgt_deriv_divVec3_comm (fun j ↦ (hqj_c3 j).of_le (by decide)) (X := X) (t := s)
    rw [← hcomm]
    have hd := ((hθX_d1 s).hasDerivAt.const_mul (ρR * cv)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hdiv_q_eq)
    exact hd.deriv
  have hdiv_d2 : divVec3 (fun Y ↦ deriv (deriv (fun u ↦ qR Y u)) t) X =
      -(ρR * cv * deriv (deriv (deriv (fun u ↦ θ X u))) t) := by
    have hq_d1_c2 : ∀ j : Fin 3,
      ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ qR p.1 u) p.2 j) := by
      intro j
      have hfn : (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ qR p.1 u) p.2 j) =
          fun p : Vec3 × ℝ ↦ deriv (fun u ↦ qR p.1 u j) p.2 := by
        ext p; exact mgt_deriv_vec3_apply (hq_diff_s p.1 p.2) j
      rw [hfn]; exact hqjt_c2 j
    have hcomm := mgt_deriv_divVec3_comm (q := fun Y s ↦ deriv (fun u ↦ qR Y u) s) hq_d1_c2
      (X := X) (t := t)
    rw [← hcomm]
    have hd := (hθX_d2.hasDerivAt.const_mul (ρR * cv)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hdiv_d1)
    exact hd.deriv
  have hθ_grad_diff : ∀ j : Fin 3,
    DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ θ Z t) Y j) X := by
    intro j
    have hc : ContDiff ℝ 3 (fun Y ↦ θ Y t) := hθ.comp (contDiff_id.prodMk contDiff_const)
    have hfn : (fun Y ↦ gradScalar3 (fun Z ↦ θ Z t) Y j) =
        fun Y ↦ fderiv ℝ (fun Z ↦ θ Z t) Y (EuclideanSpace.single j 1) := by
      ext Y; rw [gradScalar3_apply, partialScalar3_def]
    rw [hfn]
    exact (((hc.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const).differentiable
      (by decide)).differentiableAt
  have hθt_grad_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y j) X := by
    intro j
    have hθt_c2 : ContDiff ℝ 2 (fun Y ↦ deriv (fun s ↦ θ Y s) t) := by
      have hfn : (fun Y ↦ deriv (fun s ↦ θ Y s) t) =
          fun Y ↦ fderiv ℝ (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (Y, t) (0, 1) := by
        ext Y
        have hp : HasDerivAt (fun s : ℝ ↦ (Y, s)) (0, 1) t :=
          (hasDerivAt_const t Y).prodMk (hasDerivAt_id t)
        exact (((hθ.differentiable (by decide)).differentiableAt).hasFDerivAt.comp_hasDerivAt
          t hp).deriv
      rw [hfn]
      exact ((hθ.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const).comp
        (contDiff_id.prodMk contDiff_const)
    have hfn : (fun Y ↦ gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y j) =
        fun Y ↦ fderiv ℝ (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y (EuclideanSpace.single j 1) := by
      ext Y; rw [gradScalar3_apply, partialScalar3_def]
    rw [hfn]
    exact ((hθt_c2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
      (by decide) |>.differentiableAt
  have hq1_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ deriv (fun s ↦ qR Y s) t j) X := by
    intro j
    have hfn : (fun Y ↦ deriv (fun s ↦ qR Y s) t j) = fun Y ↦ deriv (fun s ↦ qR Y s j) t := by
      ext Y; exact mgt_deriv_vec3_apply (hq_diff_s Y t) j
    rw [hfn]
    exact (((hqjt_c2 j).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by decide)).differentiableAt
  have hq2_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun Y ↦ deriv (deriv (fun s ↦ qR Y s)) t j) X := by
    intro j
    have hfn : (fun Y ↦ deriv (deriv (fun s ↦ qR Y s)) t j) =
        fun Y ↦ fderiv ℝ (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ qR p.1 u j) p.2) (Y, t) (0, 1) := by
      ext Y
      rw [mgt_deriv_vec3_apply (hq_diff2_s Y t) j]
      have hp : HasDerivAt (fun s : ℝ ↦ (Y, s)) (0, 1) t :=
        (hasDerivAt_const t Y).prodMk (hasDerivAt_id t)
      have hd := (((hqjt_c2 j).differentiable
        (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hp).deriv
      convert hd using 2; ext s; exact mgt_deriv_vec3_apply (hq_diff_s Y s) j
    rw [hfn]
    exact (((hqjt_c2 j).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const |>.comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by decide) |>.differentiableAt
  have hdiv_eq := congrArg (fun F : Vec3 → Vec3 ↦ divVec3 F X) (funext hQ)
  have hlhs : divVec3 (fun Y ↦ τ • deriv (deriv (fun s ↦ qR Y s)) t +
      deriv (fun s ↦ qR Y s) t) X =
      τ * divVec3 (fun Y ↦ deriv (deriv (fun s ↦ qR Y s)) t) X +
        divVec3 (fun Y ↦ deriv (fun s ↦ qR Y s) t) X := by
    simp only [divVec3_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfn : (fun Y ↦ (τ • deriv (deriv (fun s ↦ qR Y s)) t + deriv (fun s ↦ qR Y s) t) j) =
        fun Y ↦ τ * deriv (deriv (fun s ↦ qR Y s)) t j + deriv (fun s ↦ qR Y s) t j := by
          ext Y; simp
    rw [hfn, partialScalar3_add j ((hq2_diff j).const_mul τ) (hq1_diff j),
      partialScalar3_smul j τ (hq2_diff j)]
  have hrhs : divVec3 (fun Y ↦ -ξ • gradScalar3 (fun Z ↦ θ Z t) Y -
      κ • gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y) X =
      -ξ * laplacianScalar3 (fun Z ↦ θ Z t) X -
        κ * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X := by
    rw [laplacianScalar3_def, laplacianScalar3_def]
    simp only [divVec3_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfn : (fun Y ↦ (-ξ • gradScalar3 (fun Z ↦ θ Z t) Y -
          κ • gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y) j) =
        fun Y ↦ (-ξ) * gradScalar3 (fun Z ↦ θ Z t) Y j -
          κ * gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y j := by ext Y; simp
    rw [hfn, partialScalar3_sub j ((hθ_grad_diff j).const_mul (-ξ)) ((hθt_grad_diff j).const_mul κ),
      partialScalar3_smul j (-ξ) (hθ_grad_diff j), partialScalar3_smul j κ (hθt_grad_diff j)]
  rw [hlhs, hrhs, hdiv_d2, hdiv_d1 t] at hdiv_eq
  have hlin : (ρR * cv) * (τ * deriv (deriv (deriv (fun s ↦ θ X s))) t +
      deriv (deriv (fun s ↦ θ X s)) t) =
      ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        κ * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X := by
    linear_combination -hdiv_eq
  rw [← hlin, inv_mul_cancel_left₀ hρcv]

/-- **Separation of variables for the MGT temperature equation** (`\eqref{Tqui}`,
`main.tex:1141-1148`): setting $\theta(\mathbf{X}, t) = T(t) Y(\mathbf{X})$ with
$-\nabla_{\mathrm{R}}^2 Y(\mathbf{X}) = \Lambda Y(\mathbf{X})$ and $Y(\mathbf{X}) \neq 0$ reduces
`\eqref{eqqui1}` to
$\tau \dddot{T}(t) + \ddot{T}(t) = -\tilde{\Lambda}(\xi T(t) + \kappa \dot{T}(t))$
with $\tilde{\Lambda} = \Lambda / (\rho_{\mathrm{R}} c_v)$. -/
theorem mgt_separation_of_variables
    {T : ℝ → ℝ} {Y_sp : Vec3 → ℝ} {τ ξ κ ρR cv Λ : ℝ} {X : Vec3} {t : ℝ}
    (hY0 : Y_sp X ≠ 0)
    (hT : ContDiff ℝ 3 T)
    (hY : ContDiff ℝ 2 Y_sp)
    (heig : -laplacianScalar3 Y_sp X = Λ * Y_sp X) :
    let θ := fun Z s ↦ T s * Y_sp Z
    let Λ_tilde := Λ / (ρR * cv)
    (τ * deriv (deriv (deriv (fun s ↦ θ X s))) t +
        deriv (deriv (fun s ↦ θ X s)) t =
      (ρR * cv)⁻¹ * (ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        κ * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X)) ↔
      τ * deriv (deriv (deriv T)) t + deriv (deriv T) t =
        -Λ_tilde * (ξ * T t + κ * deriv T t) := by
  intro θ Λ_tilde
  have hT1 : ∀ s, DifferentiableAt ℝ T s := fun s ↦
    (hT.differentiable (by decide)).differentiableAt
  have hT_d1_c2 : ContDiff ℝ 2 (deriv T) := by
    change ContDiff ℝ 2 (fun s ↦ fderiv ℝ T s 1)
    exact (hT.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hT2 : ∀ s, DifferentiableAt ℝ (deriv T) s := fun s ↦
    (hT_d1_c2.differentiable (by decide)).differentiableAt
  have hT3 : DifferentiableAt ℝ (deriv (deriv T)) t :=
    mgt_differentiableAt_fderiv_apply hT_d1_c2.contDiffAt (1 : ℝ)
  have hY1 : ∀ Z, DifferentiableAt ℝ Y_sp Z := fun Z ↦
    (hY.differentiable (by decide)).differentiableAt
  have hd1 : ∀ s, deriv (fun u ↦ θ X u) s = deriv T s * Y_sp X := fun s ↦
    ((hT1 s).hasDerivAt.mul_const (Y_sp X)).deriv
  have hd2 : ∀ s, deriv (deriv (fun u ↦ θ X u)) s = deriv (deriv T) s * Y_sp X := fun s ↦ by
    rw [funext hd1]; exact ((hT2 s).hasDerivAt.mul_const (Y_sp X)).deriv
  have hd3 : deriv (deriv (deriv (fun u ↦ θ X u))) t = deriv (deriv (deriv T)) t * Y_sp X := by
    rw [funext hd2]; exact (hT3.hasDerivAt.mul_const (Y_sp X)).deriv
  have hgrad_scale : ∀ c : ℝ, gradScalar3 (fun Z ↦ c * Y_sp Z) =
    fun Z ↦ c • gradScalar3 Y_sp Z := by
    intro c; ext Z j
    rw [gradScalar3_apply, partialScalar3_smul j c (hY1 Z), PiLp.smul_apply, smul_eq_mul,
      gradScalar3_apply]
  have hlap_scale : ∀ c : ℝ, laplacianScalar3 (fun Z ↦ c * Y_sp Z) X =
      c * laplacianScalar3 Y_sp X := by
    intro c; rw [laplacianScalar3_def, hgrad_scale c, divVec3_apply, laplacianScalar3_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfn : (fun Y ↦ (c • gradScalar3 Y_sp Y) j) = fun Y ↦ c * partialScalar3 j Y_sp Y := by
      ext Y; simp [gradScalar3_apply]
    have hdiff : DifferentiableAt ℝ (partialScalar3 j Y_sp) X := by
      rw [funext (partialScalar3_def j Y_sp)]
      exact mgt_differentiableAt_fderiv_apply hY.contDiffAt (EuclideanSpace.single j 1)
    rw [hfn, partialScalar3_smul j c hdiff]
  have hfn_dt : (fun Z ↦ deriv (fun s ↦ θ Z s) t) = fun Z ↦ deriv T t * Y_sp Z := by
    ext Z; exact ((hT1 t).hasDerivAt.mul_const (Y_sp Z)).deriv
  have hlapY : laplacianScalar3 Y_sp X = -(Λ * Y_sp X) := by linarith
  rw [hd3, hd2 t, hfn_dt, hlap_scale (T t), hlap_scale (deriv T t), hlapY]
  have hlhs_eq : τ * (deriv (deriv (deriv T)) t * Y_sp X) + deriv (deriv T) t * Y_sp X =
      (τ * deriv (deriv (deriv T)) t + deriv (deriv T) t) * Y_sp X := by ring
  have hrhs_eq : (ρR * cv)⁻¹ * (ξ * (T t * -(Λ * Y_sp X)) + κ * (deriv T t * -(Λ * Y_sp X))) =
      (-Λ_tilde * (ξ * T t + κ * deriv T t)) * Y_sp X := by
    dsimp only [Λ_tilde]; ring
  rw [hlhs_eq, hrhs_eq]
  exact ⟨fun h ↦ mul_right_cancel₀ hY0 h, fun h ↦ by rw [h]⟩

/-- **Exponential mode cubic dispersion relation** (`\eqref{wqui}`, `main.tex:1150-1153`):
$T(t) = e^{wt}$ ($w \in \mathbb{C}$) solves the separated MGT ODE
$\tau \dddot{T} + \ddot{T} = -\tilde{\Lambda}(\xi T + \kappa \dot{T})$ at time $t$ if and only if
$\tau w^3 + w^2 + \tilde{\Lambda}\kappa w + \tilde{\Lambda}\xi = 0$. -/
theorem mgt_exp_mode_iff (τ ξ κ Λ_tilde t : ℝ) (w : ℂ) :
    let T : ℝ → ℂ := fun s ↦ Complex.exp (w * (s : ℂ))
    ((τ : ℂ) * deriv (deriv (deriv T)) t + deriv (deriv T) t =
      -((Λ_tilde : ℂ) * ((ξ : ℂ) * T t + (κ : ℂ) * deriv T t))) ↔
      (τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ) = 0 := by
  intro T
  have hd1 : ∀ s : ℝ, deriv T s = w * T s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul w
    have h2 : HasDerivAt T (Complex.exp (w * (s : ℂ)) * w) s :=
      (Complex.hasDerivAt_exp (w * (s : ℂ))).comp s h1
    simpa [T, mul_comm] using h2.deriv
  have hd2 : ∀ s : ℝ, deriv (deriv T) s = w ^ 2 * T s := by
    intro s; rw [funext hd1]
    have h1 : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul w
    have h2 : HasDerivAt (fun u : ℝ ↦ w * T u) (w * (Complex.exp (w * (s : ℂ)) * w)) s :=
      ((Complex.hasDerivAt_exp (w * (s : ℂ))).comp s h1).const_mul w
    rw [h2.deriv]; dsimp only [T]; ring
  have hd3 : deriv (deriv (deriv T)) t = w ^ 3 * T t := by
    rw [funext hd2]
    have h1 : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul w
    have h2 : HasDerivAt (fun u : ℝ ↦ w ^ 2 * T u)
        (w ^ 2 * (Complex.exp (w * (t : ℂ)) * w)) t :=
      ((Complex.hasDerivAt_exp (w * (t : ℂ))).comp t h1).const_mul (w ^ 2)
    rw [h2.deriv]; dsimp only [T]; ring
  rw [hd3, hd2 t, hd1 t]
  have hexp_ne : T t ≠ 0 := Complex.exp_ne_zero _
  have hfac : (τ : ℂ) * (w ^ 3 * T t) + w ^ 2 * T t +
      (Λ_tilde : ℂ) * ((ξ : ℂ) * T t + (κ : ℂ) * (w * T t)) =
      ((τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w +
        ((Λ_tilde * ξ : ℝ) : ℂ)) * T t := by
    push_cast; ring
  constructor
  · intro h
    have h0 : ((τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w +
        ((Λ_tilde * ξ : ℝ) : ℂ)) * T t = 0 := by
      rw [← hfac]; linear_combination h
    exact (mul_eq_zero.mp h0).resolve_right hexp_ne
  · intro h
    have h0 : ((τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w +
        ((Λ_tilde * ξ : ℝ) : ℂ)) * T t = 0 := by rw [h, zero_mul]
    rw [← hfac] at h0; linear_combination h0

/-- **Routh--Hurwitz stability criterion for the MGT cubic** (`\eqref{quicase}`,
`main.tex:1154-1157`): for $\tau \neq 0$, $\rho_{\mathrm{R}} c_v > 0$, and positive Laplacian
eigenvalues $\Lambda_n > 0$ ($\tilde{\Lambda}_n = \Lambda_n / (\rho_{\mathrm{R}} c_v)$), all
roots $w \in \mathbb{C}$ of $\tau w^3 + w^2 + \tilde{\Lambda}_n \kappa w + \tilde{\Lambda}_n \xi =
0$ have $\mathrm{Re}(w) < 0$ for all $n \in \mathbb{N}$ if and only if
$\tau > 0$, $\xi > 0$, $\kappa > 0$, and $\kappa > \tau\xi$. -/
theorem mgt_routh_hurwitz_iff
    {τ ξ κ ρR cv : ℝ} {Λ : ℕ → ℝ}
    (hτ : τ ≠ 0) (hρcv : 0 < ρR * cv)
    (hΛ_pos : ∀ n : ℕ, 0 < Λ n) :
    let Λ_tilde := fun n : ℕ ↦ Λ n / (ρR * cv)
    (∀ n : ℕ, ∀ w : ℂ,
        (τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde n * κ : ℝ) : ℂ) * w +
          ((Λ_tilde n * ξ : ℝ) : ℂ) = 0 → w.re < 0) ↔
      0 < τ ∧ 0 < ξ ∧ 0 < κ ∧ τ * ξ < κ := by
  intro Λ_tilde
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hΛt_pos : ∀ n : ℕ, 0 < Λ_tilde n := fun n ↦ div_pos (hΛ_pos n) hρcv
  have hcubic_equiv : ∀ n : ℕ,
      (∀ w : ℂ, (τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde n * κ : ℝ) : ℂ) * w +
        ((Λ_tilde n * ξ : ℝ) : ℂ) = 0 → w.re < 0) ↔
      0 < τ⁻¹ ∧ 0 < Λ_tilde n * κ / τ ∧ 0 < Λ_tilde n * ξ / τ ∧
        Λ_tilde n * ξ / τ < τ⁻¹ * (Λ_tilde n * κ / τ) := by
    intro n
    rw [← Polynomial.forall_re_neg_of_cubic_iff]
    refine forall_congr' fun w ↦ imp_congr ?_ Iff.rfl
    constructor
    · intro h
      have hm := congrArg ((τ : ℂ)⁻¹ * ·) h
      push_cast at hm ⊢
      field_simp [hτc] at hm ⊢
      linear_combination hm
    · intro h
      have hm := congrArg ((τ : ℂ) * ·) h
      push_cast at hm ⊢
      field_simp [hτc] at hm ⊢
      linear_combination hm
  simp_rw [hcubic_equiv]
  constructor
  · intro hall
    obtain ⟨h1, h2, h3, h4⟩ := hall 0
    have hτ_pos : 0 < τ := inv_pos.mp h1
    have hΛ0 := hΛt_pos 0
    have hκ_pos : 0 < κ := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hτ_pos).mp h2)
      (le_of_lt hΛ0)
    have hξ_pos : 0 < ξ := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hτ_pos).mp h3)
      (le_of_lt hΛ0)
    have hmul := mul_lt_mul_of_pos_left h4 (mul_pos (sq_pos_of_ne_zero hτ) (inv_pos.mpr hΛ0))
    have hsimp : τ ^ 2 * (Λ_tilde 0)⁻¹ * (Λ_tilde 0 * ξ / τ) = τ * ξ := by
      field_simp [hτ, ne_of_gt hΛ0]
    have hsimp2 : τ ^ 2 * (Λ_tilde 0)⁻¹ * (τ⁻¹ * (Λ_tilde 0 * κ / τ)) = κ := by
      field_simp [hτ, ne_of_gt hΛ0]
    rw [hsimp, hsimp2] at hmul
    exact ⟨hτ_pos, hξ_pos, hκ_pos, hmul⟩
  · rintro ⟨hτ_pos, hξ_pos, hκ_pos, hlt⟩ n
    have hΛn := hΛt_pos n
    refine ⟨inv_pos.mpr hτ_pos, div_pos (mul_pos hΛn hκ_pos) hτ_pos,
      div_pos (mul_pos hΛn hξ_pos) hτ_pos, ?_⟩
    have h1 : Λ_tilde n * (τ * ξ) < Λ_tilde n * κ := mul_lt_mul_of_pos_left hlt hΛn
    have h2 : Λ_tilde n * (τ * ξ) / τ ^ 2 < Λ_tilde n * κ / τ ^ 2 :=
      div_lt_div_of_pos_right h1 (sq_pos_of_ne_zero hτ)
    have hs1 : Λ_tilde n * (τ * ξ) / τ ^ 2 = Λ_tilde n * ξ / τ := by field_simp [hτ]
    have hs2 : Λ_tilde n * κ / τ ^ 2 = τ⁻¹ * (Λ_tilde n * κ / τ) := by field_simp [hτ]
    rwa [hs1, hs2] at h2

/-- **Cubic discriminant identity** (`main.tex:1158-1164`): when
$\tau w^3 + w^2 + \tilde{\Lambda}\kappa w + \tilde{\Lambda}\xi = \tau(w - w_1)(w - w_2)(w - w_3)$
with $\tau \neq 0$, the discriminant $\mathrm{Discr}_w = \tau^4(w_1 - w_2)^2(w_1 - w_3)^2(w_2 -
w_3)^2$ equals $-\tilde{\Lambda}(4\kappa^3\tau\tilde{\Lambda}^2 +
(9\tau\xi(3\tau\xi - 2\kappa) - \kappa^2)\tilde{\Lambda} + 4\xi)$. -/
theorem mgt_cubic_discriminant_eq
    {τ ξ κ Λ_tilde : ℝ} {w1 w2 w3 : ℂ}
    (hτ : τ ≠ 0)
    (hroots : ∀ w : ℂ,
      (τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ) =
        (τ : ℂ) * (w - w1) * (w - w2) * (w - w3)) :
    (τ : ℂ) ^ 4 * (w1 - w2) ^ 2 * (w1 - w3) ^ 2 * (w2 - w3) ^ 2 =
      -((Λ_tilde : ℂ) *
        (4 * (κ : ℂ) ^ 3 * (τ : ℂ) * (Λ_tilde : ℂ) ^ 2 +
          (9 * (τ : ℂ) * (ξ : ℂ) * (3 * (τ : ℂ) * (ξ : ℂ) - 2 * (κ : ℂ)) - (κ : ℂ) ^ 2) *
            (Λ_tilde : ℂ) +
          4 * (ξ : ℂ))) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have h0 := hroots 0
  have h1 := hroots 1
  have hm1 := hroots (-1)
  have hv1 : w1 + w2 + w3 = -(τ : ℂ)⁻¹ := by
    have hlin : (τ : ℂ) * (w1 + w2 + w3) = -1 := by
      linear_combination (h1 + hm1 - 2 * h0) / 2
    field_simp [hτc] at hlin ⊢; linear_combination hlin
  have hv2 : w1 * w2 + w1 * w3 + w2 * w3 = (Λ_tilde : ℂ) * (κ : ℂ) / (τ : ℂ) := by
    have hlin : 2 * (τ : ℂ) * (w1 * w2 + w1 * w3 + w2 * w3) = 2 * ((Λ_tilde : ℂ) * (κ : ℂ)) := by
      push_cast at h1 hm1 ⊢; linear_combination -(h1 - hm1)
    field_simp [hτc] at hlin ⊢; linear_combination hlin
  have hv3 : w1 * w2 * w3 = -((Λ_tilde : ℂ) * (ξ : ℂ) / (τ : ℂ)) := by
    push_cast at h0
    have hlin : (τ : ℂ) * (w1 * w2 * w3) = -((Λ_tilde : ℂ) * (ξ : ℂ)) := by linear_combination h0
    field_simp [hτc] at hlin ⊢; linear_combination hlin
  have hvieta : (w1 - w2) ^ 2 * (w1 - w3) ^ 2 * (w2 - w3) ^ 2 =
      (w1 + w2 + w3) ^ 2 * (w1 * w2 + w1 * w3 + w2 * w3) ^ 2 -
        4 * (w1 * w2 + w1 * w3 + w2 * w3) ^ 3 -
        4 * (w1 + w2 + w3) ^ 3 * (w1 * w2 * w3) +
        18 * (w1 + w2 + w3) * (w1 * w2 + w1 * w3 + w2 * w3) * (w1 * w2 * w3) -
        27 * (w1 * w2 * w3) ^ 2 := by ring
  calc (τ : ℂ) ^ 4 * (w1 - w2) ^ 2 * (w1 - w3) ^ 2 * (w2 - w3) ^ 2
      = (τ : ℂ) ^ 4 * ((w1 - w2) ^ 2 * (w1 - w3) ^ 2 * (w2 - w3) ^ 2) := by ring
    _ = -((Λ_tilde : ℂ) *
          (4 * (κ : ℂ) ^ 3 * (τ : ℂ) * (Λ_tilde : ℂ) ^ 2 +
            (9 * (τ : ℂ) * (ξ : ℂ) * (3 * (τ : ℂ) * (ξ : ℂ) - 2 * (κ : ℂ)) - (κ : ℂ) ^ 2) *
              (Λ_tilde : ℂ) +
            4 * (ξ : ℂ))) := by
        rw [hvieta, hv1, hv2, hv3]; field_simp [hτc]; ring

/-- For $\tau > 0$, $\kappa > 0$, and $\xi > 0$, the MGT cubic discriminant is strictly negative
for all sufficiently large $\tilde{\Lambda} > 0$, forcing a pair of non-real complex conjugate
oscillatory modes (`main.tex:1165-1166`). -/
theorem mgt_cubic_discriminant_eventually_neg
    {τ ξ κ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ) (hκ : 0 < κ) :
    ∃ L₀ : ℝ, ∀ Λ_tilde > L₀,
      -Λ_tilde * (4 * κ ^ 3 * τ * Λ_tilde ^ 2 +
        (9 * τ * ξ * (3 * τ * ξ - 2 * κ) - κ ^ 2) * Λ_tilde + 4 * ξ) < 0 := by
  let a : ℝ := 4 * κ ^ 3 * τ
  let b : ℝ := 9 * τ * ξ * (3 * τ * ξ - 2 * κ) - κ ^ 2
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨max 1 (|b| / a), fun Λ_tilde hΛ ↦ ?_⟩
  have hΛ1 : 1 < Λ_tilde := lt_of_le_of_lt (le_max_left _ _) hΛ
  have hΛ0 : 0 < Λ_tilde := by linarith
  have hΛb : |b| / a < Λ_tilde := lt_of_le_of_lt (le_max_right _ _) hΛ
  have hba : |b| < a * Λ_tilde := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hΛb
  have hquad_pos : 0 < a * Λ_tilde ^ 2 + b * Λ_tilde + 4 * ξ := by
    have h1 : a * Λ_tilde ^ 2 + b * Λ_tilde = Λ_tilde * (a * Λ_tilde + b) := by ring
    have h2 : 0 < a * Λ_tilde + b := by linarith [neg_abs_le b]
    have h3 : 0 < Λ_tilde * (a * Λ_tilde + b) := mul_pos hΛ0 h2
    linarith [show 0 < 4 * ξ by positivity]
  dsimp only [a, b] at hquad_pos
  nlinarith

/-- **Counterexample to the omitted $+\kappa^2\tilde{\Lambda}^2$ term in `main.tex:1164`**:
for $\tau = \xi = \kappa = \tilde{\Lambda} = 1$, the MGT cubic $w^3 + w^2 + w + 1 =
(w + 1)(w - i)(w + i)$ has discriminant $-16$, whereas the formula printed at `main.tex:1164`
without $-\kappa^2$ evaluates to $-17 \neq -16$. -/
theorem counterexample_mgt_cubic_discriminant :
    let τ : ℝ := 1
    let ξ : ℝ := 1
    let κ : ℝ := 1
    let Λ_tilde : ℝ := 1
    let w1 : ℂ := -1
    let w2 : ℂ := Complex.I
    let w3 : ℂ := -Complex.I
    (∀ w : ℂ,
      (τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ) =
        (τ : ℂ) * (w - w1) * (w - w2) * (w - w3)) ∧
    (τ : ℂ) ^ 4 * (w1 - w2) ^ 2 * (w1 - w3) ^ 2 * (w2 - w3) ^ 2 = (-16 : ℂ) ∧
    (τ : ℂ) ^ 4 * (w1 - w2) ^ 2 * (w1 - w3) ^ 2 * (w2 - w3) ^ 2 ≠
      -((Λ_tilde : ℂ) *
        (4 * (κ : ℂ) ^ 3 * (τ : ℂ) * (Λ_tilde : ℂ) ^ 2 +
          9 * (τ : ℂ) * (ξ : ℂ) * (3 * (τ : ℂ) * (ξ : ℂ) - 2 * (κ : ℂ)) * (Λ_tilde : ℂ) +
          4 * (ξ : ℂ))) := by
  intro τ ξ κ Λ_tilde w1 w2 w3
  have hroots : ∀ w : ℂ,
      (τ : ℂ) * w ^ 3 + w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ) =
        (τ : ℂ) * (w - w1) * (w - w2) * (w - w3) := by
    intro w
    dsimp only [τ, ξ, κ, Λ_tilde, w1, w2, w3]
    push_cast
    linear_combination (w + 1) * Complex.I_sq
  have hdisc : (τ : ℂ) ^ 4 * (w1 - w2) ^ 2 * (w1 - w3) ^ 2 * (w2 - w3) ^ 2 = (-16 : ℂ) := by
    rw [mgt_cubic_discriminant_eq (by norm_num) hroots]
    dsimp only [τ, ξ, κ, Λ_tilde]
    norm_num
  refine ⟨hroots, hdisc, ?_⟩
  rw [hdisc]
  dsimp only [τ, ξ, κ, Λ_tilde]
  norm_num

end Papers.arxiv_2312_09892
