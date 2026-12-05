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

public import Papers.arxiv_2312_09892.BurgersModel

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Joseph--Preziosi Temperature PDE and Routh--Hurwitz Spectral Stability

Formalization of the Joseph--Preziosi temperature equation subsection (`main.tex:1370-1428`) of
Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models of heat conduction in continuum
thermodynamics* (`arXiv:2312.09892v1`), verified under standard Lean axioms:

* Derivation of the third-order Joseph--Preziosi temperature PDE (`\eqref{JP_temp_eq}`) from
  rigid energy balance and the isotropic Burgers heat-flux law;
* Separation of variables (`\eqref{T}`) into the spatial Laplacian eigenvalue problem and the
  third-order temporal ODE, and exponential mode dispersion relation (`\eqref{wpo}`);
* Routh--Hurwitz stability characterization (`\eqref{RHu}` and sign-repaired `\eqref{RHu1}`) with
  genuine-carrier counterexamples in both directions;
* Spectral stability analysis across Burgers Cases (i), (ii) (`\eqref{Bur_strange}`), and (iii),
  and the joint thermodynamic-dynamic consistency equivalence (`main.tex:1423-1426`).

## Main declarations

* `Papers.«arxiv-2312.09892».joseph_preziosi_temperature_pde`,
  `Papers.«arxiv-2312.09892».joseph_preziosi_separation_of_variables`,
  `Papers.«arxiv-2312.09892».joseph_preziosi_exp_mode_iff`,
  `Papers.«arxiv-2312.09892».joseph_preziosi_routh_hurwitz_iff`,
  `Papers.«arxiv-2312.09892».joseph_preziosi_rhu1_sign_counterexample`,
  `Papers.«arxiv-2312.09892».burgers_case_i_dynamically_unstable`,
  `Papers.«arxiv-2312.09892».burgers_case_ii_zero_root_and_hurwitz`,
  `Papers.«arxiv-2312.09892».burgers_case_ii_neg_branch_iff_first_eigenvalue`,
  `Papers.«arxiv-2312.09892».burgers_case_iii_neg_branch_fails_unbounded_spectrum`,
  `Papers.«arxiv-2312.09892».burgers_thermodynamic_and_dynamic_consistency_iff`.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 5.4, Joseph--Preziosi subsection (`main.tex:1370-1428`): `\eqref{JP_temp_eq}`,
    `\eqref{T}`, `\eqref{wpo}`, `\eqref{RHu}`, `\eqref{RHu1}`, `\eqref{Bur_strange}`, and the
    joint thermodynamic-dynamic consistency characterization.

## Formalization notes

* In `main.tex:1397` (`\eqref{RHu1}`), the fifth inequality for the negative-leading-coefficient
  branch $\lambda < 0$ of the cubic $\lambda w^3 + \tau w^2 + (1 + \tilde{\Lambda}_n \tau \nu) w +
  \tilde{\Lambda}_n \mu = 0$ is printed as $\tau + \tilde{\Lambda}_n(\tau^2 \nu - \lambda \mu) < 0$
  instead of $\tau + \tilde{\Lambda}_n(\tau^2 \nu - \lambda \mu) > 0$: because the Hurwitz
  determinant $a_2 a_1 - a_3 a_0 = (-a_2)(-a_1) - (-a_3)(-a_0)$ is homogeneous of degree $2$ in the
  polynomial coefficients, negating all four coefficients preserves its positivity. Proven sharp
  repair: `joseph_preziosi_routh_hurwitz_iff`; genuine-carrier counterexamples in both directions:
  `joseph_preziosi_rhu1_sign_counterexample`. The paper's subsequent rejection of $\lambda < 0$ in
  Case (iii) (`main.tex:1419-1426`) remains valid because $\mu > 0$ and $\tilde{\Lambda}_n > 0$
  already violate $\tilde{\Lambda}_n \mu < 0$ (and $\tau + \tilde{\Lambda}_n(\tau^2 \nu -
  \lambda \mu) > 0$ for large $\tilde{\Lambda}_n$).
-/

public section

namespace Papers.arxiv_2312_09892

open MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

/-! ### Local Calculus and Algebraic Helpers -/

private lemma jp_deriv_vec3_apply {u : ℝ → Vec3} {t : ℝ} (hu : DifferentiableAt ℝ u t) (i : Fin 3) :
    deriv u t i = deriv (fun s ↦ u s i) t :=
  (((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).deriv).symm

private lemma jp_div_pos_iff_neg_right {a b : ℝ} (hb : b < 0) : 0 < a / b ↔ a < 0 := by
  rw [div_pos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ absurd h (not_lt_of_gt hb)) (fun ⟨h, _⟩ ↦ h),
        fun h ↦ Or.inr ⟨h, hb⟩⟩

private lemma deriv_eq_fderiv_time {f : Vec3 → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : Vec3 × ℝ ↦ f p.1 p.2)) (Y : Vec3) (s : ℝ) :
    deriv (fun u ↦ f Y u) s = fderiv ℝ (fun p : Vec3 × ℝ ↦ f p.1 p.2) (Y, s) (0, 1) := by
  have hp : HasDerivAt (fun u : ℝ ↦ (Y, u)) (0, 1) s :=
    (hasDerivAt_const s Y).prodMk (hasDerivAt_id s)
  exact ((hf.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hp).deriv

private lemma contDiff_deriv_time {f : Vec3 → ℝ → ℝ}
    (hf : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ f p.1 u) p.2) := by
  have hfn : (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ f p.1 u) p.2) =
      fun p ↦ fderiv ℝ (fun r : Vec3 × ℝ ↦ f r.1 r.2) p (0, 1) :=
    funext fun p ↦ deriv_eq_fderiv_time (hf.of_le (by decide)) p.1 p.2
  rw [hfn]
  exact (hf.fderiv_right (m := 2) (by decide)).clm_apply
    (contDiff_const (c := ((0 : Vec3), (1 : ℝ))))

private lemma differentiableAt_partial_time_slice {g : Vec3 → ℝ → ℝ}
    (hg : ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ g p.1 p.2)) (j : Fin 3) (X : Vec3) (s : ℝ) :
    DifferentiableAt ℝ (fun τ' ↦ partialScalar3 j (fun Y ↦ g Y τ') X) s := by
  have hfn : (fun τ' ↦ partialScalar3 j (fun Y ↦ g Y τ') X) =
      fun τ' ↦ fderiv ℝ (fun p : Vec3 × ℝ ↦ g p.1 p.2) (X, τ')
        (EuclideanSpace.single j 1, 0) := by
    ext τ'
    have hd : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ g p.1 p.2) (X, τ') :=
      ((hg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by decide)).differentiableAt
    have hcomp := HasFDerivAt.comp X hd.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X τ')
    rw [partialScalar3_def]
    change fderiv ℝ ((fun p : Vec3 × ℝ ↦ g p.1 p.2) ∘ fun Y ↦ (Y, τ')) X
      (EuclideanSpace.single j 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [hfn]
  have hfd := (hg.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiff_const (c := (EuclideanSpace.single j 1, (0 : ℝ))))
  exact ((hfd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)).differentiableAt

private lemma differentiableAt_partial_space_slice {g : Vec3 → ℝ → ℝ}
    (hg : ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ g p.1 p.2)) (j : Fin 3) (X : Vec3) (t : ℝ) :
    DifferentiableAt ℝ (fun Y ↦ partialScalar3 j (fun Z ↦ g Z t) Y) X := by
  have hc : ContDiff ℝ 2 (fun Y ↦ g Y t) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hfn : (fun Y ↦ partialScalar3 j (fun Z ↦ g Z t) Y) =
      fun Y ↦ fderiv ℝ (fun Z ↦ g Z t) Y (EuclideanSpace.single j 1) :=
    funext fun Y ↦ partialScalar3_def j (fun Z ↦ g Z t) Y
  rw [hfn]
  exact (((hc.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiff_const (c := EuclideanSpace.single j 1))).differentiable (by decide)).differentiableAt

private lemma divVec3_linear_comb {f g h : Vec3 → Vec3} {a b : ℝ} {X : Vec3}
    (hf : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ f Y j) X)
    (hg : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ g Y j) X)
    (hh : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ h Y j) X) :
    divVec3 (fun Y ↦ a • f Y + b • g Y + h Y) X =
      a * divVec3 f X + b * divVec3 g X + divVec3 h X := by
  simp only [divVec3_apply]
  have hj : ∀ j : Fin 3, partialScalar3 j (fun Y ↦ (a • f Y + b • g Y + h Y) j) X =
      a * partialScalar3 j (fun Y ↦ f Y j) X + b * partialScalar3 j (fun Y ↦ g Y j) X +
        partialScalar3 j (fun Y ↦ h Y j) X := by
    intro j
    have hfn : (fun Y ↦ (a • f Y + b • g Y + h Y) j) =
        fun Y ↦ (a * f Y j + b * g Y j) + h Y j := by ext Y; simp
    rw [hfn, partialScalar3_add j (f := fun Y ↦ a * f Y j + b * g Y j) (g := fun Y ↦ h Y j)
        (((hf j).const_mul a).add ((hg j).const_mul b)) (hh j),
      partialScalar3_add j (f := fun Y ↦ a * f Y j) (g := fun Y ↦ b * g Y j)
        ((hf j).const_mul a) ((hg j).const_mul b),
      partialScalar3_smul j a (hf j), partialScalar3_smul j b (hg j)]
  simp_rw [hj, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma divVec3_sub_smul {f g : Vec3 → Vec3} {a b : ℝ} {X : Vec3}
    (hf : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ f Y j) X)
    (hg : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ g Y j) X) :
    divVec3 (fun Y ↦ a • f Y - b • g Y) X = a * divVec3 f X - b * divVec3 g X := by
  simp only [divVec3_apply]
  have hj : ∀ j : Fin 3, partialScalar3 j (fun Y ↦ (a • f Y - b • g Y) j) X =
      a * partialScalar3 j (fun Y ↦ f Y j) X - b * partialScalar3 j (fun Y ↦ g Y j) X := by
    intro j
    have hfn : (fun Y ↦ (a • f Y - b • g Y) j) = fun Y ↦ a * f Y j - b * g Y j := by ext Y; simp
    rw [hfn, partialScalar3_sub j (f := fun Y ↦ a * f Y j) (g := fun Y ↦ b * g Y j)
        ((hf j).const_mul a) ((hg j).const_mul b),
      partialScalar3_smul j a (hf j), partialScalar3_smul j b (hg j)]
  simp_rw [hj, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-! ### Joseph--Preziosi Temperature PDE and Separation of Variables -/

/-- **Joseph--Preziosi third-order temperature PDE** (`\eqref{JP_temp_eq}`): combining the rigid
energy balance $\rho_{\mathrm{R}} c_v \dot{\theta} = -\nabla_{\mathrm{R}} \cdot
\mathbf{q}_{\mathrm{R}}$ (with zero heat supply) and the isotropic Burgers heat-flux law for
$C^3$ fields yields $\lambda \dddot{\theta} + \tau \ddot{\theta} + \dot{\theta} =
(\rho_{\mathrm{R}} c_v)^{-1} (\mu \nabla_{\mathrm{R}}^2 \theta +
\tau \nu \nabla_{\mathrm{R}}^2 \dot{\theta})$. -/
theorem joseph_preziosi_temperature_pde
    {θ : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3}
    {lam τ μ ν ρR cv : ℝ} {X : Vec3} {t : ℝ}
    (hρcv : ρR * cv ≠ 0)
    (hθ : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ θ p.1 p.2))
    (hqR : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ qR p.1 p.2))
    (henergy : ∀ Y s, ρR * cv * deriv (fun u ↦ θ Y u) s = -divVec3 (fun Z ↦ qR Z s) Y)
    (hburg : ∀ Y, IsIsotropicBurgersConductor lam τ μ ν
      (qR Y t) (deriv (fun s ↦ qR Y s) t) (deriv (deriv (fun s ↦ qR Y s)) t)
      (gradScalar3 (fun Z ↦ θ Z t) Y)
      (gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y)) :
    lam * deriv (deriv (deriv (fun s ↦ θ X s))) t +
      τ * deriv (deriv (fun s ↦ θ X s)) t +
      deriv (fun s ↦ θ X s) t =
      (ρR * cv)⁻¹ *
        (μ * laplacianScalar3 (fun Z ↦ θ Z t) X +
          τ * ν * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X) := by
  have hqj_c3 : ∀ j : Fin 3, ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ qR p.1 p.2 j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.comp hqR
  have hqjt_c2 := fun j ↦ contDiff_deriv_time (f := fun Y s ↦ qR Y s j) (hqj_c3 j)
  have hq_diff_s : ∀ Y s, DifferentiableAt ℝ (fun u ↦ qR Y u) s := fun Y s ↦
    ((hqR.comp (contDiff_const.prodMk contDiff_id)).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ 3)).differentiable (by decide) |>.differentiableAt
  have hq_diff2_s : ∀ Y s, DifferentiableAt ℝ (deriv (fun u ↦ qR Y u)) s := fun Y s ↦
    (((hqR.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.hasFDerivAt_fderiv_apply
      le_rfl (1 : ℝ)).differentiableAt
  have hdiv_q_eq : ∀ s, divVec3 (fun Z ↦ qR Z s) X = -(ρR * cv * deriv (fun u ↦ θ X u) s) :=
    fun s ↦ by linarith [henergy X s]
  have hθX_c3 : ContDiff ℝ 3 (fun u ↦ θ X u) := hθ.comp (contDiff_const.prodMk contDiff_id)
  have hθX_d1 : ∀ s, DifferentiableAt ℝ (deriv (fun u ↦ θ X u)) s := fun s ↦
    (((hθX_c3.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (x := s)).hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt
  have hθX_d2 : DifferentiableAt ℝ (deriv (deriv (fun u ↦ θ X u))) t := by
    have hd1_c2 : ContDiff ℝ 2 (deriv (fun u ↦ θ X u)) := by
      change ContDiff ℝ 2 (fun s ↦ fderiv ℝ (fun u ↦ θ X u) s 1)
      exact (hθX_c3.fderiv_right (m := 2) (by decide)).clm_apply (contDiff_const (c := (1 : ℝ)))
    exact (hd1_c2.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt
  have hdiv_d1 : ∀ s, divVec3 (fun Y ↦ deriv (fun u ↦ qR Y u) s) X =
      -(ρR * cv * deriv (deriv (fun u ↦ θ X u)) s) := by
    intro s; rw [divVec3_apply]
    have hcomm : ∀ j : Fin 3, partialScalar3 j (fun Y ↦ deriv (fun u ↦ qR Y u) s j) X =
        deriv (fun τ' ↦ partialScalar3 j (fun Y ↦ qR Y τ' j) X) s := fun j ↦ by
      rw [show (fun Y ↦ deriv (fun u ↦ qR Y u) s j) = fun Y ↦ deriv (fun u ↦ qR Y u j) s from
        funext fun Y ↦ jp_deriv_vec3_apply (hq_diff_s Y s) j]
      exact partialScalar3_deriv_comm ((hqj_c3 j).of_le (by decide)).contDiffAt j
    simp_rw [hcomm]
    have hsum_d := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun j τ' ↦ partialScalar3 j (fun Y ↦ qR Y τ' j) X)
      fun j _ ↦ (differentiableAt_partial_time_slice (g := fun Y s ↦ qR Y s j)
        ((hqj_c3 j).of_le (by decide)) j X s).hasDerivAt
    have hdiv_fn : (fun τ' ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ qR Y τ' j) X) =
        fun τ' ↦ -(ρR * cv * deriv (fun u ↦ θ X u) τ') := by
      ext τ'; rw [← divVec3_apply, hdiv_q_eq τ']
    have hsum_eq : (∑ j : Fin 3, deriv (fun τ' ↦ partialScalar3 j (fun Y ↦ qR Y τ' j) X) s) =
        deriv (fun τ' ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ qR Y τ' j) X) s := by
      symm; convert hsum_d.deriv using 2; ext τ'; simp
    rw [hsum_eq, hdiv_fn, ((hθX_d1 s).hasDerivAt.const_mul (ρR * cv)).fun_neg.deriv]
  have hdiv_d2 : divVec3 (fun Y ↦ deriv (deriv (fun u ↦ qR Y u)) t) X =
      -(ρR * cv * deriv (deriv (deriv (fun u ↦ θ X u))) t) := by
    rw [divVec3_apply]
    have hcomm : ∀ j : Fin 3,
        partialScalar3 j (fun Y ↦ deriv (deriv (fun u ↦ qR Y u)) t j) X =
          deriv (fun s ↦ partialScalar3 j (fun Y ↦ deriv (fun u ↦ qR Y u j) s) X) t := fun j ↦ by
      have hfn : (fun Y ↦ deriv (deriv (fun u ↦ qR Y u)) t j) =
          fun Y ↦ deriv (fun s ↦ deriv (fun u ↦ qR Y u j) s) t := by
        ext Y; rw [jp_deriv_vec3_apply (hq_diff2_s Y t) j]
        congr 1; ext s; exact jp_deriv_vec3_apply (hq_diff_s Y s) j
      rw [hfn]; exact partialScalar3_deriv_comm (hqjt_c2 j).contDiffAt j
    simp_rw [hcomm]
    have hsum_d := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun j s ↦ partialScalar3 j (fun Y ↦ deriv (fun u ↦ qR Y u j) s) X)
      fun j _ ↦ (differentiableAt_partial_time_slice (hqjt_c2 j) j X t).hasDerivAt
    have hdiv_fn : (fun s ↦ ∑ j : Fin 3,
          partialScalar3 j (fun Y ↦ deriv (fun u ↦ qR Y u j) s) X) =
        fun s ↦ -(ρR * cv * deriv (deriv (fun u ↦ θ X u)) s) := by
      ext s; have h1 := hdiv_d1 s; rw [divVec3_apply] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext Y; exact (jp_deriv_vec3_apply (hq_diff_s Y s) j).symm
    have hsum_eq : (∑ j : Fin 3,
          deriv (fun s ↦ partialScalar3 j (fun Y ↦ deriv (fun u ↦ qR Y u j) s) X) t) =
        deriv (fun s ↦ ∑ j : Fin 3,
          partialScalar3 j (fun Y ↦ deriv (fun u ↦ qR Y u j) s) X) t := by
      symm; convert hsum_d.deriv using 2; ext s; simp
    rw [hsum_eq, hdiv_fn, (hθX_d2.hasDerivAt.const_mul (ρR * cv)).fun_neg.deriv]
  have hq0_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ qR Y t j) X := fun j ↦
    (((hqj_c3 j).comp (contDiff_id.prodMk contDiff_const)).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ 3)).differentiable (by decide) |>.differentiableAt
  have hq1_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun Y ↦ deriv (fun s ↦ qR Y s) t j) X := fun j ↦ by
    rw [show (fun Y ↦ deriv (fun s ↦ qR Y s) t j) = fun Y ↦ deriv (fun s ↦ qR Y s j) t from
      funext fun Y ↦ jp_deriv_vec3_apply (hq_diff_s Y t) j]
    exact (((hqjt_c2 j).comp (contDiff_id.prodMk contDiff_const)).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by decide) |>.differentiableAt
  have hq2_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun Y ↦ deriv (deriv (fun s ↦ qR Y s)) t j) X := fun j ↦ by
    have hfn : (fun Y ↦ deriv (deriv (fun s ↦ qR Y s)) t j) =
        fun Y ↦ fderiv ℝ (fun p : Vec3 × ℝ ↦ deriv (fun u ↦ qR p.1 u j) p.2) (Y, t) (0, 1) := by
      ext Y; rw [jp_deriv_vec3_apply (hq_diff2_s Y t) j]
      have hd := deriv_eq_fderiv_time (f := fun p1 p2 ↦ deriv (fun u ↦ qR p1 u j) p2)
        ((hqjt_c2 j).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) Y t
      convert hd using 2; ext s; exact jp_deriv_vec3_apply (hq_diff_s Y s) j
    rw [hfn]
    exact (((hqjt_c2 j).fderiv_right (m := 1) (by decide)).clm_apply
      (contDiff_const (c := ((0 : Vec3), (1 : ℝ)))) |>.comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by decide) |>.differentiableAt
  have hdiv_eq := congrArg (fun F : Vec3 → Vec3 ↦ divVec3 F X)
    (funext fun Y ↦ isIsotropicBurgersConductor_iff.mp (hburg Y))
  have hθ_gdiff : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ θ Z t) Y j) X := by
    intro j; simp only [gradScalar3_apply]
    exact differentiableAt_partial_space_slice (g := θ) (hθ.of_le (by decide)) j X t
  have hθt_gdiff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) Y j) X := by
    intro j; simp only [gradScalar3_apply]
    exact differentiableAt_partial_space_slice (g := fun Z s ↦ deriv (fun u ↦ θ Z u) s)
      (contDiff_deriv_time hθ) j X t
  rw [divVec3_linear_comb hq2_diff hq1_diff hq0_diff,
    divVec3_sub_smul hθ_gdiff hθt_gdiff,
    ← laplacianScalar3_def, ← laplacianScalar3_def, hdiv_d2, hdiv_d1 t, hdiv_q_eq t] at hdiv_eq
  have hmul := congrArg ((ρR * cv)⁻¹ * ·) hdiv_eq
  field_simp [hρcv] at hmul ⊢
  rw [mul_div_cancel_left₀ _ hρcv] at hmul
  have hneg_num : (-(μ * laplacianScalar3 (fun Z ↦ θ Z t) X) -
      τ * ν * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X) / (ρR * cv) =
    -((μ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        τ * ν * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X) / (ρR * cv)) := by ring
  rw [hneg_num] at hmul
  linarith

/-- **Separation of variables for the Joseph--Preziosi equation** (`\eqref{T}`): for
$\theta(\mathbf{X}, t) = T(t) Y(\mathbf{X})$ with $-\nabla_{\mathrm{R}}^2 Y(\mathbf{X}) =
\Lambda Y(\mathbf{X})$ and $Y(\mathbf{X}) \neq 0$, the Joseph--Preziosi PDE reduces to the
third-order ODE $\lambda \dddot{T} + \tau \ddot{T} + \dot{T} = -\tilde{\Lambda}
(\mu T + \tau \nu \dot{T})$ with $\tilde{\Lambda} = \Lambda / (\rho_{\mathrm{R}} c_v)$. -/
theorem joseph_preziosi_separation_of_variables
    {T : ℝ → ℝ} {Y_sp : Vec3 → ℝ} {lam τ μ ν ρR cv Λ : ℝ} {X : Vec3} {t : ℝ}
    (hY0 : Y_sp X ≠ 0)
    (hT1 : ∀ s, DifferentiableAt ℝ T s)
    (hT2 : ∀ s, DifferentiableAt ℝ (deriv T) s)
    (hT3 : DifferentiableAt ℝ (deriv (deriv T)) t)
    (hY1 : ∀ Z, DifferentiableAt ℝ Y_sp Z)
    (hY2 : ∀ j : Fin 3, DifferentiableAt ℝ (partialScalar3 j Y_sp) X)
    (heig : -laplacianScalar3 Y_sp X = Λ * Y_sp X) :
    let θ := fun Z s ↦ T s * Y_sp Z;
    let Λ_tilde := Λ / (ρR * cv);
    (lam * deriv (deriv (deriv (fun s ↦ θ X s))) t +
        τ * deriv (deriv (fun s ↦ θ X s)) t +
        deriv (fun s ↦ θ X s) t =
      (ρR * cv)⁻¹ *
        (μ * laplacianScalar3 (fun Z ↦ θ Z t) X +
          τ * ν * laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X)) ↔
      lam * deriv (deriv (deriv T)) t + τ * deriv (deriv T) t + deriv T t =
        -Λ_tilde * (μ * T t + τ * ν * deriv T t) := by
  intro θ Λ_tilde
  have hd1 : ∀ s, deriv (fun u ↦ θ X u) s = deriv T s * Y_sp X := fun s ↦
    ((hT1 s).hasDerivAt.mul_const (Y_sp X)).deriv
  have hd2 : ∀ s, deriv (deriv (fun u ↦ θ X u)) s = deriv (deriv T) s * Y_sp X := fun s ↦ by
    rw [funext hd1]; exact ((hT2 s).hasDerivAt.mul_const (Y_sp X)).deriv
  have hd3 : deriv (deriv (deriv (fun u ↦ θ X u))) t = deriv (deriv (deriv T)) t * Y_sp X := by
    rw [funext hd2]; exact (hT3.hasDerivAt.mul_const (Y_sp X)).deriv
  have hlap_const : ∀ c : ℝ,
      laplacianScalar3 (fun Z ↦ c * Y_sp Z) X = c * laplacianScalar3 Y_sp X := by
    intro c; simp only [laplacianScalar3_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : partialScalar3 j (fun Z ↦ c * Y_sp Z) = fun Z ↦ c * partialScalar3 j Y_sp Z := by
      ext Z; rw [partialScalar3_def, fderiv_const_mul (hY1 Z), smul_apply, smul_eq_mul,
        ← partialScalar3_def]
    rw [hinner, partialScalar3_smul j c (hY2 j)]
  have hlap1 : laplacianScalar3 (fun Z ↦ deriv (fun s ↦ θ Z s) t) X =
      deriv T t * laplacianScalar3 Y_sp X := by
    have hfn : (fun Z ↦ deriv (fun s ↦ θ Z s) t) = fun Z ↦ deriv T t * Y_sp Z :=
      funext fun Z ↦ ((hT1 t).hasDerivAt.mul_const (Y_sp Z)).deriv
    rw [hfn, hlap_const]
  have hlapY : laplacianScalar3 Y_sp X = -(Λ * Y_sp X) := by linarith
  rw [hd3, hd2 t, hd1 t, hlap_const (T t), hlap1, hlapY]
  have hlhs_fac :
      lam * (deriv (deriv (deriv T)) t * Y_sp X) +
        τ * (deriv (deriv T) t * Y_sp X) + deriv T t * Y_sp X =
      (lam * deriv (deriv (deriv T)) t + τ * deriv (deriv T) t + deriv T t) * Y_sp X := by ring
  have hrhs_fac :
      (ρR * cv)⁻¹ *
        (μ * (T t * -(Λ * Y_sp X)) + τ * ν * (deriv T t * -(Λ * Y_sp X))) =
      (-Λ_tilde * (μ * T t + τ * ν * deriv T t)) * Y_sp X := by dsimp only [Λ_tilde]; ring
  rw [hlhs_fac, hrhs_fac]
  exact ⟨fun h ↦ mul_right_cancel₀ hY0 h, fun h ↦ congrArg (· * Y_sp X) h⟩

/-! ### Exponential Mode Dispersion, Routh--Hurwitz Stability, and Case Analysis -/

/-- **Exponential mode dispersion relation** (`\eqref{wpo}`): substituting $T(t) = e^{w t}$
($w \in \mathbb{C}$) into the separated Joseph--Preziosi ODE yields the cubic dispersion equation
$\lambda w^3 + \tau w^2 + (1 + \tilde{\Lambda} \tau \nu) w + \tilde{\Lambda} \mu = 0$. -/
theorem joseph_preziosi_exp_mode_iff
    {lam τ μ ν Λ_tilde : ℝ} (w : ℂ) (t : ℝ) :
    let T : ℝ → ℂ := fun s ↦ Complex.exp (w * (s : ℂ));
    ((lam : ℂ) * deriv (deriv (deriv T)) t +
        (τ : ℂ) * deriv (deriv T) t + deriv T t =
      -(Λ_tilde : ℂ) * ((μ : ℂ) * T t + ((τ * ν : ℝ) : ℂ) * deriv T t)) ↔
      (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
        ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ) = 0 := by
  intro T
  have hlin : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w s := fun s ↦ by
    simpa using ((hasDerivAt_id s).ofReal_comp).const_mul w
  have hd1 : ∀ s : ℝ, deriv T s = w * T s := fun s ↦ by
    simpa [T, mul_comm] using (hlin s).cexp.deriv
  have hd2 : ∀ s : ℝ, deriv (deriv T) s = w ^ 2 * T s := fun s ↦ by
    rw [funext hd1]
    have hval : deriv (fun u : ℝ ↦ w * T u) s = w * (T s * w) := ((hlin s).cexp.const_mul w).deriv
    rw [hval]; ring
  have hd3 : deriv (deriv (deriv T)) t = w ^ 3 * T t := by
    rw [funext hd2]
    have hval : deriv (fun u : ℝ ↦ w ^ 2 * T u) t = w ^ 2 * (T t * w) :=
      ((hlin t).cexp.const_mul (w ^ 2)).deriv
    rw [hval]; ring
  rw [hd3, hd2 t, hd1 t]
  have hdiff :
      ((lam : ℂ) * (w ^ 3 * T t) + (τ : ℂ) * (w ^ 2 * T t) + w * T t) -
        (-(Λ_tilde : ℂ) * ((μ : ℂ) * T t + ((τ * ν : ℝ) : ℂ) * (w * T t))) =
      ((lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
        ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ)) * T t := by
    push_cast; ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (Complex.exp_ne_zero _), fun h ↦ Or.inl h⟩

/-- **Routh--Hurwitz stability characterization for the Joseph--Preziosi cubic** (`\eqref{RHu}`
and sign-repaired `\eqref{RHu1}`): when $\lambda \neq 0$, every complex root $w$ of
$\lambda w^3 + \tau w^2 + (1 + \tilde{\Lambda} \tau \nu) w + \tilde{\Lambda} \mu = 0$ satisfies
$\mathrm{Re}(w) < 0$ if and only if either
* $\lambda > 0$, $\tau > 0$, $1 + \tilde{\Lambda} \tau \nu > 0$, $\tilde{\Lambda} \mu > 0$, and
  $\tau + \tilde{\Lambda}(\tau^2 \nu - \lambda \mu) > 0$ (`\eqref{RHu}`), or
* $\lambda < 0$, $\tau < 0$, $1 + \tilde{\Lambda} \tau \nu < 0$, $\tilde{\Lambda} \mu < 0$, and
  $\tau + \tilde{\Lambda}(\tau^2 \nu - \lambda \mu) > 0$ (repaired `\eqref{RHu1}`). -/
theorem joseph_preziosi_routh_hurwitz_iff
    {lam τ μ ν Λ_tilde : ℝ} (hlam : lam ≠ 0) :
    (∀ w : ℂ,
      (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
        ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ) = 0 → w.re < 0) ↔
      (0 < lam ∧ 0 < τ ∧ 0 < 1 + Λ_tilde * τ * ν ∧ 0 < Λ_tilde * μ ∧
        0 < τ + Λ_tilde * (τ ^ 2 * ν - lam * μ)) ∨
      (lam < 0 ∧ τ < 0 ∧ 1 + Λ_tilde * τ * ν < 0 ∧ Λ_tilde * μ < 0 ∧
        0 < τ + Λ_tilde * (τ ^ 2 * ν - lam * μ)) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  let a1 : ℝ := τ / lam
  let a2 : ℝ := (1 + Λ_tilde * τ * ν) / lam
  let a3 : ℝ := (Λ_tilde * μ) / lam
  have hmonic :
      (∀ w : ℂ,
        (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
          ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ) = 0 → w.re < 0) ↔
      (∀ w : ℂ, w ^ 3 + (a1 : ℂ) * w ^ 2 + (a2 : ℂ) * w + (a3 : ℂ) = 0 → w.re < 0) := by
    refine forall_congr' fun w ↦ imp_congr_left ?_
    have hmul :
        (lam : ℂ) * (w ^ 3 + (a1 : ℂ) * w ^ 2 + (a2 : ℂ) * w + (a3 : ℂ)) =
          (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
            ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ) := by
      dsimp only [a1, a2, a3]; push_cast; field_simp [hlamC]
    rw [← hmul, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left hlamC, fun h ↦ Or.inr h⟩
  rw [hmonic, Polynomial.forall_re_neg_of_cubic_iff a1 a2 a3]
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hpos_false : ¬ (0 < lam ∧ 0 < τ ∧ 0 < 1 + Λ_tilde * τ * ν ∧ 0 < Λ_tilde * μ ∧
        0 < τ + Λ_tilde * (τ ^ 2 * ν - lam * μ)) := fun h ↦ not_lt_of_gt hneg h.1
    simp only [hpos_false, false_or, hneg, true_and]
    have h4 : a3 < a1 * a2 ↔ 0 < τ + Λ_tilde * (τ ^ 2 * ν - lam * μ) := by
      dsimp only [a1, a2, a3]; rw [← sub_pos]
      have hid : τ / lam * ((1 + Λ_tilde * τ * ν) / lam) - Λ_tilde * μ / lam =
          (τ + Λ_tilde * (τ ^ 2 * ν - lam * μ)) / lam ^ 2 := by field_simp [hlam]; ring
      rw [hid, div_pos_iff_of_pos_right (sq_pos_of_neg hneg)]
    rw [jp_div_pos_iff_neg_right hneg, jp_div_pos_iff_neg_right hneg,
      jp_div_pos_iff_neg_right hneg, h4]
  · exact absurd rfl hlam
  · have hneg_false : ¬ (lam < 0 ∧ τ < 0 ∧ 1 + Λ_tilde * τ * ν < 0 ∧ Λ_tilde * μ < 0 ∧
        0 < τ + Λ_tilde * (τ ^ 2 * ν - lam * μ)) := fun h ↦ not_lt_of_gt hpos h.1
    simp only [hneg_false, or_false, hpos, true_and]
    have h4 : a3 < a1 * a2 ↔ 0 < τ + Λ_tilde * (τ ^ 2 * ν - lam * μ) := by
      dsimp only [a1, a2, a3]; rw [← sub_pos]
      have hid : τ / lam * ((1 + Λ_tilde * τ * ν) / lam) - Λ_tilde * μ / lam =
          (τ + Λ_tilde * (τ ^ 2 * ν - lam * μ)) / lam ^ 2 := by field_simp [hlam]; ring
      rw [hid, div_pos_iff_of_pos_right (sq_pos_of_pos hpos)]
    rw [div_pos_iff_of_pos_right hpos, div_pos_iff_of_pos_right hpos,
      div_pos_iff_of_pos_right hpos, h4]

/-- **Counterexamples in both directions to the sign in `\eqref{RHu1}` (`main.tex:1397`)**:
1. With $(\lambda, \tau, \mu, \nu, \tilde{\Lambda}) = (-1, -6, -6, 2, 1)$, all roots have
   $\mathrm{Re}(w) < 0$, yet $\tau + \tilde{\Lambda}(\tau^2 \nu - \lambda \mu) = 60 > 0$.
2. With $(\lambda, \tau, \mu, \nu, \tilde{\Lambda}) = (-1, -2, -5, 1, 1)$, all five printed
   inequalities of `\eqref{RHu1}` hold, yet $-w^3 - 2 w^2 - w - 5 = 0$ has a root with
   $\mathrm{Re}(w) \ge 0$. -/
theorem joseph_preziosi_rhu1_sign_counterexample :
    (∃ lam τ μ ν Λ_tilde : ℝ,
      lam < 0 ∧ τ < 0 ∧ 1 + Λ_tilde * τ * ν < 0 ∧ Λ_tilde * μ < 0 ∧
      ¬ (τ + Λ_tilde * (τ ^ 2 * ν - lam * μ) < 0) ∧
      ∀ w : ℂ,
        (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
          ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ) = 0 → w.re < 0) ∧
    (∃ lam τ μ ν Λ_tilde : ℝ,
      lam < 0 ∧ τ < 0 ∧ 1 + Λ_tilde * τ * ν < 0 ∧ Λ_tilde * μ < 0 ∧
      τ + Λ_tilde * (τ ^ 2 * ν - lam * μ) < 0 ∧
      ∃ w : ℂ,
        (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
          ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ) = 0 ∧ 0 ≤ w.re) := by
  refine ⟨⟨-1, -6, -6, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩,
    ⟨-1, -2, -5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩⟩
  · rw [joseph_preziosi_routh_hurwitz_iff (by norm_num)]; right; norm_num
  · by_contra hall; push Not at hall
    have hrh := (joseph_preziosi_routh_hurwitz_iff (lam := -1) (τ := -2) (μ := -5)
      (ν := 1) (Λ_tilde := 1) (by norm_num)).mp hall
    norm_num at hrh

/-- **Dynamic instability of Burgers Case (i)** (`main.tex:1401-1405`): under Case (i) of
Proposition 5.4 ($\tau \nu = 0$, $\lambda < 0$), the cubic
$\lambda w^3 + \tau w^2 + w + \tilde{\Lambda} \mu = 0$ has leading coefficient $\lambda < 0$ and
linear coefficient $1 > 0$, so it always has an unstable root with $\mathrm{Re}(w) \ge 0$. -/
theorem burgers_case_i_dynamically_unstable
    {lam τ μ ν Λ_tilde : ℝ}
    (hτν : τ * ν = 0) (hlam : lam < 0) :
    ∃ w : ℂ,
      (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
        ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w + ((Λ_tilde * μ : ℝ) : ℂ) = 0 ∧ 0 ≤ w.re := by
  by_contra hall; push Not at hall
  have hrh := (joseph_preziosi_routh_hurwitz_iff (ne_of_lt hlam)).mp hall
  have hlin : 1 + Λ_tilde * τ * ν = 1 := by
    have : Λ_tilde * τ * ν = Λ_tilde * (τ * ν) := by ring
    rw [this, hτν, mul_zero, add_zero]
  rcases hrh with hpos | ⟨_, _, hneg, _, _⟩
  · linarith [hpos.1]
  · linarith

/-- **Spectral structure of Burgers Case (ii)** (`main.tex:1407-1412`): when $\mu = 0$,
$w = 0$ is always a dispersion root, and the remaining two roots satisfy the quadratic
$\lambda w^2 + \tau w + (1 + \tilde{\Lambda} \tau \nu) = 0$, whose roots both have
$\mathrm{Re}(w) < 0$ if and only if either $\lambda > 0, \tau > 0, 1 + \tilde{\Lambda} \tau
\nu > 0$ or $\lambda < 0, \tau < 0, 1 + \tilde{\Lambda} \tau \nu < 0$ (`\eqref{Bur_strange}`). -/
theorem burgers_case_ii_zero_root_and_hurwitz
    {lam τ ν Λ_tilde : ℝ} (hlam : lam ≠ 0) :
    ((lam : ℂ) * (0 : ℂ) ^ 3 + (τ : ℂ) * (0 : ℂ) ^ 2 +
      ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * (0 : ℂ) + ((Λ_tilde * 0 : ℝ) : ℂ) = 0) ∧
    ((∀ w : ℂ,
      (lam : ℂ) * w ^ 2 + (τ : ℂ) * w + ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) = 0 → w.re < 0) ↔
      (0 < lam ∧ 0 < τ ∧ 0 < 1 + Λ_tilde * τ * ν) ∨
      (lam < 0 ∧ τ < 0 ∧ 1 + Λ_tilde * τ * ν < 0)) := by
  refine ⟨by simp, ?_⟩
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  let p : ℝ := τ / lam
  let q : ℝ := (1 + Λ_tilde * τ * ν) / lam
  have hmonic :
      (∀ w : ℂ,
        (lam : ℂ) * w ^ 2 + (τ : ℂ) * w + ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) = 0 → w.re < 0) ↔
      (∀ w : ℂ, w ^ 2 + (p : ℂ) * w + (q : ℂ) = 0 → w.re < 0) := by
    refine forall_congr' fun w ↦ imp_congr_left ?_
    have hmul :
        (lam : ℂ) * (w ^ 2 + (p : ℂ) * w + (q : ℂ)) =
          (lam : ℂ) * w ^ 2 + (τ : ℂ) * w + ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) := by
      dsimp only [p, q]; push_cast; field_simp [hlamC]
    rw [← hmul, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left hlamC, fun h ↦ Or.inr h⟩
  rw [hmonic, ODE.forall_re_neg_of_quadratic_iff p q]
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hpos_false : ¬ (0 < lam ∧ 0 < τ ∧ 0 < 1 + Λ_tilde * τ * ν) :=
      fun h ↦ not_lt_of_gt hneg h.1
    simp only [hpos_false, false_or, hneg, true_and]
    rw [jp_div_pos_iff_neg_right hneg, jp_div_pos_iff_neg_right hneg]
  · exact absurd rfl hlam
  · have hneg_false : ¬ (lam < 0 ∧ τ < 0 ∧ 1 + Λ_tilde * τ * ν < 0) :=
      fun h ↦ not_lt_of_gt hpos h.1
    simp only [hneg_false, or_false, hpos, true_and]
    rw [div_pos_iff_of_pos_right hpos, div_pos_iff_of_pos_right hpos]

/-- **Domain-dependent threshold of the negative Case (ii) branch** (`\eqref{Bur_strange}`,
`main.tex:1412-1416`): for $\tau < 0$, $\nu > 0$, $\rho_{\mathrm{R}} c_v > 0$, and an ascending
eigenvalue sequence $\Lambda_0 \le \Lambda_n$, the condition $1 - \tilde{\Lambda}_n |\tau| \nu < 0$
holds for all $n \in \mathbb{N}$ if and only if $\Lambda_0 > 0$ and
$\nu > \frac{\rho_{\mathrm{R}} c_v}{\Lambda_0 |\tau|}$. -/
theorem burgers_case_ii_neg_branch_iff_first_eigenvalue
    {τ ν ρR cv : ℝ} {Λ : ℕ → ℝ}
    (hτ : τ < 0) (hν : 0 < ν) (hρcv : 0 < ρR * cv)
    (hasc : ∀ n : ℕ, Λ 0 ≤ Λ n) :
    (∀ n : ℕ, 1 + (Λ n / (ρR * cv)) * τ * ν < 0) ↔
      0 < Λ 0 ∧ ρR * cv / (Λ 0 * (-τ)) < ν := by
  have hτ_pos : 0 < -τ := neg_pos.mpr hτ
  have hρcv0 : ρR * cv ≠ 0 := ne_of_gt hρcv
  have hmul_id : ∀ n : ℕ,
      ρR * cv * (1 + (Λ n / (ρR * cv)) * τ * ν) = ρR * cv - ν * (Λ n * (-τ)) := by
    intro n
    have hc : ρR * cv * (Λ n / (ρR * cv)) = Λ n := mul_div_cancel₀ (Λ n) hρcv0
    calc ρR * cv * (1 + (Λ n / (ρR * cv)) * τ * ν)
        = ρR * cv + (ρR * cv * (Λ n / (ρR * cv))) * τ * ν := by ring
      _ = ρR * cv + Λ n * τ * ν := by rw [hc]
      _ = ρR * cv - ν * (Λ n * (-τ)) := by ring
  constructor
  · intro hall
    have h0 := hall 0
    have hΛ0_pos : 0 < Λ 0 := by
      by_contra hle; push Not at hle
      have h1 : Λ 0 / (ρR * cv) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hρcv)
      have h2 : 0 ≤ (Λ 0 / (ρR * cv)) * τ := mul_nonneg_of_nonpos_of_nonpos h1 (le_of_lt hτ)
      have h3 : 0 ≤ (Λ 0 / (ρR * cv)) * τ * ν := mul_nonneg h2 (le_of_lt hν)
      linarith
    refine ⟨hΛ0_pos, ?_⟩
    rw [div_lt_iff₀ (mul_pos hΛ0_pos hτ_pos)]
    have hmul := mul_lt_mul_of_pos_left h0 hρcv
    rw [hmul_id 0, mul_zero] at hmul; linarith
  · rintro ⟨hΛ0_pos, hν_gt⟩ n
    have hbase : ρR * cv < ν * (Λ 0 * (-τ)) := (div_lt_iff₀ (mul_pos hΛ0_pos hτ_pos)).mp hν_gt
    have hmono : ν * (Λ 0 * (-τ)) ≤ ν * (Λ n * (-τ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hasc n) (le_of_lt hτ_pos))
        (le_of_lt hν)
    have hneg : ρR * cv * (1 + (Λ n / (ρR * cv)) * τ * ν) < 0 := by rw [hmul_id n]; linarith
    exact (mul_neg_iff.mp hneg).elim (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ absurd h (not_lt_of_gt hρcv))

/-- **Rejection of the negative-$\lambda$ branch in Burgers Case (iii)** (`main.tex:1419-1421`):
under Case (iii) ($\mu > 0$, $\nu \tau^2 \ge \lambda \mu$) with $\lambda < 0$, $\rho_{\mathrm{R}}
c_v > 0$, and an unbounded sequence of eigenvalues $\Lambda_n$:
1. For any positive eigenvalue $\Lambda_n > 0$, $\tilde{\Lambda}_n \mu > 0$, immediately violating
   $\tilde{\Lambda}_n \mu < 0$ in `joseph_preziosi_routh_hurwitz_iff`;
2. Moreover, when $\nu \ge 0$, $\tau^2 \nu - \lambda \mu > 0$, so for unbounded $\Lambda_n$,
   $\tau + \tilde{\Lambda}_n(\tau^2 \nu - \lambda \mu)$ eventually becomes strictly positive. -/
theorem burgers_case_iii_neg_branch_fails_unbounded_spectrum
    {lam τ μ ν ρR cv : ℝ} {Λ : ℕ → ℝ}
    (hμ : 0 < μ) (hlam : lam < 0) (hρcv : 0 < ρR * cv) (hunb : ∀ B : ℝ, ∃ n : ℕ, B < Λ n) :
    (∃ n : ℕ, 0 < Λ n ∧
      ∃ w : ℂ,
        (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
          ((1 + (Λ n / (ρR * cv)) * τ * ν : ℝ) : ℂ) * w +
          (((Λ n / (ρR * cv)) * μ : ℝ) : ℂ) = 0 ∧ 0 ≤ w.re) ∧
    (0 ≤ ν → ∃ n : ℕ, 0 < τ + (Λ n / (ρR * cv)) * (τ ^ 2 * ν - lam * μ)) := by
  refine ⟨?_, fun hν ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hunb 0
    refine ⟨n, hn, ?_⟩
    by_contra hall; push Not at hall
    have hrh := (joseph_preziosi_routh_hurwitz_iff (ne_of_lt hlam)).mp hall
    have hΛμ_pos : 0 < (Λ n / (ρR * cv)) * μ := mul_pos (div_pos hn hρcv) hμ
    rcases hrh with hpos | ⟨_, _, _, hneg, _⟩
    · linarith [hpos.1]
    · linarith
  · have hc_pos : 0 < τ ^ 2 * ν - lam * μ := by
      have h1 : 0 ≤ τ ^ 2 * ν := mul_nonneg (sq_nonneg τ) hν
      have h2 : 0 < -(lam * μ) := neg_pos.mpr (mul_neg_of_neg_of_pos hlam hμ)
      linarith
    obtain ⟨n, hn⟩ := hunb (((|τ| + 1) * (ρR * cv)) / (τ ^ 2 * ν - lam * μ))
    refine ⟨n, ?_⟩
    have hmul : ((|τ| + 1) * (ρR * cv)) < Λ n * (τ ^ 2 * ν - lam * μ) :=
      (div_lt_iff₀ hc_pos).mp hn
    have hdiv : |τ| + 1 < (Λ n / (ρR * cv)) * (τ ^ 2 * ν - lam * μ) := by
      have h1 : |τ| + 1 < (Λ n * (τ ^ 2 * ν - lam * μ)) / (ρR * cv) :=
        (lt_div_iff₀ hρcv).mpr hmul
      have h2 : (Λ n * (τ ^ 2 * ν - lam * μ)) / (ρR * cv) =
          (Λ n / (ρR * cv)) * (τ ^ 2 * ν - lam * μ) := by ring
      rwa [h2] at h1
    linarith [neg_abs_le τ]

/-- **Joint thermodynamic and dynamic consistency of Burgers heat conductors**
(`main.tex:1423-1426`): for $\lambda \neq 0$, a Burgers conductor satisfies Proposition 5.4
(thermodynamic consistency) together with dynamic stability of all nonzero exponential modes for
all $\tilde{\Lambda} > 0$ (excluding the boundary-dependent negative branch `\eqref{Bur_strange}`)
if and only if $\mu \ge 0$, $\nu > 0$, $\lambda > 0$, $\tau > 0$, and
$\nu \tau^2 \ge \lambda \mu$. -/
theorem burgers_thermodynamic_and_dynamic_consistency_iff
    {lam τ μ ν : ℝ} (hlam : lam ≠ 0) :
    (((τ * ν = 0 ∧ 0 < μ ∧ lam < 0) ∨
        (ν * τ ≠ 0 ∧ μ = 0 ∧ 0 < ν) ∨
        (ν * τ ≠ 0 ∧ 0 < μ ∧ lam * μ ≤ ν * τ ^ 2)) ∧
      (∀ Λ_tilde : ℝ, 0 < Λ_tilde →
        (μ = 0 → ∀ w : ℂ,
          (lam : ℂ) * w ^ 2 + (τ : ℂ) * w +
            ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) = 0 → w.re < 0) ∧
        (0 < μ → ∀ w : ℂ,
          (lam : ℂ) * w ^ 3 + (τ : ℂ) * w ^ 2 +
            ((1 + Λ_tilde * τ * ν : ℝ) : ℂ) * w +
            ((Λ_tilde * μ : ℝ) : ℂ) = 0 → w.re < 0))) ↔
      0 ≤ μ ∧ 0 < ν ∧ 0 < lam ∧ 0 < τ ∧ lam * μ ≤ ν * τ ^ 2 := by
  constructor
  · rintro ⟨hprop, hdyn⟩
    rcases hprop with ⟨hτν, hμ_pos, hlam_neg⟩ | ⟨_, hμ0, hν_pos⟩ | ⟨_, hμ_pos, hineq⟩
    · exfalso
      obtain ⟨w, hw0, hwre⟩ := burgers_case_i_dynamically_unstable (Λ_tilde := 1) hτν hlam_neg
      exact absurd ((hdyn 1 one_pos).2 hμ_pos w hw0) (not_lt_of_ge hwre)
    · let Λ_tilde : ℝ := (2 * (|τ| * ν + 1))⁻¹
      have hden_pos : 0 < 2 * (|τ| * ν + 1) := by positivity
      have hΛ_pos : 0 < Λ_tilde := inv_pos.mpr hden_pos
      have hstab := (burgers_case_ii_zero_root_and_hurwitz hlam).2.mp ((hdyn Λ_tilde hΛ_pos).1 hμ0)
      have hlin_pos : 0 < 1 + Λ_tilde * τ * ν := by
        have hbd : Λ_tilde * (|τ| * ν) ≤ 1 / 2 := by
          dsimp only [Λ_tilde]
          rw [inv_mul_eq_div, div_le_div_iff₀ hden_pos (by norm_num)]
          nlinarith
        have hneg_bd : -(Λ_tilde * (|τ| * ν)) ≤ Λ_tilde * τ * ν := by
          have h1 : -|τ| ≤ τ := neg_abs_le τ
          have h2 : 0 ≤ Λ_tilde * ν := mul_nonneg (le_of_lt hΛ_pos) (le_of_lt hν_pos)
          nlinarith
        linarith
      rcases hstab with ⟨hlam_pos, hτ_pos, _⟩ | ⟨_, _, hneg⟩
      · refine ⟨by linarith, hν_pos, hlam_pos, hτ_pos, ?_⟩
        rw [hμ0, mul_zero]; exact mul_nonneg (le_of_lt hν_pos) (sq_nonneg τ)
      · linarith
    · have hrh := (joseph_preziosi_routh_hurwitz_iff hlam).mp ((hdyn 1 one_pos).2 hμ_pos)
      rcases hrh with ⟨hlam_pos, hτ_pos, _⟩ | ⟨_, _, _, hneg, _⟩
      · have hν_pos : 0 < ν :=
          pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hlam_pos hμ_pos) hineq)
            (le_of_lt (sq_pos_of_pos hτ_pos))
        exact ⟨le_of_lt hμ_pos, hν_pos, hlam_pos, hτ_pos, hineq⟩
      · linarith
  · rintro ⟨hμ_nn, hν_pos, hlam_pos, hτ_pos, hineq⟩
    have hντ : ν * τ ≠ 0 := mul_ne_zero (ne_of_gt hν_pos) (ne_of_gt hτ_pos)
    refine ⟨?_, fun Λ_tilde hΛ ↦ ⟨fun _ ↦ ?_, fun hμ_pos ↦ ?_⟩⟩
    · rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
      · right; left; exact ⟨hντ, hμ0.symm, hν_pos⟩
      · right; right; exact ⟨hντ, hμ_pos, hineq⟩
    · rw [(burgers_case_ii_zero_root_and_hurwitz hlam).2]; left
      exact ⟨hlam_pos, hτ_pos, by nlinarith [mul_pos hΛ (mul_pos hτ_pos hν_pos)]⟩
    · rw [joseph_preziosi_routh_hurwitz_iff hlam]; left
      refine ⟨hlam_pos, hτ_pos, by nlinarith [mul_pos hΛ (mul_pos hτ_pos hν_pos)],
        mul_pos hΛ hμ_pos, ?_⟩
      have hdiff : 0 ≤ τ ^ 2 * ν - lam * μ := by linarith
      nlinarith

end Papers.arxiv_2312_09892
