module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18308.SymplecticRep

import PaperLib.Analysis.PDE.LinearizedConvection
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Fourier.Decay

/-!
# Complex Moving-Frame Expansion and Fourier Symbol of the $(1,2)$-Symplectic Representation

Complements `SymplecticRep` (`arXiv:2311.18308v1`, Section 1, lines 130–165) under standard Lean
axioms by proving:
1. The $L^1$–Fourier equivalence between physical-space divergence-freeness
   $\nabla \cdot u = 0$ and vanishing of the Fourier divergence symbol
   $\sum_{j=0}^2 \xi_j \hat{u}_j(\xi) = 0$.
2. The complexified moving-frame decomposition
   $\hat{u}(\xi) = \hat{\varphi}(\xi) (A \times \xi) + \hat{\psi}(\xi) ((A \times \xi) \times \xi)$
   for arbitrary complex Fourier amplitudes $\hat{u}(\xi) \in \mathbb{C}^3$ satisfying the
   divergence-free symbol condition $\sum_{j=0}^2 \xi_j \hat{u}_j(\xi) = 0$ off the polar axis
   $A \times \xi \neq 0$, together with uniqueness of $(\hat{\varphi}(\xi), \hat{\psi}(\xi))$.
3. The exact Fourier-transform symbol identities linking physical-space `symplecticOp1 A φ` and
   `symplecticOp2 A ψ` to the Fourier moving frame $\{A \times \xi, (A \times \xi) \times \xi\}$:
   $\mathcal{F}(\{A \times \nabla\}\varphi)(\xi) = 2\pi i \hat{\varphi}(\xi) (A \times \xi)$ and
   $\mathcal{F}(\{(A \times \nabla) \times \nabla\}\psi)(\xi) = -4\pi^2 \hat{\psi}(\xi)
   ((A \times \xi) \times \xi)$.
4. An explicit smooth integrable Gaussian counterexample `polarCounterexampleVel` showing that
   globally integrable single-axis $(1,2)$-symplectic potentials $(A, \varphi, \psi)$ cannot
   represent every divergence-free $C^\infty \cap W^{1,1}(\mathbb{R}^3)$ velocity field.

## Main declarations

* `Papers.arxiv_2311_18308.vec3ToComplex`: canonical embedding $\mathbb{R}^3 \to \mathbb{C}^3$.
* `Papers.arxiv_2311_18308.spatialDiv_eq_zero_iff_fourierDivFreeSymbol_eq_zero`:
  Fourier-inversion equivalence between $\nabla \cdot u = 0$ and vanishing Fourier divergence
  symbol for $u \in C^1 \cap W^{1,1}(\mathbb{R}^3)$.
* `Papers.arxiv_2311_18308.movingFrame_expansion_complex_of_cross_ne_zero`,
  `Papers.arxiv_2311_18308.movingFrame_complex_coeff_unique`:
  existence, explicit formula, and uniqueness of $(\hat{\varphi}(\xi), \hat{\psi}(\xi)) \in
  \mathbb{C}^2$ for any divergence-free Fourier amplitude $\hat{u}(\xi) \in \mathbb{C}^3$ when
  $A \times \xi \neq 0$ and $\xi \neq 0$.
* `Papers.arxiv_2311_18308.fourierIntegral_symplecticOp1_eq`,
  `Papers.arxiv_2311_18308.fourierIntegral_symplecticOp2_eq`,
  `Papers.arxiv_2311_18308.fourierIntegral_symplecticRep12_eq`:
  Fourier-transform bridge between the Fourier moving frame and physical-space
  $(1,2)$-symplectic representation.
* `Papers.arxiv_2311_18308.gaussianPotential3D`,
  `Papers.arxiv_2311_18308.polarCounterexampleVel`,
  `Papers.arxiv_2311_18308.fourierIntegral_gaussianPotential3D`,
  `Papers.arxiv_2311_18308.fourierIntegral_polarCounterexampleVel_ne_zero`,
  `Papers.arxiv_2311_18308.not_exists_integrable_symplecticRep12_gaussian`:
  $L^1$-Fourier polar-axis obstruction for single-axis integrable $(1,2)$-symplectic potentials.

## Source correspondence

* Section 1 (`main.tex`, `arXiv:2311.18308v1`, lines 118–165):
  * Equations (1.2)–(1.3) (`NS2`, `NS2-F`): `spatialDiv_eq_zero_iff_fourierDivFreeSymbol_eq_zero`.
  * Moving frame and Equation (1.4) (`Sym-Rep-12`):
    `movingFrame_expansion_complex_of_cross_ne_zero`, `movingFrame_complex_coeff_unique`,
    `fourierIntegral_symplecticOp1_eq`, `fourierIntegral_symplecticOp2_eq`,
    `fourierIntegral_symplecticRep12_eq`, `not_exists_integrable_symplecticRep12_gaussian`.

## Formalization Notes

* As established in `SymplecticRep.not_movingFrame_basis_at_pole`, the moving frame vanishes at
  $\xi = \pm \|A\|^{-1} A$; `movingFrame_expansion_complex_of_cross_ne_zero` states the sharp
  off-pole condition $A \times \xi \neq 0$. Furthermore,
  `not_exists_integrable_symplecticRep12_gaussian` shows that no single nonzero axis $A$ with
  integrable $C^1$/$C^2$ potentials $(\varphi, \psi)$ can represent the smooth divergence-free
  $W^{1,1}(\mathbb{R}^3)$ field `polarCounterexampleVel`, whose Fourier transform never vanishes
  on $\mathbb{R}^3 \setminus \{0\}$ and in particular is nonzero at $\xi = A$.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18308

open EuclideanSpace Filter InnerProductSpace MeasureTheory PaperLib.Analysis.PDE Set TauCeti
  TauCeti.PDE
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff FourierTransform RealInnerProductSpace Topology

/-- Canonical coordinatewise embedding of a real vector $v \in \mathbb{R}^3$ into
$\mathbb{C}^3$. -/
def vec3ToComplex (v : Vec3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ (v j : ℂ)

theorem vec3ToComplex_def (v : Vec3) :
    vec3ToComplex v = WithLp.toLp 2 fun j : Fin 3 ↦ (v j : ℂ) := by rfl

@[simp, grind =]
theorem vec3ToComplex_apply (v : Vec3) (j : Fin 3) :
    vec3ToComplex v j = (v j : ℂ) := by rfl

private lemma fourierDivFreeSymbol_re_im {ξ : Vec3} {uHat : EuclideanSpace ℂ (Fin 3)}
    (hu : fourierDivFreeSymbol ξ uHat = 0) :
    ⟪ξ, WithLp.toLp 2 fun j : Fin 3 ↦ (uHat j).re⟫_ℝ = 0 ∧
      ⟪ξ, WithLp.toLp 2 fun j : Fin 3 ↦ (uHat j).im⟫_ℝ = 0 := by
  rw [fourierDivFreeSymbol_apply, Fin.sum_univ_three] at hu
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im]
    at hre him
  constructor <;>
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      linarith

/-- **Complex moving-frame expansion on $T_\xi \mathbb{S}^2 \otimes \mathbb{C}$:** for any
$A, \xi \in \mathbb{R}^3$ with $A \times \xi \neq 0$ and $\xi \neq 0$, and any complex Fourier
amplitude $\hat{u} \in \mathbb{C}^3$ satisfying $\sum_{j=0}^2 \xi_j \hat{u}_j = 0$, there exist
explicit scalars $\hat{\varphi}, \hat{\psi} \in \mathbb{C}$ such that
$\hat{u} = \hat{\varphi} (A \times \xi) + \hat{\psi} ((A \times \xi) \times \xi)$. -/
theorem movingFrame_expansion_complex_of_cross_ne_zero {A ξ : Vec3}
    {uHat : EuclideanSpace ℂ (Fin 3)} (hcross : crossVec3 A ξ ≠ 0) (hξ : ξ ≠ 0)
    (hu : fourierDivFreeSymbol ξ uHat = 0) :
    let e₁ := vec3ToComplex (crossVec3 A ξ)
    let e₂ := vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ)
    let φHat : ℂ := ⟪e₁, uHat⟫_ℂ / (‖crossVec3 A ξ‖ ^ 2 : ℂ)
    let ψHat : ℂ := ⟪e₂, uHat⟫_ℂ / (‖crossVec3 (crossVec3 A ξ) ξ‖ ^ 2 : ℂ)
    uHat = φHat • e₁ + ψHat • e₂ := by
  intro e₁ e₂ φHat ψHat
  obtain ⟨hre_orth, him_orth⟩ := fourierDivFreeSymbol_re_im hu
  let uRe : Vec3 := WithLp.toLp 2 fun j : Fin 3 ↦ (uHat j).re
  let uIm : Vec3 := WithLp.toLp 2 fun j : Fin 3 ↦ (uHat j).im
  have hexp_re := movingFrame_expansion_of_cross_ne_zero hcross hξ hre_orth
  have hexp_im := movingFrame_expansion_of_cross_ne_zero hcross hξ him_orth
  have hinn : ∀ v : Vec3, ⟪vec3ToComplex v, uHat⟫_ℂ =
      (⟪uRe, v⟫_ℝ : ℂ) + Complex.I * (⟪uIm, v⟫_ℝ : ℂ) := fun v ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]
    apply Complex.ext <;> simp [uRe, uIm, RCLike.inner_apply] <;> ring
  have hφ : φHat = ((⟪uRe, crossVec3 A ξ⟫_ℝ / ‖crossVec3 A ξ‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((⟪uIm, crossVec3 A ξ⟫_ℝ / ‖crossVec3 A ξ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [φHat, e₁]
    rw [hinn (crossVec3 A ξ)]
    push_cast
    ring
  have hψ : ψHat =
      ((⟪uRe, crossVec3 (crossVec3 A ξ) ξ⟫_ℝ / ‖crossVec3 (crossVec3 A ξ) ξ‖ ^ 2 : ℝ) : ℂ) +
      Complex.I *
        ((⟪uIm, crossVec3 (crossVec3 A ξ) ξ⟫_ℝ / ‖crossVec3 (crossVec3 A ξ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [ψHat, e₂]
    rw [hinn (crossVec3 (crossVec3 A ξ) ξ)]
    push_cast
    ring
  ext j
  have hj_re := congrArg (fun w : Vec3 ↦ w j) hexp_re
  have hj_im := congrArg (fun w : Vec3 ↦ w j) hexp_im
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj_re hj_im
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, e₂, vec3ToComplex_apply, hφ, hψ]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith

/-- Uniqueness of the complex moving-frame coefficients $(\hat{\varphi}, \hat{\psi}) \in
\mathbb{C}^2$ when $A \times \xi \neq 0$ and $\xi \neq 0$. -/
theorem movingFrame_complex_coeff_unique {A ξ : Vec3} (hcross : crossVec3 A ξ ≠ 0) (hξ : ξ ≠ 0)
    {φ₁ ψ₁ φ₂ ψ₂ : ℂ}
    (heq : φ₁ • vec3ToComplex (crossVec3 A ξ) + ψ₁ • vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ) =
      φ₂ • vec3ToComplex (crossVec3 A ξ) + ψ₂ • vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ)) :
    φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  have he2_ne : crossVec3 (crossVec3 A ξ) ξ ≠ 0 :=
    (norm_movingFrame_second_of_cross_ne_zero hcross hξ).2
  have horth_c : ⟪vec3ToComplex (crossVec3 A ξ),
      vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ)⟫_ℂ = 0 := by
    have h := inner_movingFrame_eq_zero A ξ
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h ⊢
    simp only [vec3ToComplex_apply, RCLike.inner_apply, Complex.conj_ofReal]
    exact_mod_cast h
  have hnorm_c : ∀ v : Vec3, v ≠ 0 → ⟪vec3ToComplex v, vec3ToComplex v⟫_ℂ ≠ 0 := fun v hv ↦ by
    have hv_sq : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
    have hc : ⟪vec3ToComplex v, vec3ToComplex v⟫_ℂ = (⟪v, v⟫_ℝ : ℂ) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [vec3ToComplex_apply, RCLike.inner_apply, Complex.conj_ofReal, conj_trivial]
      push_cast
      rfl
    rw [hc]
    exact_mod_cast hv_sq.ne'
  have hdiff : (φ₁ - φ₂) • vec3ToComplex (crossVec3 A ξ) +
      (ψ₁ - ψ₂) • vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ) = 0 := by
    rw [sub_smul, sub_smul, ← sub_eq_zero.mpr heq]
    abel
  have h1 := congrArg (⟪vec3ToComplex (crossVec3 A ξ), ·⟫_ℂ) hdiff
  simp only [inner_add_right, inner_smul_right, horth_c, mul_zero, add_zero, inner_zero_right] at h1
  have h2 := congrArg (⟪vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ), ·⟫_ℂ) hdiff
  have horth_c' : ⟪vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ),
      vec3ToComplex (crossVec3 A ξ)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth_c, map_zero]
  simp only [inner_add_right, inner_smul_right, horth_c', mul_zero, zero_add, inner_zero_right]
    at h2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (hnorm_c _ hcross)),
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (hnorm_c _ he2_ne))⟩

private lemma euclidean3C_ext {u v : EuclideanSpace ℂ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma fourier_sub_complex {f g : Vec3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : Vec3) :
    𝓕 (fun x ↦ f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  simp_rw [smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private lemma fourier_const_mul_complex (c : ℂ) (f : Vec3 → ℂ) (ξ : Vec3) :
    𝓕 (fun x ↦ c * f x) ξ = c * 𝓕 f ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by
    dsimp only
    rw [Circle.smul_def, Circle.smul_def]
    ring)

private lemma fourier_partialDeriv_real {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hint : Integrable f) (hint' : Integrable (fderiv ℝ f)) (j : Fin 3) (ξ : Vec3) :
    𝓕 (fun x ↦ Complex.ofReal (partialDeriv j f x)) ξ =
      (2 * Real.pi * Complex.I) * (ξ j : ℂ) * 𝓕 (fun x ↦ (f x : ℂ)) ξ := by
  let fℂ : Vec3 → ℂ := fun x ↦ (f x : ℂ)
  have hfℂ_int : Integrable fℂ := Complex.ofRealCLM.integrable_comp hint
  have hfℂ_cd : ContDiff ℝ 1 fℂ := Complex.ofRealCLM.contDiff.comp hf
  have hfℂ_fd : fderiv ℝ fℂ = fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    funext fun x ↦ (Complex.ofRealCLM.hasFDerivAt.comp x
      (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have hfℂ_fd_int : Integrable (fderiv ℝ fℂ) :=
    hint'.norm.mono' ((hfℂ_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [hfℂ_fd]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            (Complex.ofRealCLM.opNorm_le_bound zero_le_one fun _ ↦ by simp)))
  have hpart : (fun x ↦ Complex.ofReal (partialDeriv j f x)) =
      fun x ↦ fderiv ℝ fℂ x (EuclideanSpace.single j 1) := funext fun x ↦ by
    rw [hfℂ_fd, ContinuousLinearMap.comp_apply, partialDeriv_apply]; rfl
  rw [hpart, TauCeti.fourier_fderiv_apply hfℂ_int (hfℂ_cd.differentiable one_ne_zero)
    hfℂ_fd_int (EuclideanSpace.single j 1) ξ,
    show ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ξ j from by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial],
    smul_eq_mul]

private lemma fourier_vec3ToComplex_apply {w : Vec3 → Vec3}
    (hw : ∀ j : Fin 3, Integrable fun x ↦ w x j) (ξ : Vec3) (j : Fin 3) :
    𝓕 (fun x ↦ vec3ToComplex (w x)) ξ j = 𝓕 (fun x ↦ Complex.ofReal (w x j)) ξ := by
  let wℂ : Vec3 → EuclideanSpace ℂ (Fin 3) := fun x ↦ vec3ToComplex (w x)
  have hwℂ_int : Integrable wℂ := (integrable_piLp_iff (q := 2) (f := wℂ)).mpr fun k ↦
    Complex.ofRealCLM.integrable_comp (hw k)
  let pr : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
  have hcomm := pr.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).2 hwℂ_int)
  rw [Real.fourier_eq, Real.fourier_eq]
  change pr (∫ v, 𝐞 (-⟪v, ξ⟫_ℝ) • wℂ v) = ∫ v, 𝐞 (-⟪v, ξ⟫_ℝ) • Complex.ofReal (w v j)
  rw [← hcomm]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [pr, wℂ])

private lemma integrable_partialDeriv_of_fderiv {f : Vec3 → ℝ}
    (hint' : Integrable (fderiv ℝ f)) (j : Fin 3) :
    Integrable (partialDeriv j f) := by
  have heq : partialDeriv j f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) :=
    funext fun x ↦ partialDeriv_apply j f x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp hint'

private lemma integrable_symplecticOp1_coord (A : Vec3) {φ : Vec3 → ℝ}
    (hint' : Integrable (fderiv ℝ φ)) (j : Fin 3) :
    Integrable (fun x ↦ symplecticOp1 A φ x j) := by
  have hp : ∀ k : Fin 3, Integrable (partialDeriv k φ) :=
    fun k ↦ integrable_partialDeriv_of_fderiv hint' k
  match j with
  | 0 =>
    simp only [symplecticOp1_apply, symplecticDeriv_zero]
    exact ((hp 2).const_mul _).sub ((hp 1).const_mul _)
  | 1 =>
    simp only [symplecticOp1_apply, symplecticDeriv_one]
    exact ((hp 0).const_mul _).sub ((hp 2).const_mul _)
  | 2 =>
    simp only [symplecticOp1_apply, symplecticDeriv_two]
    exact ((hp 1).const_mul _).sub ((hp 0).const_mul _)

private lemma integrable_symplecticOp2_coord (A : Vec3) {ψ : Vec3 → ℝ}
    (hint2 : ∀ k : Fin 3, Integrable (fderiv ℝ (partialDeriv k ψ))) (j : Fin 3) :
    Integrable (fun x ↦ symplecticOp2 A ψ x j) := by
  have hp2 : ∀ m k : Fin 3, Integrable (partialDeriv m (partialDeriv k ψ)) :=
    fun m k ↦ integrable_partialDeriv_of_fderiv (hint2 k) m
  match j with
  | 0 =>
    simp only [symplecticOp2_apply_zero, symplecticDeriv_one, symplecticDeriv_two]
    exact (((hp2 0 2).const_mul _).sub ((hp2 2 2).const_mul _)).sub
      (((hp2 1 1).const_mul _).sub ((hp2 0 1).const_mul _))
  | 1 =>
    simp only [symplecticOp2_apply_one, symplecticDeriv_two, symplecticDeriv_zero]
    exact (((hp2 1 0).const_mul _).sub ((hp2 0 0).const_mul _)).sub
      (((hp2 2 2).const_mul _).sub ((hp2 1 2).const_mul _))
  | 2 =>
    simp only [symplecticOp2_apply_two, symplecticDeriv_zero, symplecticDeriv_one]
    exact (((hp2 2 1).const_mul _).sub ((hp2 1 1).const_mul _)).sub
      (((hp2 0 0).const_mul _).sub ((hp2 2 0).const_mul _))

/-- **Fourier symbol of the 1st-order symplectic operator `{A × ∇} φ`:**
$\mathcal{F}(\{A \times \nabla\}\varphi)(\xi) = 2\pi i \mathcal{F}(\varphi)(\xi) (A \times \xi)$. -/
theorem fourierIntegral_symplecticOp1_eq (A : Vec3) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hint : Integrable φ) (hint' : Integrable (fderiv ℝ φ)) (ξ : Vec3) :
    𝓕 (fun x ↦ vec3ToComplex (symplecticOp1 A φ x)) ξ =
      ((2 * Real.pi * Complex.I) * 𝓕 (fun x ↦ (φ x : ℂ)) ξ) •
        vec3ToComplex (crossVec3 A ξ) := by
  have hp_int : ∀ k : Fin 3, Integrable (partialDeriv k φ) :=
    fun k ↦ integrable_partialDeriv_of_fderiv hint' k
  have hop_int : ∀ j : Fin 3, Integrable (fun x ↦ symplecticOp1 A φ x j) :=
    integrable_symplecticOp1_coord A hint'
  have hlin : ∀ (a b : ℝ) (j k : Fin 3),
      𝓕 (fun x ↦ Complex.ofReal (a * partialDeriv j φ x - b * partialDeriv k φ x)) ξ =
        (a : ℂ) * 𝓕 (fun x ↦ Complex.ofReal (partialDeriv j φ x)) ξ -
          (b : ℂ) * 𝓕 (fun x ↦ Complex.ofReal (partialDeriv k φ x)) ξ := fun a b j k ↦ by
    have hj_c : Integrable (fun x ↦ (a : ℂ) * Complex.ofReal (partialDeriv j φ x)) :=
      (Complex.ofRealCLM.integrable_comp (hp_int j)).const_mul (a : ℂ)
    have hk_c : Integrable (fun x ↦ (b : ℂ) * Complex.ofReal (partialDeriv k φ x)) :=
      (Complex.ofRealCLM.integrable_comp (hp_int k)).const_mul (b : ℂ)
    have hsub : (fun x ↦ Complex.ofReal (a * partialDeriv j φ x - b * partialDeriv k φ x)) =
        fun x ↦ (a : ℂ) * Complex.ofReal (partialDeriv j φ x) -
          (b : ℂ) * Complex.ofReal (partialDeriv k φ x) := by
      ext x; simp
    rw [hsub, fourier_sub_complex hj_c hk_c, fourier_const_mul_complex, fourier_const_mul_complex]
  apply euclidean3C_ext
  · rw [fourier_vec3ToComplex_apply hop_int ξ 0]
    simp only [symplecticOp1_apply, symplecticDeriv_zero, PiLp.smul_apply, vec3ToComplex_apply,
      smul_eq_mul, crossVec3_apply_zero, hlin, fourier_partialDeriv_real hφ hint hint']
    push_cast; ring
  · rw [fourier_vec3ToComplex_apply hop_int ξ 1]
    simp only [symplecticOp1_apply, symplecticDeriv_one, PiLp.smul_apply, vec3ToComplex_apply,
      smul_eq_mul, crossVec3_apply_one, hlin, fourier_partialDeriv_real hφ hint hint']
    push_cast; ring
  · rw [fourier_vec3ToComplex_apply hop_int ξ 2]
    simp only [symplecticOp1_apply, symplecticDeriv_two, PiLp.smul_apply, vec3ToComplex_apply,
      smul_eq_mul, crossVec3_apply_two, hlin, fourier_partialDeriv_real hφ hint hint']
    push_cast; ring

/-- **Fourier symbol of the 2nd-order symplectic operator `{(A × ∇) × ∇} ψ`:**
$\mathcal{F}(\{(A \times \nabla) \times \nabla\}\psi)(\xi) = -4\pi^2 \mathcal{F}(\psi)(\xi)
((A \times \xi) \times \xi)$. -/
theorem fourierIntegral_symplecticOp2_eq (A : Vec3) {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hint : Integrable ψ) (hint1 : Integrable (fderiv ℝ ψ))
    (hint2 : ∀ k : Fin 3, Integrable (fderiv ℝ (partialDeriv k ψ))) (ξ : Vec3) :
    𝓕 (fun x ↦ vec3ToComplex (symplecticOp2 A ψ x)) ξ =
      (-(4 * (Real.pi : ℂ) ^ 2) * 𝓕 (fun x ↦ (ψ x : ℂ)) ξ) •
        vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ) := by
  have hp_cd : ∀ k : Fin 3, ContDiff ℝ 1 (partialDeriv k ψ) := fun k ↦ by
    rw [show partialDeriv k ψ = fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single k 1) from
      funext fun x ↦ partialDeriv_apply k ψ x]
    exact (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hp1_int : ∀ k : Fin 3, Integrable (partialDeriv k ψ) :=
    fun k ↦ integrable_partialDeriv_of_fderiv hint1 k
  have hp2_int : ∀ j k : Fin 3, Integrable (partialDeriv j (partialDeriv k ψ)) :=
    fun j k ↦ integrable_partialDeriv_of_fderiv (hint2 k) j
  have hop2_int : ∀ j : Fin 3, Integrable (fun x ↦ symplecticOp2 A ψ x j) :=
    integrable_symplecticOp2_coord A hint2
  have hfour2 : ∀ j k : Fin 3,
      𝓕 (fun x ↦ Complex.ofReal (partialDeriv j (partialDeriv k ψ) x)) ξ =
        -(4 * (Real.pi : ℂ) ^ 2) * (ξ j : ℂ) * (ξ k : ℂ) * 𝓕 (fun x ↦ (ψ x : ℂ)) ξ :=
    fun j k ↦ by
      rw [fourier_partialDeriv_real (hp_cd k) (hp1_int k) (hint2 k) j ξ,
        fourier_partialDeriv_real (hψ.of_le (by norm_num)) hint hint1 k ξ]
      calc (2 * ↑Real.pi * Complex.I) * (ξ j : ℂ) *
            ((2 * ↑Real.pi * Complex.I) * (ξ k : ℂ) * 𝓕 (fun x ↦ (ψ x : ℂ)) ξ)
          = Complex.I ^ 2 * (4 * (Real.pi : ℂ) ^ 2 * (ξ j : ℂ) * (ξ k : ℂ) *
              𝓕 (fun x ↦ (ψ x : ℂ)) ξ) := by ring
        _ = -(4 * (Real.pi : ℂ) ^ 2) * (ξ j : ℂ) * (ξ k : ℂ) * 𝓕 (fun x ↦ (ψ x : ℂ)) ξ := by
          rw [Complex.I_sq]; ring
  have hlin4 : ∀ (a b c d : ℝ) (j₁ k₁ j₂ k₂ j₃ k₃ j₄ k₄ : Fin 3),
      𝓕 (fun x ↦ Complex.ofReal ((a * partialDeriv j₁ (partialDeriv k₁ ψ) x -
          b * partialDeriv j₂ (partialDeriv k₂ ψ) x) -
        (c * partialDeriv j₃ (partialDeriv k₃ ψ) x -
          d * partialDeriv j₄ (partialDeriv k₄ ψ) x))) ξ =
        (a : ℂ) * 𝓕 (fun x ↦ Complex.ofReal (partialDeriv j₁ (partialDeriv k₁ ψ) x)) ξ -
        (b : ℂ) * 𝓕 (fun x ↦ Complex.ofReal (partialDeriv j₂ (partialDeriv k₂ ψ) x)) ξ -
        ((c : ℂ) * 𝓕 (fun x ↦ Complex.ofReal (partialDeriv j₃ (partialDeriv k₃ ψ) x)) ξ -
         (d : ℂ) * 𝓕 (fun x ↦ Complex.ofReal (partialDeriv j₄ (partialDeriv k₄ ψ) x)) ξ) := by
    intro a b c d j₁ k₁ j₂ k₂ j₃ k₃ j₄ k₄
    have hi : ∀ (s : ℝ) (j k : Fin 3),
        Integrable (fun x ↦ (s : ℂ) * Complex.ofReal (partialDeriv j (partialDeriv k ψ) x)) :=
      fun s j k ↦ (Complex.ofRealCLM.integrable_comp (hp2_int j k)).const_mul (s : ℂ)
    have hab : Integrable (fun x ↦
        (a : ℂ) * Complex.ofReal (partialDeriv j₁ (partialDeriv k₁ ψ) x) -
          (b : ℂ) * Complex.ofReal (partialDeriv j₂ (partialDeriv k₂ ψ) x)) :=
      (hi a j₁ k₁).sub (hi b j₂ k₂)
    have hcd : Integrable (fun x ↦
        (c : ℂ) * Complex.ofReal (partialDeriv j₃ (partialDeriv k₃ ψ) x) -
          (d : ℂ) * Complex.ofReal (partialDeriv j₄ (partialDeriv k₄ ψ) x)) :=
      (hi c j₃ k₃).sub (hi d j₄ k₄)
    have hfn : (fun x ↦ Complex.ofReal ((a * partialDeriv j₁ (partialDeriv k₁ ψ) x -
          b * partialDeriv j₂ (partialDeriv k₂ ψ) x) -
        (c * partialDeriv j₃ (partialDeriv k₃ ψ) x -
          d * partialDeriv j₄ (partialDeriv k₄ ψ) x))) =
        fun x ↦ ((a : ℂ) * Complex.ofReal (partialDeriv j₁ (partialDeriv k₁ ψ) x) -
          (b : ℂ) * Complex.ofReal (partialDeriv j₂ (partialDeriv k₂ ψ) x)) -
        ((c : ℂ) * Complex.ofReal (partialDeriv j₃ (partialDeriv k₃ ψ) x) -
          (d : ℂ) * Complex.ofReal (partialDeriv j₄ (partialDeriv k₄ ψ) x)) := by
      ext x; simp
    rw [hfn, fourier_sub_complex hab hcd,
      fourier_sub_complex (hi a j₁ k₁) (hi b j₂ k₂),
      fourier_sub_complex (hi c j₃ k₃) (hi d j₄ k₄)]
    repeat rw [fourier_const_mul_complex]
  apply euclidean3C_ext
  · rw [fourier_vec3ToComplex_apply hop2_int ξ 0]
    simp only [symplecticOp2_apply_zero, symplecticDeriv_one, symplecticDeriv_two,
      PiLp.smul_apply, vec3ToComplex_apply, smul_eq_mul,
      crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two, hlin4, hfour2]
    push_cast; ring
  · rw [fourier_vec3ToComplex_apply hop2_int ξ 1]
    simp only [symplecticOp2_apply_one, symplecticDeriv_two, symplecticDeriv_zero,
      PiLp.smul_apply, vec3ToComplex_apply, smul_eq_mul,
      crossVec3_apply_one, crossVec3_apply_two, crossVec3_apply_zero, hlin4, hfour2]
    push_cast; ring
  · rw [fourier_vec3ToComplex_apply hop2_int ξ 2]
    simp only [symplecticOp2_apply_two, symplecticDeriv_zero, symplecticDeriv_one,
      PiLp.smul_apply, vec3ToComplex_apply, smul_eq_mul,
      crossVec3_apply_two, crossVec3_apply_zero, crossVec3_apply_one, hlin4, hfour2]
    push_cast; ring

/-- **Fourier transform of the physical-space $(1,2)$-symplectic representation:**
$\mathcal{F}(\{A \times \nabla\}\varphi + \{(A \times \nabla) \times \nabla\}\psi)(\xi) =
2\pi i \mathcal{F}(\varphi)(\xi) (A \times \xi) - 4\pi^2 \mathcal{F}(\psi)(\xi)
((A \times \xi) \times \xi)$. -/
theorem fourierIntegral_symplecticRep12_eq (A : Vec3) {φ ψ : Vec3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_int : Integrable φ) (hφ_int1 : Integrable (fderiv ℝ φ))
    (hψ : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ) (hψ_int1 : Integrable (fderiv ℝ ψ))
    (hψ_int2 : ∀ k : Fin 3, Integrable (fderiv ℝ (partialDeriv k ψ))) (ξ : Vec3) :
    𝓕 (fun x ↦ vec3ToComplex (symplecticOp1 A φ x + symplecticOp2 A ψ x)) ξ =
      ((2 * Real.pi * Complex.I) * 𝓕 (fun x ↦ (φ x : ℂ)) ξ) •
        vec3ToComplex (crossVec3 A ξ) +
      (-(4 * (Real.pi : ℂ) ^ 2) * 𝓕 (fun x ↦ (ψ x : ℂ)) ξ) •
        vec3ToComplex (crossVec3 (crossVec3 A ξ) ξ) := by
  have hop1_int : Integrable (fun x ↦ vec3ToComplex (symplecticOp1 A φ x)) :=
    (integrable_piLp_iff (q := 2)).mpr fun j ↦
      Complex.ofRealCLM.integrable_comp (integrable_symplecticOp1_coord A hφ_int1 j)
  have hop2_int : Integrable (fun x ↦ vec3ToComplex (symplecticOp2 A ψ x)) :=
    (integrable_piLp_iff (q := 2)).mpr fun j ↦
      Complex.ofRealCLM.integrable_comp (integrable_symplecticOp2_coord A hψ_int2 j)
  rw [← fourierIntegral_symplecticOp1_eq A hφ hφ_int hφ_int1 ξ,
    ← fourierIntegral_symplecticOp2_eq A hψ hψ_int hψ_int1 hψ_int2 ξ,
    Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
    ← integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hop1_int)
      ((Real.fourierIntegral_convergent_iff ξ).2 hop2_int)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← smul_add]
  congr 1
  apply euclidean3C_ext <;> simp

/-- **Fourier equivalence of the divergence-free condition:** for an integrable $C^1$ vector
field $u : \mathbb{R}^3 \to \mathbb{R}^3$ with integrable Fréchet derivative, $\mathrm{div}\,u = 0$
everywhere on $\mathbb{R}^3$ if and only if its Fourier divergence symbol
$\sum_{j=0}^2 \xi_j \hat{u}_j(\xi)$ vanishes for every $\xi \in \mathbb{R}^3$. -/
theorem spatialDiv_eq_zero_iff_fourierDivFreeSymbol_eq_zero {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 1 u) (hint : Integrable u) (hint' : Integrable (fderiv ℝ u)) :
    (∀ x : Vec3, spatialDiv u x = 0) ↔
      ∀ ξ : Vec3, fourierDivFreeSymbol ξ (𝓕 (fun x ↦ vec3ToComplex (u x)) ξ) = 0 := by
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hf_eq : ∀ ξ : Vec3, 𝓕 (fun x ↦ (spatialDiv u x : ℂ)) ξ =
      (2 * Real.pi * Complex.I) *
        fourierDivFreeSymbol ξ (𝓕 (fun x ↦ vec3ToComplex (u x)) ξ) := fun ξ ↦ by
    simpa only [vec3ToComplex] using fourierIntegral_spatialDiv_eq hu hint hint' ξ
  constructor
  · intro hdiv ξ
    have h0 : (fun x ↦ (spatialDiv u x : ℂ)) = 0 := funext fun x ↦ by
      rw [hdiv x, Complex.ofReal_zero]; rfl
    have hF0 : 𝓕 (fun x ↦ (spatialDiv u x : ℂ)) ξ = 0 := by
      rw [h0, Real.fourier_eq]
      simp
    rw [hf_eq ξ] at hF0
    exact (mul_eq_zero.mp hF0).resolve_left h2pi
  · intro hsym
    let f : Vec3 → ℂ := fun x ↦ (spatialDiv u x : ℂ)
    have hFf : 𝓕 f = 0 := funext fun ξ ↦ by
      change 𝓕 (fun x ↦ (spatialDiv u x : ℂ)) ξ = 0
      rw [hf_eq ξ, hsym ξ, mul_zero]
    have hpart_cont : ∀ j : Fin 3, Continuous (partialDeriv j (fun y ↦ u y j)) := fun j ↦ by
      have hcomp : partialDeriv j (fun y ↦ u y j) =
          fun y ↦ fderiv ℝ (fun z ↦ u z j) y (EuclideanSpace.single j 1) :=
        funext fun y ↦ partialDeriv_apply j _ y
      rw [hcomp]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    have hdiv_eq : spatialDiv u = fun x ↦
        (partialDeriv 0 (fun y ↦ u y 0) x + partialDeriv 1 (fun y ↦ u y 1) x) +
          partialDeriv 2 (fun y ↦ u y 2) x :=
      funext fun x ↦ by rw [spatialDiv_apply, Fin.sum_univ_three]
    have hsum_cont : Continuous (fun x ↦
        (partialDeriv 0 (fun y ↦ u y 0) x + partialDeriv 1 (fun y ↦ u y 1) x) +
          partialDeriv 2 (fun y ↦ u y 2) x) :=
      ((hpart_cont 0).add (hpart_cont 1)).add (hpart_cont 2)
    have hf_cont : Continuous f := by
      change Continuous (fun x ↦ Complex.ofReal (spatialDiv u x))
      rw [hdiv_eq]
      exact Complex.continuous_ofReal.comp hsum_cont
    have hpart_int : ∀ j : Fin 3, Integrable (partialDeriv j (fun y ↦ u y j)) := fun j ↦ by
      refine hint'.norm.mono' (hpart_cont j).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [partialDeriv_proj j j (hu.differentiable one_ne_zero x), Real.norm_eq_abs]
      calc |partialDeriv j u x j|
          ≤ ‖partialDeriv j u x‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (partialDeriv j u x) j
        _ = ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ := by rw [partialDeriv_apply]
        _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ u x).le_opNorm _
        _ = ‖fderiv ℝ u x‖ := by simp
    have hsum_int : Integrable (fun x ↦
        (partialDeriv 0 (fun y ↦ u y 0) x + partialDeriv 1 (fun y ↦ u y 1) x) +
          partialDeriv 2 (fun y ↦ u y 2) x) :=
      ((hpart_int 0).add (hpart_int 1)).add (hpart_int 2)
    have hf_int : Integrable f := by
      change Integrable (fun x ↦ Complex.ofRealCLM (spatialDiv u x))
      rw [hdiv_eq]
      exact Complex.ofRealCLM.integrable_comp hsum_int
    have hFf_int : Integrable (𝓕 f) := by
      rw [hFf]
      exact integrable_zero _ _ _
    have hinv := hf_cont.fourierInv_fourier_eq hf_int hFf_int
    intro x
    have hx : f x = 0 := by
      rw [← hinv, hFf, Real.fourierInv_eq]
      simp
    exact Complex.ofReal_eq_zero.mp hx

/-- Normalized three-dimensional Gaussian potential $\Phi_0(x) = \exp(-\pi \|x\|^2)$ on
$\mathbb{R}^3$. -/
def gaussianPotential3D (x : Vec3) : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2)

theorem gaussianPotential3D_def (x : Vec3) :
    gaussianPotential3D x = Real.exp (-Real.pi * ‖x‖ ^ 2) := by rfl

@[simp, grind =]
theorem gaussianPotential3D_apply (x : Vec3) :
    gaussianPotential3D x = Real.exp (-Real.pi * ‖x‖ ^ 2) := by rfl

/-- Explicit smooth divergence-free $W^{1,1}(\mathbb{R}^3)$ velocity field built from the
Gaussian potential along the two orthogonal axes $e_3$ and $e_1$:
$u(x) = \{e_3 \times \nabla\}\Phi_0(x) + \{(e_1 \times \nabla) \times \nabla\}\Phi_0(x)$. -/
def polarCounterexampleVel (x : Vec3) : Vec3 :=
  symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D x +
    symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D x

theorem polarCounterexampleVel_def (x : Vec3) :
    polarCounterexampleVel x =
      symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D x +
        symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D x := by rfl

theorem polarCounterexampleVel_apply (x : Vec3) :
    polarCounterexampleVel x =
      symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D x +
        symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D x := by rfl

/-- Smoothness of the 3D Gaussian potential `gaussianPotential3D`. -/
theorem contDiff_gaussianPotential3D : ContDiff ℝ ∞ gaussianPotential3D :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

private lemma contDiff_partialDeriv_vec3_inf {f : Vec3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDeriv i f) := by
  have hfn : partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
    funext fun x ↦ partialDeriv_apply i f x
  rw [hfn]
  have hm : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  exact (hf.fderiv_right hm).clm_apply contDiff_const

private lemma contDiff_symplecticOp1_inf (A : Vec3) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (symplecticOp1 A φ) := by
  have hfn : symplecticOp1 A φ = fun x ↦ WithLp.toLp 2 ![
      A 1 * partialDeriv 2 φ x - A 2 * partialDeriv 1 φ x,
      A 2 * partialDeriv 0 φ x - A 0 * partialDeriv 2 φ x,
      A 0 * partialDeriv 1 φ x - A 1 * partialDeriv 0 φ x] := by
    ext x i; fin_cases i <;> rfl
  rw [hfn]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (contDiff_const.mul (contDiff_partialDeriv_vec3_inf hφ _)).sub
    (contDiff_const.mul (contDiff_partialDeriv_vec3_inf hφ _))

private lemma contDiff_symplecticOp2_inf (A : Vec3) {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (symplecticOp2 A ψ) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have hp2 : ∀ j k : Fin 3, ContDiff ℝ ∞ (partialDeriv j (partialDeriv k ψ)) := fun j k ↦
    contDiff_partialDeriv_vec3_inf (contDiff_partialDeriv_vec3_inf hψ k) j
  fin_cases i <;> exact ((contDiff_const.mul (hp2 _ _)).sub
    (contDiff_const.mul (hp2 _ _))).sub
    ((contDiff_const.mul (hp2 _ _)).sub (contDiff_const.mul (hp2 _ _)))

/-- Smoothness of `polarCounterexampleVel` on $\mathbb{R}^3$. -/
theorem contDiff_polarCounterexampleVel : ContDiff ℝ ∞ polarCounterexampleVel :=
  (contDiff_symplecticOp1_inf _ contDiff_gaussianPotential3D).add
    (contDiff_symplecticOp2_inf _ contDiff_gaussianPotential3D)

private lemma integrable_exp_neg_half_pi :
    Integrable (fun x : Vec3 ↦ Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) := by
  have h : Integrable (fun x : Vec3 ↦
      Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : Vec3), x⟫_ℝ)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by simpa using half_pos Real.pi_pos) 0 0
  refine h.norm.congr (ae_of_all _ fun x ↦ ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp, neg_mul, Complex.neg_re,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma one_add_norm_pow4_mul_gaussian_le (x : Vec3) :
    (1 + ‖x‖ ^ 4) * gaussianPotential3D x ≤
      (1 + 4 / (Real.pi / 2) ^ 2) * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
  set a : ℝ := Real.pi / 2
  have ha : 0 < a := half_pos Real.pi_pos
  set u : ℝ := a * ‖x‖ ^ 2
  have hu : 0 ≤ u := mul_nonneg ha.le (sq_nonneg _)
  have hhalf : u / 2 * Real.exp (-(u / 2)) ≤ 1 := by
    have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have h2 : Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ := Real.exp_neg (u / 2)
    rw [h2, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h1
  have hu2 : u ^ 2 * Real.exp (-u) ≤ 4 := by
    have hsq : (u / 2 * Real.exp (-(u / 2))) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (div_nonneg hu zero_le_two) (Real.exp_pos _).le) hhalf 2
    have hexp : Real.exp (-u) = Real.exp (-(u / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul : u ^ 2 * Real.exp (-u) = 4 * (u / 2 * Real.exp (-(u / 2))) ^ 2 := by
      rw [hexp]; ring
    linarith
  have hpow4 : ‖x‖ ^ 4 * Real.exp (-a * ‖x‖ ^ 2) ≤ 4 / a ^ 2 := by
    have heq : ‖x‖ ^ 4 * Real.exp (-a * ‖x‖ ^ 2) = (u ^ 2 * Real.exp (-u)) / a ^ 2 := by
      simp only [u, neg_mul]; field_simp [ha.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hu2 (sq_nonneg a)
  have hexp_le : Real.exp (-a * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖, ha])
  have hsplit : gaussianPotential3D x =
      Real.exp (-a * ‖x‖ ^ 2) * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
    rw [gaussianPotential3D_apply, ← Real.exp_add]
    congr 1; simp only [a]; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [add_mul, one_mul]
  exact add_le_add hexp_le hpow4

private lemma integrable_of_le_poly_gaussian {f : Vec3 → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x : Vec3, |f x| ≤ C * (1 + ‖x‖ ^ 4) * gaussianPotential3D x) : Integrable f := by
  have hpos : 0 ≤ max C 0 := le_max_right C 0
  refine (integrable_exp_neg_half_pi.const_mul
    (max C 0 * (1 + 4 / (Real.pi / 2) ^ 2))).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (hC x).trans ?_
  have hg_pos : 0 ≤ (1 + ‖x‖ ^ 4) * gaussianPotential3D x :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  calc C * (1 + ‖x‖ ^ 4) * gaussianPotential3D x
      = C * ((1 + ‖x‖ ^ 4) * gaussianPotential3D x) := mul_assoc _ _ _
    _ ≤ max C 0 * ((1 + ‖x‖ ^ 4) * gaussianPotential3D x) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) hg_pos
    _ ≤ max C 0 * ((1 + 4 / (Real.pi / 2) ^ 2) * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_add_norm_pow4_mul_gaussian_le x) hpos
    _ = max C 0 * (1 + 4 / (Real.pi / 2) ^ 2) * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) :=
        (mul_assoc _ _ _).symm

private lemma hasFDerivAt_gaussianPotential3D (x : Vec3) :
    HasFDerivAt gaussianPotential3D
      ((-(2 * Real.pi) * gaussianPotential3D x) • innerSL ℝ x) x := by
  have hinner : HasFDerivAt (fun y : Vec3 ↦ -Real.pi * ‖y‖ ^ 2)
      (-(2 * Real.pi) • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-Real.pi)
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, neg_smul, neg_apply, innerSL_apply_apply]
    ring
  have hexp := hinner.exp
  refine hexp.congr_fderiv ?_
  ext v
  simp only [gaussianPotential3D_apply, smul_apply, smul_eq_mul, neg_smul, neg_apply,
    innerSL_apply_apply]
  ring

private lemma partialDeriv_gaussianPotential3D (k : Fin 3) (x : Vec3) :
    partialDeriv k gaussianPotential3D x = (-2 * Real.pi * x k) * gaussianPotential3D x := by
  rw [partialDeriv_apply, (hasFDerivAt_gaussianPotential3D x).fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]; ring

private lemma partialDeriv_coord_proj (j k : Fin 3) (x : Vec3) :
    partialDeriv j (fun y : Vec3 ↦ y k) x = if k = j then 1 else 0 := by
  have h : (fun y : Vec3 ↦ y k) = (EuclideanSpace.proj (𝕜 := ℝ) k : Vec3 →L[ℝ] ℝ) := rfl
  rw [h, partialDeriv_clm]
  simp [eq_comm]

private lemma partialDeriv2_gaussianPotential3D (j k : Fin 3) (x : Vec3) :
    partialDeriv j (partialDeriv k gaussianPotential3D) x =
      (4 * Real.pi ^ 2 * x j * x k - 2 * Real.pi * if k = j then 1 else 0) *
        gaussianPotential3D x := by
  have heq : partialDeriv k gaussianPotential3D =
      fun y : Vec3 ↦ (-2 * Real.pi * y k) * gaussianPotential3D y :=
    funext (partialDeriv_gaussianPotential3D k)
  have hproj : DifferentiableAt ℝ (fun y : Vec3 ↦ y k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : Vec3 ↦ -2 * Real.pi * y k) x :=
    hproj.const_mul _
  have hd2 : DifferentiableAt ℝ gaussianPotential3D x :=
    (hasFDerivAt_gaussianPotential3D x).differentiableAt
  rw [heq, partialDeriv_fun_mul j hd1 hd2, partialDeriv_gaussianPotential3D j x]
  have hd_coord : partialDeriv j (fun y : Vec3 ↦ -2 * Real.pi * y k) x =
      -2 * Real.pi * if k = j then 1 else 0 := by
    rw [show (fun y : Vec3 ↦ -2 * Real.pi * y k) = fun y ↦ (-2 * Real.pi) • y k from
        funext fun y ↦ (smul_eq_mul (-2 * Real.pi) (y k)).symm,
      partialDeriv_const_smul j (-2 * Real.pi) hproj,
      partialDeriv_coord_proj j k x]
    rfl
  rw [hd_coord]
  ring

private lemma partialDeriv3_gaussianPotential3D (i j k : Fin 3) (x : Vec3) :
    partialDeriv i (partialDeriv j (partialDeriv k gaussianPotential3D)) x =
      (4 * Real.pi ^ 2 * ((if j = i then 1 else 0) * x k + x j * (if k = i then 1 else 0)) -
        2 * Real.pi * x i *
          (4 * Real.pi ^ 2 * x j * x k - 2 * Real.pi * if k = j then 1 else 0)) *
        gaussianPotential3D x := by
  let p : Vec3 → ℝ := fun y ↦
    4 * Real.pi ^ 2 * y j * y k - 2 * Real.pi * if k = j then 1 else 0
  have heq : partialDeriv j (partialDeriv k gaussianPotential3D) =
      fun y ↦ p y * gaussianPotential3D y := funext (partialDeriv2_gaussianPotential3D j k)
  have hp_cd : ContDiff ℝ 1 p :=
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).sub contDiff_const
  have hp_da : DifferentiableAt ℝ p x := hp_cd.differentiable one_ne_zero x
  have hg_da : DifferentiableAt ℝ gaussianPotential3D x :=
    (hasFDerivAt_gaussianPotential3D x).differentiableAt
  have hp_deriv : partialDeriv i p x =
      4 * Real.pi ^ 2 * ((if j = i then 1 else 0) * x k + x j * (if k = i then 1 else 0)) := by
    have hj : DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    have hk : DifferentiableAt ℝ (fun y : Vec3 ↦ y k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
    have hjk : DifferentiableAt ℝ (fun y : Vec3 ↦ y j * y k) x := hj.mul hk
    have hp_eq : p = fun y ↦ (4 * Real.pi ^ 2) • (y j * y k) -
        2 * Real.pi * if k = j then 1 else 0 := funext fun y ↦ by
      dsimp only [p]; rw [smul_eq_mul]; ring
    have hsub : partialDeriv i (fun y : Vec3 ↦ (4 * Real.pi ^ 2) • (y j * y k) -
        2 * Real.pi * if k = j then 1 else 0) x =
        partialDeriv i (fun y : Vec3 ↦ (4 * Real.pi ^ 2) • (y j * y k)) x -
          partialDeriv i (fun _ : Vec3 ↦ 2 * Real.pi * if k = j then 1 else 0) x :=
      partialDeriv_sub i (hjk.const_smul (4 * Real.pi ^ 2)) (differentiableAt_const _)
    rw [hp_eq, hsub, partialDeriv_const, sub_zero,
      partialDeriv_const_smul i (4 * Real.pi ^ 2) hjk,
      partialDeriv_fun_mul i hj hk, partialDeriv_coord_proj i j x, partialDeriv_coord_proj i k x]
    simp only [smul_eq_mul]
  rw [heq, partialDeriv_fun_mul i hp_da hg_da, hp_deriv, partialDeriv_gaussianPotential3D i x]
  dsimp only [p]
  ring

private lemma abs_coord_le_one_add_norm_pow4 (x : Vec3) (k : Fin 3) :
    |x k| ≤ 1 + ‖x‖ ^ 4 := by
  have hk : |x k| ≤ ‖x‖ := PiLp.norm_apply_le x k
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · linarith [pow_nonneg (norm_nonneg x) 4]
  · have h12 : ‖x‖ ≤ ‖x‖ ^ 2 := by
      rw [sq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.le (norm_nonneg x)
    have h24 : ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 := by
      have h1 : 1 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      calc ‖x‖ ^ 2 = ‖x‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ‖x‖ ^ 4 := by ring
    linarith [h12.trans h24]

private lemma abs_coord_mul_le_one_add_norm_pow4 (x : Vec3) (j k : Fin 3) :
    |x j * x k| ≤ 1 + ‖x‖ ^ 4 := by
  have hj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  have hk : |x k| ≤ ‖x‖ := PiLp.norm_apply_le x k
  rw [abs_mul]
  have h2 : |x j| * |x k| ≤ ‖x‖ ^ 2 := by nlinarith [abs_nonneg (x j), abs_nonneg (x k)]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    linarith [pow_nonneg (norm_nonneg x) 4]
  · have h1 : 1 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h24 : ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 := by
      calc ‖x‖ ^ 2 = ‖x‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ‖x‖ ^ 4 := by ring
    linarith

private lemma abs_coord_mul3_le_one_add_norm_pow4 (x : Vec3) (i j k : Fin 3) :
    |x i * x j * x k| ≤ 1 + ‖x‖ ^ 4 := by
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  have hk : |x k| ≤ ‖x‖ := PiLp.norm_apply_le x k
  rw [abs_mul, abs_mul]
  have h3 : |x i| * |x j| * |x k| ≤ ‖x‖ ^ 3 := by
    have h12 : |x i| * |x j| ≤ ‖x‖ ^ 2 := by nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
    exact (mul_le_mul_of_nonneg_right h12 (abs_nonneg _)).trans
      (by nlinarith [norm_nonneg x, sq_nonneg ‖x‖])
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have : ‖x‖ ^ 3 ≤ 1 := by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
    linarith [pow_nonneg (norm_nonneg x) 4]
  · have h34 : ‖x‖ ^ 3 ≤ ‖x‖ ^ 4 := by
      calc ‖x‖ ^ 3 = ‖x‖ ^ 3 * 1 := (mul_one _).symm
        _ ≤ ‖x‖ ^ 3 * ‖x‖ := mul_le_mul_of_nonneg_left hx.le (pow_nonneg (norm_nonneg x) 3)
        _ = ‖x‖ ^ 4 := by ring
    linarith

private lemma one_le_one_add_norm_pow4 (x : Vec3) : (1 : ℝ) ≤ 1 + ‖x‖ ^ 4 := by
  linarith [pow_nonneg (norm_nonneg x) 4]

private lemma integrable_gaussianPotential3D : Integrable gaussianPotential3D :=
  integrable_of_le_poly_gaussian contDiff_gaussianPotential3D.continuous (C := 1) fun x ↦ by
    rw [gaussianPotential3D_apply, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_one_add_norm_pow4 x)

private lemma integrable_partialDeriv_gaussianPotential3D (k : Fin 3) :
    Integrable (partialDeriv k gaussianPotential3D) := by
  refine integrable_of_le_poly_gaussian
    (contDiff_partialDeriv_vec3_inf contDiff_gaussianPotential3D k).continuous
    (C := 2 * Real.pi) fun x ↦ ?_
  rw [partialDeriv_gaussianPotential3D k x, abs_mul, gaussianPotential3D_apply,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [show -2 * Real.pi * x k = -(2 * Real.pi) * x k from by ring, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (abs_coord_le_one_add_norm_pow4 x k) (by positivity)

private lemma integrable_partialDeriv2_gaussianPotential3D (j k : Fin 3) :
    Integrable (partialDeriv j (partialDeriv k gaussianPotential3D)) := by
  have hcd := contDiff_partialDeriv_vec3_inf
    (contDiff_partialDeriv_vec3_inf contDiff_gaussianPotential3D k) j
  refine integrable_of_le_poly_gaussian hcd.continuous
    (C := 4 * Real.pi ^ 2 + 2 * Real.pi) fun x ↦ ?_
  rw [partialDeriv2_gaussianPotential3D j k x, abs_mul, gaussianPotential3D_apply,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 : |4 * Real.pi ^ 2 * x j * x k| ≤ 4 * Real.pi ^ 2 * (1 + ‖x‖ ^ 4) := by
    rw [show 4 * Real.pi ^ 2 * x j * x k = (4 * Real.pi ^ 2) * (x j * x k) from by ring,
      abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_coord_mul_le_one_add_norm_pow4 x j k) (by positivity)
  have h2 : |2 * Real.pi * (if k = j then (1 : ℝ) else 0)| ≤ 2 * Real.pi * (1 + ‖x‖ ^ 4) := by
    split_ifs
    · rw [mul_one, abs_of_pos (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_one_add_norm_pow4 x)
    · rw [mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (by positivity)
  calc |4 * Real.pi ^ 2 * x j * x k - 2 * Real.pi * if k = j then 1 else 0|
      ≤ |4 * Real.pi ^ 2 * x j * x k| + |2 * Real.pi * if k = j then 1 else 0| :=
        abs_sub _ _
    _ ≤ (4 * Real.pi ^ 2 + 2 * Real.pi) * (1 + ‖x‖ ^ 4) := by linarith

private lemma integrable_partialDeriv3_gaussianPotential3D (i j k : Fin 3) :
    Integrable (partialDeriv i (partialDeriv j (partialDeriv k gaussianPotential3D))) := by
  have hcd := contDiff_partialDeriv_vec3_inf (contDiff_partialDeriv_vec3_inf
    (contDiff_partialDeriv_vec3_inf contDiff_gaussianPotential3D k) j) i
  refine integrable_of_le_poly_gaussian hcd.continuous
    (C := 8 * Real.pi ^ 2 + 8 * Real.pi ^ 3 + 4 * Real.pi ^ 2) fun x ↦ ?_
  rw [partialDeriv3_gaussianPotential3D i j k x, abs_mul, gaussianPotential3D_apply,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h_if : ∀ (a b : Fin 3) (m : Fin 3),
      |(if a = b then (1 : ℝ) else 0) * x m| ≤ 1 + ‖x‖ ^ 4 := fun a b m ↦ by
    split_ifs
    · simpa only [one_mul] using abs_coord_le_one_add_norm_pow4 x m
    · simp only [zero_mul, abs_zero]; positivity
  have h_if2 : ∀ (a b : Fin 3) (m : Fin 3),
      |x m * if a = b then (1 : ℝ) else 0| ≤ 1 + ‖x‖ ^ 4 := fun a b m ↦ by
    rw [mul_comm]; exact h_if a b m
  have hA : |4 * Real.pi ^ 2 *
      ((if j = i then (1 : ℝ) else 0) * x k + x j * (if k = i then 1 else 0))| ≤
      8 * Real.pi ^ 2 * (1 + ‖x‖ ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hsum : |(if j = i then (1 : ℝ) else 0) * x k + x j * (if k = i then 1 else 0)| ≤
        2 * (1 + ‖x‖ ^ 4) :=
      (abs_add_le _ _).trans (by linarith [h_if j i k, h_if2 k i j])
    calc 4 * Real.pi ^ 2 * _ ≤ 4 * Real.pi ^ 2 * (2 * (1 + ‖x‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 8 * Real.pi ^ 2 * (1 + ‖x‖ ^ 4) := by ring
  have hB : |2 * Real.pi * x i *
      (4 * Real.pi ^ 2 * x j * x k - 2 * Real.pi * if k = j then 1 else 0)| ≤
      (8 * Real.pi ^ 3 + 4 * Real.pi ^ 2) * (1 + ‖x‖ ^ 4) := by
    have heq : 2 * Real.pi * x i *
        (4 * Real.pi ^ 2 * x j * x k - 2 * Real.pi * if k = j then 1 else 0) =
        8 * Real.pi ^ 3 * (x i * x j * x k) -
          4 * Real.pi ^ 2 * (x i * if k = j then 1 else 0) := by ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (8 * Real.pi ^ 3), abs_mul (4 * Real.pi ^ 2),
      abs_of_pos (by positivity : 0 < 8 * Real.pi ^ 3),
      abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2)]
    have h1 := mul_le_mul_of_nonneg_left (abs_coord_mul3_le_one_add_norm_pow4 x i j k)
      (by positivity : 0 ≤ 8 * Real.pi ^ 3)
    have h2 := mul_le_mul_of_nonneg_left (h_if2 k j i)
      (by positivity : 0 ≤ 4 * Real.pi ^ 2)
    linarith
  exact (abs_sub _ _).trans (by linarith)

private lemma norm_fderiv_le_sum_partialDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Vec3 → F) (x : Vec3) :
    ‖fderiv ℝ f x‖ ≤ ∑ i : Fin 3, ‖partialDeriv i f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun v ↦ ?_
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, ← partialDeriv_apply, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (norm_nonneg _)

private lemma integrable_fderiv_of_partialDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec3 → F} (hf : ContDiff ℝ 1 f)
    (hp : ∀ i : Fin 3, Integrable (partialDeriv i f)) : Integrable (fderiv ℝ f) := by
  have hsum : Integrable (fun x ↦
      (‖partialDeriv 0 f x‖ + ‖partialDeriv 1 f x‖) + ‖partialDeriv 2 f x‖) :=
    ((hp 0).norm.add (hp 1).norm).add (hp 2).norm
  refine hsum.mono' (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  calc ‖fderiv ℝ f x‖
      ≤ ∑ i : Fin 3, ‖partialDeriv i f x‖ := norm_fderiv_le_sum_partialDeriv f x
    _ = (‖partialDeriv 0 f x‖ + ‖partialDeriv 1 f x‖) + ‖partialDeriv 2 f x‖ := by
        rw [Fin.sum_univ_three]

private lemma integrable_fderiv_gaussianPotential3D :
    Integrable (fderiv ℝ gaussianPotential3D) :=
  integrable_fderiv_of_partialDeriv (contDiff_gaussianPotential3D.of_le (by norm_num))
    integrable_partialDeriv_gaussianPotential3D

private lemma integrable_fderiv_partialDeriv_gaussianPotential3D (k : Fin 3) :
    Integrable (fderiv ℝ (partialDeriv k gaussianPotential3D)) :=
  integrable_fderiv_of_partialDeriv
    ((contDiff_partialDeriv_vec3_inf contDiff_gaussianPotential3D k).of_le (by norm_num))
    fun i ↦ integrable_partialDeriv2_gaussianPotential3D i k

/-- Integrability of `polarCounterexampleVel` on $\mathbb{R}^3$. -/
theorem integrable_polarCounterexampleVel : Integrable polarCounterexampleVel := by
  have hop1 : Integrable (symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D) :=
    (integrable_piLp_iff (q := 2)).mpr fun j ↦
      integrable_symplecticOp1_coord _ integrable_fderiv_gaussianPotential3D j
  have hop2 : Integrable (symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D) :=
    (integrable_piLp_iff (q := 2)).mpr fun j ↦
      integrable_symplecticOp2_coord _ integrable_fderiv_partialDeriv_gaussianPotential3D j
  exact hop1.add hop2

/-- Integrability of `fderiv ℝ polarCounterexampleVel` on $\mathbb{R}^3$. -/
theorem integrable_fderiv_polarCounterexampleVel :
    Integrable (fderiv ℝ polarCounterexampleVel) := by
  refine integrable_fderiv_of_partialDeriv
    (contDiff_polarCounterexampleVel.of_le (by norm_num)) fun i ↦ ?_
  have hcoord : ∀ j : Fin 3, Integrable (fun x ↦ partialDeriv i polarCounterexampleVel x j) := by
    intro j
    have heq : (fun x ↦ partialDeriv i polarCounterexampleVel x j) =
        fun x ↦ partialDeriv i (fun y ↦ polarCounterexampleVel y j) x := funext fun x ↦
      (partialDeriv_proj i j (contDiff_polarCounterexampleVel.differentiable
        (by norm_num) x)).symm
    rw [heq]
    have hp1 : ∀ m : Fin 3, Integrable (partialDeriv i (partialDeriv m gaussianPotential3D)) :=
      fun m ↦ integrable_partialDeriv2_gaussianPotential3D i m
    have hp2 : ∀ m n : Fin 3,
        Integrable (partialDeriv i (partialDeriv m (partialDeriv n gaussianPotential3D))) :=
      fun m n ↦ integrable_partialDeriv3_gaussianPotential3D i m n
    have hp2_da : ∀ m n : Fin 3,
        Differentiable ℝ (partialDeriv m (partialDeriv n gaussianPotential3D)) := fun m n ↦
      (contDiff_partialDeriv_vec3_inf
        (contDiff_partialDeriv_vec3_inf contDiff_gaussianPotential3D n) m).differentiable
        (by norm_num)
    have hop1_da : Differentiable ℝ
        (fun y ↦ symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D y j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        (contDiff_symplecticOp1_inf _ contDiff_gaussianPotential3D)).differentiable (by norm_num)
    have hop2_da : Differentiable ℝ
        (fun y ↦ symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D y j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        (contDiff_symplecticOp2_inf _ contDiff_gaussianPotential3D)).differentiable (by norm_num)
    rw [show (fun x ↦ partialDeriv i (fun y ↦ polarCounterexampleVel y j) x) =
        fun x ↦ partialDeriv i
          (fun y ↦ symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D y j) x +
          partialDeriv i
          (fun y ↦ symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D y j) x from
        funext fun x ↦ partialDeriv_add i (hop1_da x) (hop2_da x)]
    refine Integrable.add ?_ ?_
    · match j with
      | 0 =>
        have hop1_0 :
            (fun y ↦ symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D y 0) =
              fun y ↦ -partialDeriv 1 gaussianPotential3D y := by
          ext y; simp [symplecticOp1_apply]
        have heq1 : partialDeriv i
            (fun y ↦ symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D y 0) =
            fun x ↦ -partialDeriv i (partialDeriv 1 gaussianPotential3D) x := by
          rw [hop1_0]
          exact funext fun x ↦ partialDeriv_neg i (partialDeriv 1 gaussianPotential3D) x
        rw [heq1]
        exact (hp1 1).neg
      | 1 =>
        have hop1_1 :
            (fun y ↦ symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D y 1) =
              fun y ↦ partialDeriv 0 gaussianPotential3D y := by
          ext y; simp [symplecticOp1_apply]
        rw [hop1_1]
        exact hp1 0
      | 2 =>
        have hop1_2 :
            (fun y ↦ symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D y 2) = 0 := by
          ext y; simp [symplecticOp1_apply]
        rw [hop1_2, show partialDeriv i (0 : Vec3 → ℝ) = 0 from
          funext fun x ↦ partialDeriv_const i 0 x]
        exact integrable_zero _ _ _
    · match j with
      | 0 =>
        have hfn : (fun y ↦ symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D y 0) =
            fun y ↦ -(partialDeriv 2 (partialDeriv 2 gaussianPotential3D) y +
              partialDeriv 1 (partialDeriv 1 gaussianPotential3D) y) := by
          ext y; simp [symplecticOp2_apply_zero]; ring
        rw [hfn]
        have heq2 : partialDeriv i (fun y ↦
            -(partialDeriv 2 (partialDeriv 2 gaussianPotential3D) y +
              partialDeriv 1 (partialDeriv 1 gaussianPotential3D) y)) =
            fun x ↦ -(partialDeriv i (partialDeriv 2 (partialDeriv 2 gaussianPotential3D)) x +
              partialDeriv i (partialDeriv 1 (partialDeriv 1 gaussianPotential3D)) x) :=
          funext fun x ↦ by
            rw [partialDeriv_neg, partialDeriv_add i (hp2_da 2 2 x) (hp2_da 1 1 x)]
        rw [heq2]
        exact ((hp2 2 2).add (hp2 1 1)).neg
      | 1 =>
        have hop2_1 :
            (fun y ↦ symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D y 1) =
              fun y ↦ partialDeriv 1 (partialDeriv 0 gaussianPotential3D) y := by
          ext y; simp [symplecticOp2_apply_one]
        rw [hop2_1]
        exact hp2 1 0
      | 2 =>
        have hop2_2 :
            (fun y ↦ symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D y 2) =
              fun y ↦ partialDeriv 2 (partialDeriv 0 gaussianPotential3D) y := by
          ext y; simp [symplecticOp2_apply_two]
        rw [hop2_2]
        exact hp2 2 0
  exact (integrable_piLp_iff (q := 2)).mpr hcoord

/-- Pointwise divergence-freeness of `polarCounterexampleVel` on $\mathbb{R}^3$. -/
theorem spatialDiv_polarCounterexampleVel (x : Vec3) :
    spatialDiv polarCounterexampleVel x = 0 := by
  have hop1_da : DifferentiableAt ℝ
      (symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D) x :=
    (contDiff_symplecticOp1_inf _ contDiff_gaussianPotential3D).differentiable (by norm_num) x
  have hop2_da : DifferentiableAt ℝ
      (symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D) x :=
    (contDiff_symplecticOp2_inf _ contDiff_gaussianPotential3D).differentiable (by norm_num) x
  have h1 := spatialDiv_symplecticRep12 (EuclideanSpace.single 2 1)
    (φ := gaussianPotential3D) (ψ := 0) (x := x)
    (contDiff_gaussianPotential3D.of_le (by norm_num)).contDiffAt contDiff_const.contDiffAt
  have h2 := spatialDiv_symplecticRep12 (EuclideanSpace.single 0 1)
    (φ := 0) (ψ := gaussianPotential3D) (x := x)
    contDiff_const.contDiffAt (contDiff_gaussianPotential3D.of_le (by norm_num)).contDiffAt
  have hp0 : ∀ k : Fin 3, partialDeriv k (0 : Vec3 → ℝ) = 0 := fun k ↦
    funext fun z ↦ partialDeriv_const k 0 z
  have hop1_0 : symplecticOp1 (EuclideanSpace.single 0 1) (0 : Vec3 → ℝ) = 0 := by
    ext y i; fin_cases i <;> simp [symplecticOp1_apply]
  have hop2_0 : symplecticOp2 (EuclideanSpace.single 2 1) (0 : Vec3 → ℝ) = 0 := by
    ext y i
    fin_cases i <;>
      simp [symplecticOp2_apply_zero, symplecticOp2_apply_one, symplecticOp2_apply_two,
        symplecticDeriv_zero, symplecticDeriv_one, symplecticDeriv_two, hp0]
  simp only [hop2_0, Pi.zero_apply, add_zero] at h1
  simp only [hop1_0, Pi.zero_apply, zero_add] at h2
  rw [show polarCounterexampleVel = fun y ↦
      symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D y +
        symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D y from rfl,
    spatialDiv_add hop1_da hop2_da, h1, h2, add_zero]

/-- Explicit Fourier transform of the 3D Gaussian potential `gaussianPotential3D`:
$\mathcal{F}(\Phi_0)(\xi) = \exp(-\pi \|\xi\|^2) \neq 0$ for every $\xi \in \mathbb{R}^3$. -/
theorem fourierIntegral_gaussianPotential3D (ξ : Vec3) :
    𝓕 (fun x ↦ (gaussianPotential3D x : ℂ)) ξ = (Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℂ) := by
  have hfn : (fun x : Vec3 ↦ (gaussianPotential3D x : ℂ)) =
      fun x : Vec3 ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) := by
    ext x
    simp only [gaussianPotential3D_apply, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
  rw [hfn, fourier_gaussian_innerProductSpace (V := Vec3) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) ξ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  congr 1
  calc -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (Real.pi : ℂ)
      = -((Real.pi : ℂ) * ((Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2)) / (Real.pi : ℂ) := by ring
    _ = -((Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by rw [neg_div, mul_div_cancel_left₀ _ hpi]
    _ = -(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2 := by ring

/-- The Fourier transform of `polarCounterexampleVel` never vanishes on $\mathbb{R}^3 \setminus
\{0\}$. -/
theorem fourierIntegral_polarCounterexampleVel_ne_zero (ξ : Vec3) (hξ : ξ ≠ 0) :
    𝓕 (fun x ↦ vec3ToComplex (polarCounterexampleVel x)) ξ ≠ 0 := by
  have hop1_int : Integrable (fun x ↦ vec3ToComplex
      (symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D x)) :=
    (integrable_piLp_iff (q := 2)).mpr fun j ↦
      Complex.ofRealCLM.integrable_comp
        (integrable_symplecticOp1_coord _ integrable_fderiv_gaussianPotential3D j)
  have hop2_int : Integrable (fun x ↦ vec3ToComplex
      (symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D x)) :=
    (integrable_piLp_iff (q := 2)).mpr fun j ↦
      Complex.ofRealCLM.integrable_comp
        (integrable_symplecticOp2_coord _ integrable_fderiv_partialDeriv_gaussianPotential3D j)
  have hadd : 𝓕 (fun x ↦ vec3ToComplex (polarCounterexampleVel x)) ξ =
      𝓕 (fun x ↦ vec3ToComplex
        (symplecticOp1 (EuclideanSpace.single 2 1) gaussianPotential3D x)) ξ +
      𝓕 (fun x ↦ vec3ToComplex
        (symplecticOp2 (EuclideanSpace.single 0 1) gaussianPotential3D x)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
      ← integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hop1_int)
        ((Real.fourierIntegral_convergent_iff ξ).2 hop2_int)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← smul_add]
    congr 1
    apply euclidean3C_ext <;> simp [polarCounterexampleVel_apply]
  have hf1 := fourierIntegral_symplecticOp1_eq (EuclideanSpace.single 2 1)
    (contDiff_gaussianPotential3D.of_le (by norm_num)) integrable_gaussianPotential3D
    integrable_fderiv_gaussianPotential3D ξ
  have hf2 := fourierIntegral_symplecticOp2_eq (EuclideanSpace.single 0 1)
    (contDiff_gaussianPotential3D.of_le (by norm_num)) integrable_gaussianPotential3D
    integrable_fderiv_gaussianPotential3D integrable_fderiv_partialDeriv_gaussianPotential3D ξ
  intro hzero
  rw [hadd, hf1, hf2, fourierIntegral_gaussianPotential3D ξ] at hzero
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hzero
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) hzero
  have hc10 : crossVec3 (EuclideanSpace.single 2 (1 : ℝ)) ξ 0 = -ξ 1 := by
    simp
  have hc11 : crossVec3 (EuclideanSpace.single 2 (1 : ℝ)) ξ 1 = ξ 0 := by
    simp
  have hc20 : crossVec3 (crossVec3 (EuclideanSpace.single 0 (1 : ℝ)) ξ) ξ 0 =
      -(ξ 1 ^ 2 + ξ 2 ^ 2) := by
    simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      EuclideanSpace.single]
    simp; ring
  have hc21 : crossVec3 (crossVec3 (EuclideanSpace.single 0 (1 : ℝ)) ξ) ξ 1 = ξ 1 * ξ 0 := by
    simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      EuclideanSpace.single]
    simp
  simp only [PiLp.add_apply, PiLp.smul_apply, vec3ToComplex_apply, smul_eq_mul,
    PiLp.zero_apply, hc10, hc11, hc20, hc21] at h0 h1
  have h0_c : ((4 * Real.pi ^ 2 * Real.exp (-Real.pi * ‖ξ‖ ^ 2) *
      (ξ 1 ^ 2 + ξ 2 ^ 2) : ℝ) : ℂ) +
      ((-(2 * Real.pi * Real.exp (-Real.pi * ‖ξ‖ ^ 2) * ξ 1) : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← h0]; push_cast; ring
  have h1_c : ((-(4 * Real.pi ^ 2 * Real.exp (-Real.pi * ‖ξ‖ ^ 2) *
      (ξ 1 * ξ 0)) : ℝ) : ℂ) +
      ((2 * Real.pi * Real.exp (-Real.pi * ‖ξ‖ ^ 2) * ξ 0 : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← h1]; push_cast; ring
  have h0_re := congrArg Complex.re h0_c
  have h0_im := congrArg Complex.im h0_c
  have h1_im := congrArg Complex.im h1_c
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.zero_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    at h0_re h0_im h1_im
  have hpos1 : 2 * Real.pi * Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≠ 0 := by positivity
  have hpos2 : 4 * Real.pi ^ 2 * Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≠ 0 := by positivity
  have hξ1 : ξ 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h0_im)).resolve_left hpos1
  have hξ0 : ξ 0 = 0 := (mul_eq_zero.mp h1_im).resolve_left hpos1
  have hξ2sq : ξ 1 ^ 2 + ξ 2 ^ 2 = 0 := (mul_eq_zero.mp h0_re).resolve_left hpos2
  rw [hξ1, zero_pow two_ne_zero, zero_add] at hξ2sq
  have hξ2 : ξ 2 = 0 := sq_eq_zero_iff.mp hξ2sq
  exact hξ (by ext i; fin_cases i <;> assumption)

/-- **$L^1$-Fourier polar-axis obstruction for single-axis integrable potentials:** for every
nonzero vector $A \in \mathbb{R}^3$ and every pair of potentials $\varphi \in C^1 \cap W^{1,1}$
and $\psi \in C^2 \cap W^{2,1}$ on $\mathbb{R}^3$, the single-axis $(1,2)$-symplectic field
$\{A \times \nabla\}\varphi + \{(A \times \nabla) \times \nabla\}\psi$ cannot equal the smooth
divergence-free $W^{1,1}(\mathbb{R}^3)$ field `polarCounterexampleVel` everywhere on
$\mathbb{R}^3$, because its Fourier transform vanishes at $\xi = A \neq 0$ whereas
$\mathcal{F}(\text{polarCounterexampleVel})(A) \neq 0$. -/
theorem not_exists_integrable_symplecticRep12_gaussian (A : Vec3) (hA : A ≠ 0)
    (φ ψ : Vec3 → ℝ) (hφ : ContDiff ℝ 1 φ) (hφ_int : Integrable φ)
    (hφ_int1 : Integrable (fderiv ℝ φ)) (hψ : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ)
    (hψ_int1 : Integrable (fderiv ℝ ψ))
    (hψ_int2 : ∀ k : Fin 3, Integrable (fderiv ℝ (partialDeriv k ψ))) :
    ∃ x : Vec3, polarCounterexampleVel x ≠ symplecticOp1 A φ x + symplecticOp2 A ψ x := by
  by_contra hnot
  push Not at hnot
  have hfun : (fun x ↦ vec3ToComplex (polarCounterexampleVel x)) =
      fun x ↦ vec3ToComplex (symplecticOp1 A φ x + symplecticOp2 A ψ x) :=
    funext fun x ↦ congrArg vec3ToComplex (hnot x)
  have hF := congrFun (congrArg (fun f : Vec3 → EuclideanSpace ℂ (Fin 3) ↦ 𝓕 f) hfun) A
  rw [fourierIntegral_symplecticRep12_eq A hφ hφ_int hφ_int1 hψ hψ_int hψ_int1 hψ_int2 A,
    crossVec3_self, crossVec3_zero_left] at hF
  have hz : vec3ToComplex (0 : Vec3) = 0 := by ext i; simp
  rw [hz, smul_zero, smul_zero, add_zero] at hF
  exact fourierIntegral_polarCounterexampleVel_ne_zero A hA hF

end Papers.arxiv_2311_18308

end
