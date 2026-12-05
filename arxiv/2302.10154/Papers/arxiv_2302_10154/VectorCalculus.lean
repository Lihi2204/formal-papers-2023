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

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# 3D Euclidean Vector Calculus Primitives for Nonconservative Diffusions

Defines coordinate constructors and first- and second-order differential operators (`partialDeriv`,
`grad`, `div`, `curl`, `laplacian`, `vecLaplacian`, `cross`, `advect`) on
`EuclideanSpace ℝ (Fin 3)` together with the standard three-dimensional vector calculus
identities required for the Fokker-Planck, Lagrangian, and hydrodynamic analysis of
`arXiv:2302.10154v5`.

## Main declarations

- `Vec3`, `vec3`: canonical three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)` and its
  coordinate constructor.
- `partialDeriv`, `grad`, `div`, `curl`, `laplacian`, `vecLaplacian`, `cross`, `advect`:
  partial derivatives, gradient, divergence, curl, scalar/vector Laplacians, cross product, and
  convective derivative $(\vec{u}\cdot\vec{\nabla})\vec{v}$.
- `curl_grad_eq_zero`, `div_curl_eq_zero`: exactness of $\vec{\nabla}\times\vec{\nabla}\phi = 0$
  and $\vec{\nabla}\cdot(\vec{\nabla}\times\vec{F}) = 0$ for $C^2$ fields.
- `grad_normSq_half`, `vecLaplacian_eq_grad_div_sub_curl_curl`: vector identities decomposing
  $\frac{1}{2}\vec{\nabla}\|\vec{b}\|^2$ and $\Delta\vec{b}$.
- `div_smul_eq`, `laplacian_mul_eq`, `grad_log_eq`, `laplacian_log_eq`: product and logarithmic
  differential identities.

## Source correspondence

- `main.tex` (`arXiv:2302.10154v5`), Sections 1.3, 2, 3.1, and 7
  (Eqs. (7)–(24) and (96)–(129)).
-/

public section

namespace Papers.arxiv_2302_10154

/-- Canonical three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a vector in `Vec3` from its three Cartesian coordinates $(x, y, z)$. -/
noncomputable def vec3 (x y z : ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp]
theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl

@[simp]
theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl

@[simp]
theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

/-- Extensionality for `Vec3` in terms of its three Cartesian components. -/
theorem vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

@[simp]
theorem vec3_eta (u : Vec3) : vec3 (u 0) (u 1) (u 2) = u :=
  vec3_ext (vec3_apply_zero _ _ _) (vec3_apply_one _ _ _) (vec3_apply_two _ _ _)

@[simp]
theorem vec3_zero : vec3 0 0 0 = 0 :=
  vec3_ext (vec3_apply_zero 0 0 0) (vec3_apply_one 0 0 0) (vec3_apply_two 0 0 0)

@[simp]
theorem vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) :=
  vec3_ext (by simp) (by simp) (by simp)

@[simp]
theorem vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) :=
  vec3_ext (by simp) (by simp) (by simp)

@[simp]
theorem vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) :=
  vec3_ext (by simp) (by simp) (by simp)

@[simp]
theorem vec3_smul (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) :=
  vec3_ext (by simp) (by simp) (by simp)

@[simp]
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

theorem inner_eq_coord (u v : Vec3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  conv_lhs => rw [← vec3_eta u, ← vec3_eta v]
  exact inner_vec3 _ _ _ _ _ _

theorem normSq_eq_coord (u : Vec3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

@[simp]
theorem normSq_vec3 (x y z : ℝ) :
    ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [normSq_eq_coord]
  simp

/-- Standard basis vector $e_i \in \mathbb{R}^3$. -/
noncomputable def stdBasis (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i 1

@[simp]
theorem stdBasis_zero : stdBasis 0 = vec3 1 0 0 := by
  ext i; fin_cases i <;> simp [stdBasis, vec3]

@[simp]
theorem stdBasis_one : stdBasis 1 = vec3 0 1 0 := by
  ext i; fin_cases i <;> simp [stdBasis, vec3]

@[simp]
theorem stdBasis_two : stdBasis 2 = vec3 0 0 1 := by
  ext i; fin_cases i <;> simp [stdBasis, vec3]

theorem vec3_eq_sum_stdBasis (u : Vec3) :
    u = u 0 • stdBasis 0 + u 1 • stdBasis 1 + u 2 • stdBasis 2 := by
  apply vec3_ext <;> simp

/-- Partial derivative $\partial_i f(x)$ of a scalar field $f : \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def partialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (stdBasis i)

theorem partialDeriv_def (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    partialDeriv i f x = fderiv ℝ f x (stdBasis i) := by rfl

/-- Gradient $\vec{\nabla} f(x) = (\partial_0 f(x), \partial_1 f(x), \partial_2 f(x))$. -/
noncomputable def grad (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  vec3 (partialDeriv 0 f x) (partialDeriv 1 f x) (partialDeriv 2 f x)

@[simp]
theorem grad_apply_zero (f : Vec3 → ℝ) (x : Vec3) : grad f x 0 = partialDeriv 0 f x := by rfl

@[simp]
theorem grad_apply_one (f : Vec3 → ℝ) (x : Vec3) : grad f x 1 = partialDeriv 1 f x := by rfl

@[simp]
theorem grad_apply_two (f : Vec3 → ℝ) (x : Vec3) : grad f x 2 = partialDeriv 2 f x := by rfl

theorem grad_apply (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    grad f x i = partialDeriv i f x := by
  fin_cases i <;> rfl

/-- Divergence $\vec{\nabla}\cdot \vec{F}(x) = \sum_{i=0}^2 \partial_i F_i(x)$. -/
noncomputable def div (F : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partialDeriv 0 (fun y ↦ F y 0) x +
    partialDeriv 1 (fun y ↦ F y 1) x +
    partialDeriv 2 (fun y ↦ F y 2) x

theorem div_def (F : Vec3 → Vec3) (x : Vec3) :
    div F x = partialDeriv 0 (fun y ↦ F y 0) x +
      partialDeriv 1 (fun y ↦ F y 1) x +
      partialDeriv 2 (fun y ↦ F y 2) x := by rfl

/-- Three-dimensional curl
$\vec{\nabla}\times \vec{F} = (\partial_1 F_2 - \partial_2 F_1, \partial_2 F_0 - \partial_0 F_2,
\partial_0 F_1 - \partial_1 F_0)$. -/
noncomputable def curl (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  vec3
    (partialDeriv 1 (fun y ↦ F y 2) x - partialDeriv 2 (fun y ↦ F y 1) x)
    (partialDeriv 2 (fun y ↦ F y 0) x - partialDeriv 0 (fun y ↦ F y 2) x)
    (partialDeriv 0 (fun y ↦ F y 1) x - partialDeriv 1 (fun y ↦ F y 0) x)

@[simp]
theorem curl_apply_zero (F : Vec3 → Vec3) (x : Vec3) :
    curl F x 0 = partialDeriv 1 (fun y ↦ F y 2) x - partialDeriv 2 (fun y ↦ F y 1) x := by rfl

@[simp]
theorem curl_apply_one (F : Vec3 → Vec3) (x : Vec3) :
    curl F x 1 = partialDeriv 2 (fun y ↦ F y 0) x - partialDeriv 0 (fun y ↦ F y 2) x := by rfl

@[simp]
theorem curl_apply_two (F : Vec3 → Vec3) (x : Vec3) :
    curl F x 2 = partialDeriv 0 (fun y ↦ F y 1) x - partialDeriv 1 (fun y ↦ F y 0) x := by rfl

/-- Scalar Laplacian $\Delta f(x) = \sum_{i=0}^2 \partial_i^2 f(x)$. -/
noncomputable def laplacian (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  partialDeriv 0 (partialDeriv 0 f) x +
    partialDeriv 1 (partialDeriv 1 f) x +
    partialDeriv 2 (partialDeriv 2 f) x

theorem laplacian_def (f : Vec3 → ℝ) (x : Vec3) :
    laplacian f x = partialDeriv 0 (partialDeriv 0 f) x +
      partialDeriv 1 (partialDeriv 1 f) x +
      partialDeriv 2 (partialDeriv 2 f) x := by rfl

/-- Componentwise vector Laplacian
$\Delta \vec{F}(x) = (\Delta F_0(x), \Delta F_1(x), \Delta F_2(x))$. -/
noncomputable def vecLaplacian (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  vec3 (laplacian (fun y ↦ F y 0) x) (laplacian (fun y ↦ F y 1) x) (laplacian (fun y ↦ F y 2) x)

@[simp]
theorem vecLaplacian_apply_zero (F : Vec3 → Vec3) (x : Vec3) :
    vecLaplacian F x 0 = laplacian (fun y ↦ F y 0) x := by rfl

@[simp]
theorem vecLaplacian_apply_one (F : Vec3 → Vec3) (x : Vec3) :
    vecLaplacian F x 1 = laplacian (fun y ↦ F y 1) x := by rfl

@[simp]
theorem vecLaplacian_apply_two (F : Vec3 → Vec3) (x : Vec3) :
    vecLaplacian F x 2 = laplacian (fun y ↦ F y 2) x := by rfl

/-- Standard right-handed cross product $\vec{u} \times \vec{v}$ in $\mathbb{R}^3$. -/
noncomputable def cross (u v : Vec3) : Vec3 :=
  vec3
    (u 1 * v 2 - u 2 * v 1)
    (u 2 * v 0 - u 0 * v 2)
    (u 0 * v 1 - u 1 * v 0)

@[simp]
theorem cross_apply_zero (u v : Vec3) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp]
theorem cross_apply_one (u v : Vec3) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp]
theorem cross_apply_two (u v : Vec3) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Orthogonality of $\vec{v} \times \vec{B}$ to $\vec{v}$ (used in Section 3.1 following Eq. (20)
of `arXiv:2302.10154v5`). -/
theorem cross_self_dot_zero (v B : Vec3) : inner ℝ (cross v B) v = 0 := by
  rw [inner_eq_coord]
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

theorem cross_anticomm (u v : Vec3) : cross u v = -cross v u := by
  apply vec3_ext <;> simp <;> ring

/-- Convective / advective derivative $(\vec{u}\cdot\vec{\nabla})\vec{v}(x)$. -/
noncomputable def advect (u v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  vec3
    (inner ℝ (u x) (grad (fun y ↦ v y 0) x))
    (inner ℝ (u x) (grad (fun y ↦ v y 1) x))
    (inner ℝ (u x) (grad (fun y ↦ v y 2) x))

@[simp]
theorem advect_apply_zero (u v : Vec3 → Vec3) (x : Vec3) :
    advect u v x 0 = inner ℝ (u x) (grad (fun y ↦ v y 0) x) := by rfl

@[simp]
theorem advect_apply_one (u v : Vec3 → Vec3) (x : Vec3) :
    advect u v x 1 = inner ℝ (u x) (grad (fun y ↦ v y 1) x) := by rfl

@[simp]
theorem advect_apply_two (u v : Vec3 → Vec3) (x : Vec3) :
    advect u v x 2 = inner ℝ (u x) (grad (fun y ↦ v y 2) x) := by rfl

/-! ### Calculus Rules for Partial Derivatives -/

@[simp]
theorem partialDeriv_const (i : Fin 3) (c : ℝ) (x : Vec3) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

theorem partialDeriv_sub {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_sub hf hg]

theorem partialDeriv_neg (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  simp [partialDeriv, fderiv_fun_neg]

theorem partialDeriv_const_mul {i : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  have h : HasFDerivAt (fun y ↦ c • f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_smul c
  simp only [partialDeriv, ← smul_eq_mul, h.fderiv, smul_apply]

theorem partialDeriv_mul {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h : HasFDerivAt (fun y ↦ f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [partialDeriv, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialDeriv_sq {i : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  have h : (fun y ↦ f y ^ 2) = (fun y ↦ f y * f y) := by ext y; ring
  rw [h, partialDeriv_mul hf hf]
  ring

theorem partialDeriv_log {i : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hpos : f x ≠ 0) :
    partialDeriv i (fun y ↦ Real.log (f y)) x = partialDeriv i f x / f x := by
  have hcomp : HasFDerivAt (fun y ↦ Real.log (f y))
      ((f x)⁻¹ • fderiv ℝ f x) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hpos).comp_hasFDerivAt x hf.hasFDerivAt
  simp only [partialDeriv, hcomp.fderiv, smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Symmetry of mixed second partial derivatives (Clairaut/Schwarz theorem) for $C^2$ scalar
fields on $\mathbb{R}^3$. -/
theorem partialDeriv_comm {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hi : partialDeriv i (partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (stdBasis i) (stdBasis j) := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (stdBasis j)) ∘ (fderiv ℝ f)) x
        (stdBasis i) = _
    rw [fderiv_comp x (ContinuousLinearMap.differentiableAt _) hdiff]
    simp [ContinuousLinearMap.fderiv]
  have hj : partialDeriv j (partialDeriv i f) x =
      fderiv ℝ (fderiv ℝ f) x (stdBasis j) (stdBasis i) := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)) ∘ (fderiv ℝ f)) x
        (stdBasis j) = _
    rw [fderiv_comp x (ContinuousLinearMap.differentiableAt _) hdiff]
    simp [ContinuousLinearMap.fderiv]
  rw [hi, hj]
  exact hsym.eq (stdBasis i) (stdBasis j)

/-! ### Core 3D Vector Calculus Identities -/

/-- Exactness $\vec{\nabla}\times(\vec{\nabla}\phi) = \vec{0}$ for any $C^2$ scalar potential
$\phi : \mathbb{R}^3 \to \mathbb{R}$ (cf. Section 2, Remark 2, and Section 3.1, Remark 3, of
`arXiv:2302.10154v5`). -/
theorem curl_grad_eq_zero {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x) :
    curl (grad φ) x = 0 := by
  apply vec3_ext
  · simp [partialDeriv_comm hφ 1 2]
  · simp [partialDeriv_comm hφ 2 0]
  · simp [partialDeriv_comm hφ 0 1]

/-- Solenoidality $\vec{\nabla}\cdot(\vec{\nabla}\times\vec{F}) = 0$ for any $C^2$ vector field
$\vec{F} : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem div_curl_eq_zero {F : Vec3 → Vec3} {x : Vec3}
    (hF0 : ContDiffAt ℝ 2 (fun y ↦ F y 0) x)
    (hF1 : ContDiffAt ℝ 2 (fun y ↦ F y 1) x)
    (hF2 : ContDiffAt ℝ 2 (fun y ↦ F y 2) x) :
    div (curl F) x = 0 := by
  have hd01 : DifferentiableAt ℝ (partialDeriv 1 (fun y ↦ F y 2)) x :=
    ((hF2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd02 : DifferentiableAt ℝ (partialDeriv 2 (fun y ↦ F y 1)) x :=
    ((hF1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd12 : DifferentiableAt ℝ (partialDeriv 2 (fun y ↦ F y 0)) x :=
    ((hF0.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd10 : DifferentiableAt ℝ (partialDeriv 0 (fun y ↦ F y 2)) x :=
    ((hF2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd20 : DifferentiableAt ℝ (partialDeriv 0 (fun y ↦ F y 1)) x :=
    ((hF1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd21 : DifferentiableAt ℝ (partialDeriv 1 (fun y ↦ F y 0)) x :=
    ((hF0.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  simp only [div, curl_apply_zero, curl_apply_one, curl_apply_two,
    partialDeriv_sub hd01 hd02, partialDeriv_sub hd12 hd10, partialDeriv_sub hd20 hd21]
  rw [partialDeriv_comm hF2 0 1, partialDeriv_comm hF1 0 2, partialDeriv_comm hF0 1 2]
  ring

/-- Identity $\frac{1}{2}\vec{\nabla}\|\vec{b}\|^2 = (\vec{b}\cdot\vec{\nabla})\vec{b} +
\vec{b}\times(\vec{\nabla}\times\vec{b})$ for differentiable
$\vec{b} : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem grad_normSq_half {b : Vec3 → Vec3} {x : Vec3}
    (hb0 : DifferentiableAt ℝ (fun y ↦ b y 0) x)
    (hb1 : DifferentiableAt ℝ (fun y ↦ b y 1) x)
    (hb2 : DifferentiableAt ℝ (fun y ↦ b y 2) x) :
    (1 / 2 : ℝ) • grad (fun y ↦ ‖b y‖ ^ 2) x =
      advect b b x + cross (b x) (curl b x) := by
  have hnorm : (fun y ↦ ‖b y‖ ^ 2) =
      (fun y ↦ (b y 0) ^ 2 + (b y 1) ^ 2 + (b y 2) ^ 2) := by
    ext y; exact normSq_eq_coord (b y)
  have hpd (i : Fin 3) :
      partialDeriv i (fun y ↦ (b y 0) ^ 2 + (b y 1) ^ 2 + (b y 2) ^ 2) x =
        2 * b x 0 * partialDeriv i (fun y ↦ b y 0) x +
          2 * b x 1 * partialDeriv i (fun y ↦ b y 1) x +
          2 * b x 2 * partialDeriv i (fun y ↦ b y 2) x := by
    have h01 : DifferentiableAt ℝ (fun y ↦ (b y 0) ^ 2 + (b y 1) ^ 2) x :=
      (hb0.pow 2).add (hb1.pow 2)
    rw [partialDeriv_add (f := fun y ↦ (b y 0) ^ 2 + (b y 1) ^ 2) (g := fun y ↦ (b y 2) ^ 2)
        h01 (hb2.pow 2),
      partialDeriv_add (f := fun y ↦ (b y 0) ^ 2) (g := fun y ↦ (b y 1) ^ 2)
        (hb0.pow 2) (hb1.pow 2),
      partialDeriv_sq hb0, partialDeriv_sq hb1, partialDeriv_sq hb2]
  rw [hnorm]
  apply vec3_ext
  · rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, grad_apply_zero, hpd 0, advect_apply_zero,
      cross_apply_zero, curl_apply_one, curl_apply_two, inner_eq_coord, grad_apply_zero,
      grad_apply_one, grad_apply_two]
    ring
  · rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, grad_apply_one, hpd 1, advect_apply_one,
      cross_apply_one, curl_apply_zero, curl_apply_two, inner_eq_coord, grad_apply_zero,
      grad_apply_one, grad_apply_two]
    ring
  · rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, grad_apply_two, hpd 2, advect_apply_two,
      cross_apply_two, curl_apply_zero, curl_apply_one, inner_eq_coord, grad_apply_zero,
      grad_apply_one, grad_apply_two]
    ring

/-- Vector Laplacian identity
$\Delta \vec{b} = \vec{\nabla}(\vec{\nabla}\cdot\vec{b}) -
\vec{\nabla}\times(\vec{\nabla}\times\vec{b})$
for any $C^2$ vector field $\vec{b} : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem vecLaplacian_eq_grad_div_sub_curl_curl {b : Vec3 → Vec3} {x : Vec3}
    (hb0 : ContDiffAt ℝ 2 (fun y ↦ b y 0) x)
    (hb1 : ContDiffAt ℝ 2 (fun y ↦ b y 1) x)
    (hb2 : ContDiffAt ℝ 2 (fun y ↦ b y 2) x) :
    vecLaplacian b x = grad (div b) x - curl (curl b) x := by
  have hd (k l : Fin 3) :
      DifferentiableAt ℝ (partialDeriv k (fun y ↦ b y l)) x := by
    fin_cases l
    · exact ((hb0.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    · exact ((hb1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    · exact ((hb2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
  have hdiv : div b = fun y ↦
      partialDeriv 0 (fun z ↦ b z 0) y +
        partialDeriv 1 (fun z ↦ b z 1) y +
        partialDeriv 2 (fun z ↦ b z 2) y := by
    ext y; exact div_def b y
  have hdiv_d (k : Fin 3) :
      partialDeriv k (fun y ↦
        partialDeriv 0 (fun z ↦ b z 0) y +
          partialDeriv 1 (fun z ↦ b z 1) y +
          partialDeriv 2 (fun z ↦ b z 2) y) x =
        partialDeriv k (partialDeriv 0 (fun z ↦ b z 0)) x +
          partialDeriv k (partialDeriv 1 (fun z ↦ b z 1)) x +
          partialDeriv k (partialDeriv 2 (fun z ↦ b z 2)) x := by
    rw [partialDeriv_add
          (f := fun y ↦ partialDeriv 0 (fun z ↦ b z 0) y + partialDeriv 1 (fun z ↦ b z 1) y)
          (g := fun y ↦ partialDeriv 2 (fun z ↦ b z 2) y)
          ((hd 0 0).add (hd 1 1)) (hd 2 2),
        partialDeriv_add
          (f := fun y ↦ partialDeriv 0 (fun z ↦ b z 0) y)
          (g := fun y ↦ partialDeriv 1 (fun z ↦ b z 1) y)
          (hd 0 0) (hd 1 1)]
  have hcurl0 : (fun y ↦ curl b y 0) = fun y ↦
      partialDeriv 1 (fun z ↦ b z 2) y - partialDeriv 2 (fun z ↦ b z 1) y := by
    ext y; exact curl_apply_zero b y
  have hcurl1 : (fun y ↦ curl b y 1) = fun y ↦
      partialDeriv 2 (fun z ↦ b z 0) y - partialDeriv 0 (fun z ↦ b z 2) y := by
    ext y; exact curl_apply_one b y
  have hcurl2 : (fun y ↦ curl b y 2) = fun y ↦
      partialDeriv 0 (fun z ↦ b z 1) y - partialDeriv 1 (fun z ↦ b z 0) y := by
    ext y; exact curl_apply_two b y
  apply vec3_ext
  · rw [PiLp.sub_apply, vecLaplacian_apply_zero, laplacian_def, grad_apply_zero, hdiv, hdiv_d 0,
      curl_apply_zero, hcurl2, hcurl1,
      partialDeriv_sub (hd 0 1) (hd 1 0), partialDeriv_sub (hd 2 0) (hd 0 2),
      partialDeriv_comm hb1 0 1, partialDeriv_comm hb2 0 2]
    ring
  · rw [PiLp.sub_apply, vecLaplacian_apply_one, laplacian_def, grad_apply_one, hdiv, hdiv_d 1,
      curl_apply_one, hcurl0, hcurl2,
      partialDeriv_sub (hd 1 2) (hd 2 1), partialDeriv_sub (hd 0 1) (hd 1 0),
      partialDeriv_comm hb0 1 0, partialDeriv_comm hb2 1 2]
    ring
  · rw [PiLp.sub_apply, vecLaplacian_apply_two, laplacian_def, grad_apply_two, hdiv, hdiv_d 2,
      curl_apply_two, hcurl1, hcurl0,
      partialDeriv_sub (hd 2 0) (hd 0 2), partialDeriv_sub (hd 1 2) (hd 2 1),
      partialDeriv_comm hb0 2 0, partialDeriv_comm hb1 2 1]
    ring

/-- Product rule for divergence:
$\vec{\nabla}\cdot(\rho \vec{F}) = (\vec{\nabla}\cdot\vec{F})\rho + \vec{F}\cdot\vec{\nabla}\rho$.
-/
theorem div_smul_eq {ρ : Vec3 → ℝ} {F : Vec3 → Vec3} {x : Vec3}
    (hρ : DifferentiableAt ℝ ρ x)
    (hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (hF2 : DifferentiableAt ℝ (fun y ↦ F y 2) x) :
    div (fun y ↦ ρ y • F y) x =
      div F x * ρ x + inner ℝ (F x) (grad ρ x) := by
  have hc (i : Fin 3) : (fun y ↦ (ρ y • F y) i) = (fun y ↦ ρ y * F y i) := rfl
  simp only [div, hc, partialDeriv_mul hρ hF0, partialDeriv_mul hρ hF1, partialDeriv_mul hρ hF2,
    inner_eq_coord, grad_apply_zero, grad_apply_one, grad_apply_two]
  ring

/-- Product rule for the scalar Laplacian:
$\Delta(f g) = g\Delta f + 2\vec{\nabla}f\cdot\vec{\nabla}g + f\Delta g$. -/
theorem laplacian_mul_eq {f g : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y * g y) x =
      g x * laplacian f x + 2 * inner ℝ (grad f x) (grad g x) + f x * laplacian g x := by
  have h1f : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have h1g : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hdf (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i f) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdg (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i g) x :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hterm (i : Fin 3) :
      partialDeriv i (partialDeriv i (fun y ↦ f y * g y)) x =
        partialDeriv i (partialDeriv i f) x * g x +
          2 * partialDeriv i f x * partialDeriv i g x +
          f x * partialDeriv i (partialDeriv i g) x := by
    have heq : ∀ᶠ y in nhds x,
        partialDeriv i (fun z ↦ f z * g z) y =
          partialDeriv i f y * g y + f y * partialDeriv i g y := by
      have hnb1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
        (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
      have hnb2 : ∀ᶠ y in nhds x, DifferentiableAt ℝ g y :=
        (hg.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [hnb1, hnb2] with y hfy hgy
      exact partialDeriv_mul hfy hgy
    have heq' : fderiv ℝ (partialDeriv i (fun z ↦ f z * g z)) x =
        fderiv ℝ (fun y ↦ partialDeriv i f y * g y + f y * partialDeriv i g y) x :=
      Filter.EventuallyEq.fderiv_eq heq
    rw [partialDeriv_def, heq', ← partialDeriv_def,
      partialDeriv_add (f := fun y ↦ partialDeriv i f y * g y)
        (g := fun y ↦ f y * partialDeriv i g y) ((hdf i).mul h1g) (h1f.mul (hdg i)),
      partialDeriv_mul (hdf i) h1g, partialDeriv_mul h1f (hdg i)]
    ring
  simp only [laplacian, hterm 0, hterm 1, hterm 2, inner_eq_coord,
    grad_apply_zero, grad_apply_one, grad_apply_two]
  ring

/-- Gradient of $\ln\theta$ at a positive $C^1$ point:
$\vec{\nabla}(\ln\theta)(x) = \theta(x)^{-1}\vec{\nabla}\theta(x)$. -/
theorem grad_log_eq {θ : Vec3 → ℝ} {x : Vec3}
    (hθ : DifferentiableAt ℝ θ x) (hpos : θ x ≠ 0) :
    grad (fun y ↦ Real.log (θ y)) x = (θ x)⁻¹ • grad θ x := by
  apply vec3_ext
  · simp [partialDeriv_log hθ hpos, div_eq_inv_mul]
  · simp [partialDeriv_log hθ hpos, div_eq_inv_mul]
  · simp [partialDeriv_log hθ hpos, div_eq_inv_mul]

/-- Laplacian of $\ln\theta$ at a positive $C^2$ point:
$\Delta(\ln\theta)(x) = \frac{\Delta\theta(x)}{\theta(x)} -
\frac{\|\vec{\nabla}\theta(x)\|^2}{\theta(x)^2}$. -/
theorem laplacian_log_eq {θ : Vec3 → ℝ} {x : Vec3}
    (hθ : ContDiffAt ℝ 2 θ x) (hpos : θ x ≠ 0) :
    laplacian (fun y ↦ Real.log (θ y)) x =
      laplacian θ x / θ x - ‖grad θ x‖ ^ 2 / θ x ^ 2 := by
  have h1θ : DifferentiableAt ℝ θ x := hθ.differentiableAt (by norm_num)
  have hdθ (i : Fin 3) : DifferentiableAt ℝ (partialDeriv i θ) x :=
    ((hθ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hterm (i : Fin 3) :
      partialDeriv i (partialDeriv i (fun y ↦ Real.log (θ y))) x =
        partialDeriv i (partialDeriv i θ) x / θ x -
          (partialDeriv i θ x) ^ 2 / θ x ^ 2 := by
    have heq : ∀ᶠ y in nhds x,
        partialDeriv i (fun z ↦ Real.log (θ z)) y =
          partialDeriv i θ y * (θ y)⁻¹ := by
      have hnb1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ θ y :=
        (hθ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
      have hnb2 : ∀ᶠ y in nhds x, θ y ≠ 0 :=
        (h1θ.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hpos
      filter_upwards [hnb1, hnb2] with y hfy hpy
      rw [partialDeriv_log hfy hpy, div_eq_mul_inv]
    have heq' : fderiv ℝ (partialDeriv i (fun z ↦ Real.log (θ z))) x =
        fderiv ℝ (fun y ↦ partialDeriv i θ y * (θ y)⁻¹) x :=
      Filter.EventuallyEq.fderiv_eq heq
    have hinv : DifferentiableAt ℝ (fun y ↦ (θ y)⁻¹) x := h1θ.inv hpos
    have hinv_d : partialDeriv i (fun y ↦ (θ y)⁻¹) x = -partialDeriv i θ x / θ x ^ 2 := by
      have hi : HasFDerivAt (fun y ↦ (θ y)⁻¹) (-(θ x ^ 2)⁻¹ • fderiv ℝ θ x) x := by
        simpa [Function.comp_def] using (hasDerivAt_inv hpos).comp_hasFDerivAt x h1θ.hasFDerivAt
      simp only [partialDeriv, hi.fderiv, smul_apply, smul_eq_mul]
      field_simp [hpos]
    rw [partialDeriv_def, heq', ← partialDeriv_def, partialDeriv_mul (hdθ i) hinv, hinv_d]
    field_simp [hpos]
    ring
  simp only [laplacian, hterm 0, hterm 1, hterm 2, normSq_eq_coord,
    grad_apply_zero, grad_apply_one, grad_apply_two]
  ring

/-- Bridge theorem identifying coordinate `grad f x` with Mathlib's inner-product
`gradient f x` on `Vec3 = EuclideanSpace ℝ (Fin 3)` for any differentiable function `f`. -/
theorem grad_eq_gradient {f : Vec3 → ℝ} {x : Vec3} (hf : DifferentiableAt ℝ f x) :
    grad f x = gradient f x := by
  have hinner (i : Fin 3) : inner ℝ (gradient f x) (stdBasis i) = gradient f x i := by
    rw [inner_eq_coord]
    fin_cases i <;> simp
  apply vec3_ext
  · rw [grad_apply_zero, partialDeriv_def, hf.hasGradientAt.fderiv_apply, hinner 0]
  · rw [grad_apply_one, partialDeriv_def, hf.hasGradientAt.fderiv_apply, hinner 1]
  · rw [grad_apply_two, partialDeriv_def, hf.hasGradientAt.fderiv_apply, hinner 2]

/-- Bridge theorem identifying coordinate `laplacian f x` with Mathlib/TauCeti's
`Laplacian.laplacian f x` on `Vec3 = EuclideanSpace ℝ (Fin 3)` for any $C^2$ function `f`. -/
theorem laplacian_eq_mathlib {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) :
    laplacian f x = Laplacian.laplacian f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hb (i : Fin 3) : EuclideanSpace.basisFun (Fin 3) ℝ i = stdBasis i := by
    ext j
    simp [EuclideanSpace.basisFun_apply, stdBasis]
  have hpd (i : Fin 3) : partialDeriv i f = fun y ↦ fderiv ℝ f y (stdBasis i) :=
    funext (partialDeriv_def i f)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hd,
    Fin.sum_univ_three, laplacian_def]
  simp only [hb, partialDeriv_def, hpd]

end Papers.arxiv_2302_10154
