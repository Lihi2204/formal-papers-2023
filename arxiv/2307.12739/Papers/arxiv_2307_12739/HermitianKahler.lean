module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Hamidine, Mahamane Saminou Ali,
   "Riemann-Poisson and K\"ahler-Poisson complex manifolds and structures", arXiv:2307.12739v1,
   https://arxiv.org/abs/2307.12739v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.Complex.KahlerPotential
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Complex.Complexification
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Hermitian and Kähler Structures on Complex Manifolds

Formalization of Section 4 (lines 398--468) of Hamidine and Ali,
*Riemann-Poisson and Kähler-Poisson complex manifolds and structures* (`arXiv:2307.12739`):

- **Lemma 4.1 (`\label{LemH}`)** and $h = h_1 + h_2$ splitting on $T^{1,0} \oplus T^{0,1}$:
  $J$-invariance of sesquilinear/Hermitian forms (coordinate-free and for Hermitian matrices $H$
  on $\mathbb{C}^n$), equivalence of $J_{\mathbb{C}}$-invariance with vanishing on cross-terms,
  induced real symmetric bilinear form $g(u, v) = \mathrm{Re}\, h(u, v)$, and fundamental $2$-form
  $\omega(u, v) = g(i u, v) = -g(u, i v)$.
- **Remark 4.1**: $h(u, v) = g(u, v) + i\, g(u, i v) = g(u, v) - i\, \omega(u, v)$ and local
  $(1,1)$-form identity
  $\omega(u, v) = \frac{i}{2} \sum_{j,k} H_{jk}(u_j \bar{v}_k - v_j \bar{u}_k)$.
- **Proposition 4.1 (`\label{Prop}`)**: Algebraic compatibility of $(g, \omega, J)$, musical
  isomorphism uniqueness $g(J v, w) = \omega(v, w)$, converse from symmetry and
  positive-definiteness of $\omega(\cdot, J\cdot)$, and the manifold Kähler criterion
  (`SmoothTwoForm.IsKahler`).
- **Theorem 4.1 (refutation, non-vacuity, and sharp $n = 1$ case)**: Using the canonical
  `TauCeti.SmoothTwoForm.IsHermitian` carrier, we give non-vacuity witnesses on $\mathbb{C}$ and
  $\mathbb{C}^2$ (`hermitian_nonvacuity_witnesses`), disprove Theorem 4.1 on
  $\mathbb{C} \times \mathbb{C}$ via `TauCeti.complexTwoSpaceNonKahlerHermitianForm`
  (`theorem_4_1_hermitian_not_kahler`), and prove the sharp $n = 1$ positive theorem
  (`isKahler_of_isHermitian_dim_one`, `isKahler_iff_isHermitian_dim_one`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_12739

open scoped Manifold ContDiff TensorProduct ComplexConjugate ComplexOrder Matrix
  TauCeti.ComplexManifold
open TauCeti

/-! ### Lemma 4.1 and Remark 4.1: Hermitian Forms, Induced Metric and 2-Form, and Splitting -/

section SesquilinearAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **Lemma 4.1 (coordinate-free)**: Every sesquilinear form $h : E \times E \to \mathbb{C}$ is
$J$-invariant: $h(i u, i v) = h(u, v)$. -/
theorem sesquilinear_J_invariant (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    h (Complex.I • u) (Complex.I • v) = h u v := by
  rw [map_smul h, LinearMap.smul_apply, map_smulₛₗ, Complex.conj_I, smul_eq_mul, smul_eq_mul]
  calc Complex.I * (-Complex.I * h u v) = -(Complex.I * Complex.I) * h u v := by ring
    _ = h u v := by simp [Complex.I_mul_I]

/-- The real bilinear form $g(u, v) = \mathrm{Re}\, h(u, v)$ induced by a sesquilinear form $h$. -/
noncomputable def hermitianRealMetric (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v ↦ (h u v).re)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, Complex.add_re])
    (fun c u v ↦ by
      rw [← Complex.coe_smul c u, map_smul h, LinearMap.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [map_add, Complex.add_re])
    (fun c u v ↦ by
      rw [← Complex.coe_smul c v, map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul])

/-- Pointwise evaluation of `hermitianRealMetric`. -/
@[simp]
theorem hermitianRealMetric_apply (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    hermitianRealMetric h u v = (h u v).re := by rfl

/-- Half-sum formula (`main.tex:437`): $g(u, v) = \frac{1}{2}(h(u, v) + \overline{h(u, v)})$. -/
theorem hermitianRealMetric_eq_half_add_star (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    (hermitianRealMetric h u v : ℂ) = (h u v + star (h u v)) / 2 := by
  simp only [hermitianRealMetric_apply, Complex.star_def, Complex.add_conj, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

/-- If $h$ is conjugate-symmetric, then `hermitianRealMetric h` is symmetric. -/
theorem hermitianRealMetric_isSymm (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
    (hsym : ∀ u v, star (h u v) = h v u) : (hermitianRealMetric h).IsSymm :=
  ⟨fun u v ↦ by
    have hvu : (h v u).re = (star (h u v)).re := congrArg Complex.re (hsym u v).symm
    simpa only [hermitianRealMetric_apply, Complex.star_def, Complex.conj_re] using hvu.symm⟩

/-- `hermitianRealMetric h` is $J$-invariant: $g(i u, i v) = g(u, v)$. -/
theorem hermitianRealMetric_J_invariant (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    hermitianRealMetric h (Complex.I • u) (Complex.I • v) = hermitianRealMetric h u v := by
  simp only [hermitianRealMetric_apply, sesquilinear_J_invariant]

/-- Fundamental $2$-form $\omega(u, v) = g(i u, v)$ matching Proposition 4.1 (`g(X,Y) = ω(X,JY)`,
`ω(X,Y) = g(JX,Y)`). -/
noncomputable def hermitianFundamentalForm (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v ↦ hermitianRealMetric h (Complex.I • u) v)
    (fun _ _ _ ↦ by simp only [smul_add, map_add, LinearMap.add_apply])
    (fun c u v ↦ by rw [smul_comm Complex.I c u, map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

/-- Pointwise evaluation of `hermitianFundamentalForm`. -/
@[simp]
theorem hermitianFundamentalForm_apply (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    hermitianFundamentalForm h u v = hermitianRealMetric h (Complex.I • u) v := by rfl

/-- Imaginary-part formula: $\omega(u, v) = -\mathrm{Im}\, h(u, v)$. -/
theorem hermitianFundamentalForm_eq_neg_im (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    hermitianFundamentalForm h u v = -(h u v).im := by
  rw [hermitianFundamentalForm_apply, hermitianRealMetric_apply, map_smul h,
    LinearMap.smul_apply, smul_eq_mul, Complex.I_mul_re]

/-- Relation with `main.tex:439` ($g(u, i v) = \mathrm{Im}\, h(u, v)$):
$\omega(u, v) = -g(u, i v)$. -/
theorem hermitianFundamentalForm_eq_neg_right (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    hermitianFundamentalForm h u v = -hermitianRealMetric h u (Complex.I • v) := by
  rw [hermitianFundamentalForm_eq_neg_im, hermitianRealMetric_apply, map_smulₛₗ,
    Complex.conj_I, smul_eq_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

/-- Compatibility identity: $\omega(u, i v) = g(u, v)$. -/
theorem hermitianFundamentalForm_apply_I_right (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    hermitianFundamentalForm h u (Complex.I • v) = hermitianRealMetric h u v := by
  rw [hermitianFundamentalForm_apply, hermitianRealMetric_J_invariant]

/-- For a conjugate-symmetric sesquilinear form $h$, `hermitianFundamentalForm h` is alternating. -/
theorem hermitianFundamentalForm_isAlt (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
    (hsym : ∀ u v, star (h u v) = h v u) : (hermitianFundamentalForm h).IsAlt := fun u ↦ by
  rw [hermitianFundamentalForm_eq_neg_im]
  have him : -(h u u).im = (h u u).im := by
    simpa only [Complex.star_def, Complex.conj_im] using congrArg Complex.im (hsym u u)
  linarith

/-- `hermitianFundamentalForm h` is $J$-invariant: $\omega(i u, i v) = \omega(u, v)$. -/
theorem hermitianFundamentalForm_J_invariant (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    hermitianFundamentalForm h (Complex.I • u) (Complex.I • v) =
      hermitianFundamentalForm h u v := by
  simp only [hermitianFundamentalForm_eq_neg_im, sesquilinear_J_invariant]

/-- **Remark 4.1 (`main.tex:443-446`)**: $h(u, v) = g(u, v) + i\, g(u, i v)$. -/
theorem remark_4_1_hermitian_decomp_right (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    h u v = (hermitianRealMetric h u v : ℂ) +
      Complex.I * (hermitianRealMetric h u (Complex.I • v) : ℂ) := by
  have him : hermitianRealMetric h u (Complex.I • v) = (h u v).im := by
    have h1 := hermitianFundamentalForm_eq_neg_right h u v
    rw [hermitianFundamentalForm_eq_neg_im] at h1; linarith
  rw [hermitianRealMetric_apply, him]
  calc h u v = (h u v).re + (h u v).im * Complex.I := (Complex.re_add_im (h u v)).symm
    _ = (h u v).re + Complex.I * (h u v).im := by ring

/-- **Remark 4.1 (Proposition 4.1 sign)**: $h(u, v) = g(u, v) - i\, \omega(u, v)$. -/
theorem remark_4_1_hermitian_decomp_fundamental (h : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) :
    h u v = (hermitianRealMetric h u v : ℂ) -
      Complex.I * (hermitianFundamentalForm h u v : ℂ) := by
  rw [remark_4_1_hermitian_decomp_right, hermitianFundamentalForm_eq_neg_right]; push_cast; ring

end SesquilinearAlgebra

section MatrixHermitian

variable {n : ℕ}

/-- Sesquilinear form on $\mathbb{C}^n$ (`main.tex:401`):
$h(u, v) = \sum_{j, k} H_{jk} u_j \overline{v_k}$. -/
noncomputable def matrixHermitianForm (H : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ ∑ j : Fin n, ∑ k : Fin n, H j k * u j * star (v k)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring }
  map_add' _ _ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Pointwise evaluation of `matrixHermitianForm`. -/
@[simp]
theorem matrixHermitianForm_apply (H : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    matrixHermitianForm H u v = ∑ j : Fin n, ∑ k : Fin n, H j k * u j * star (v k) := by rfl

/-- Conjugate symmetry of `matrixHermitianForm H` when `H` is Hermitian. -/
theorem matrixHermitianForm_conj_symm {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (u v : Fin n → ℂ) : star (matrixHermitianForm H u v) = matrixHermitianForm H v u := by
  simp only [matrixHermitianForm_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : star (H j k) = H k j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH k) j
  rw [hjk]; ring

/-- **Lemma 4.1 (local coordinates on $\mathbb{C}^n$)**: `matrixHermitianForm H` is $J$-invariant.
-/
theorem lemma_4_1_matrixHermitianForm_J_invariant (H : Matrix (Fin n) (Fin n) ℂ)
    (u v : Fin n → ℂ) :
    matrixHermitianForm H (Complex.I • u) (Complex.I • v) = matrixHermitianForm H u v :=
  sesquilinear_J_invariant (matrixHermitianForm H) u v

/-- When $H$ is positive-definite, the induced real symmetric form $g$ is positive-definite. -/
theorem hermitianRealMetric_matrixHermitianForm_posDef {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) : (hermitianRealMetric (matrixHermitianForm H)).toQuadraticMap.PosDef := by
  rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
  intro u hu
  have hsu : star u ≠ 0 := fun h0 ↦ hu (by simpa using congrArg star h0)
  have hpos := hH.re_dotProduct_pos hsu
  have heq : star (star u) ⬝ᵥ (H *ᵥ star u) = matrixHermitianForm H u u := by
    simp only [star_star, dotProduct, Matrix.mulVec, Pi.star_apply, matrixHermitianForm_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
  simpa only [RCLike.re_to_complex, heq, hermitianRealMetric_apply] using hpos

/-- When $H$ is positive-definite, $\omega(u, i u) = g(u, u) > 0$ for every $u \ne 0$. -/
theorem hermitianFundamentalForm_matrixHermitianForm_tames {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) {u : Fin n → ℂ} (hu : u ≠ 0) :
    0 < hermitianFundamentalForm (matrixHermitianForm H) u (Complex.I • u) := by
  rw [hermitianFundamentalForm_apply_I_right]
  exact (LinearMap.BilinForm.posDef_toQuadraticMap_iff _).mp
    (hermitianRealMetric_matrixHermitianForm_posDef hH) u hu

/-- Local $(1,1)$-form expression (`main.tex:441`):
$\omega(u, v) = \frac{i}{2} \sum_{j, k} H_{jk} (u_j \overline{v_k} - v_j \overline{u_k})$. -/
theorem hermitianFundamentalForm_matrixHermitianForm_eq_local {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (u v : Fin n → ℂ) :
    (hermitianFundamentalForm (matrixHermitianForm H) u v : ℂ) =
      (Complex.I / 2) *
        ∑ j : Fin n, ∑ k : Fin n, H j k * (u j * star (v k) - v j * star (u k)) := by
  have hsum : ∑ j : Fin n, ∑ k : Fin n, H j k * (u j * star (v k) - v j * star (u k)) =
      matrixHermitianForm H u v - matrixHermitianForm H v u := by
    simp only [matrixHermitianForm_apply, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [hsum, ← matrixHermitianForm_conj_symm hH u v, Complex.star_def, Complex.sub_conj,
    hermitianFundamentalForm_eq_neg_im, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  calc -((matrixHermitianForm H u v).im : ℂ)
        = (Complex.I * Complex.I) * (matrixHermitianForm H u v).im := by simp [Complex.I_mul_I]
    _ = (Complex.I / 2) * (2 * (matrixHermitianForm H u v).im * Complex.I) := by ring

end MatrixHermitian

section ComplexifiedSplitting

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Projection onto $T^{1,0} = \ker(J_{\mathbb{C}} - i\,\mathrm{id})$:
$P_{1,0}(z) = \frac{1}{2}(z - i J_{\mathbb{C}} z)$. -/
noncomputable def projOneZero (J : AlmostComplexStructure V) : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
  (2 : ℂ)⁻¹ • (LinearMap.id - Complex.I • J.toLinearMap.baseChange ℂ)

/-- Projection onto $T^{0,1} = \ker(J_{\mathbb{C}} + i\,\mathrm{id})$:
$P_{0,1}(z) = \frac{1}{2}(z + i J_{\mathbb{C}} z)$. -/
noncomputable def projZeroOne (J : AlmostComplexStructure V) : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
  (2 : ℂ)⁻¹ • (LinearMap.id + Complex.I • J.toLinearMap.baseChange ℂ)

/-- Pointwise evaluation of `projOneZero`. -/
@[simp]
theorem projOneZero_apply (J : AlmostComplexStructure V) (z : ℂ ⊗[ℝ] V) :
    projOneZero J z = (2 : ℂ)⁻¹ • (z - Complex.I • J.toLinearMap.baseChange ℂ z) := by rfl

/-- Pointwise evaluation of `projZeroOne`. -/
@[simp]
theorem projZeroOne_apply (J : AlmostComplexStructure V) (z : ℂ ⊗[ℝ] V) :
    projZeroOne J z = (2 : ℂ)⁻¹ • (z + Complex.I • J.toLinearMap.baseChange ℂ z) := by rfl

/-- Resolution of the identity: $P_{1,0}(z) + P_{0,1}(z) = z$. -/
theorem projOneZero_add_projZeroOne (J : AlmostComplexStructure V) (z : ℂ ⊗[ℝ] V) :
    projOneZero J z + projZeroOne J z = z := by
  simp only [projOneZero_apply, projZeroOne_apply]; module

/-- On real vectors $1 \otimes v$, `projOneZero` agrees with `J.holomorphicPart`. -/
theorem projOneZero_one_tmul (J : AlmostComplexStructure V) (v : V) :
    projOneZero J ((1 : ℂ) ⊗ₜ[ℝ] v) = J.holomorphicPart v := by
  simp [projOneZero_apply, AlmostComplexStructure.holomorphicPart_apply]

/-- On real vectors $1 \otimes v$, `projZeroOne` agrees with `J.antiholomorphicPart`. -/
theorem projZeroOne_one_tmul (J : AlmostComplexStructure V) (v : V) :
    projZeroOne J ((1 : ℂ) ⊗ₜ[ℝ] v) = J.antiholomorphicPart v := by
  simp [projZeroOne_apply, AlmostComplexStructure.antiholomorphicPart_apply]

/-- The image of `projOneZero J` lies in the $+i$-eigenspace $T^{1,0}$. -/
theorem projOneZero_mem_eigenspace_I (J : AlmostComplexStructure V) (z : ℂ ⊗[ℝ] V) :
    projOneZero J z ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I := by
  rw [Module.End.mem_eigenspace_iff]
  have hsq : J.toLinearMap.baseChange ℂ (J.toLinearMap.baseChange ℂ z) = -z := by
    simpa using LinearMap.congr_fun J.baseChange_comp_self z
  have hI : Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ := by
    calc Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ * (Complex.I * Complex.I) := by ring
      _ = -(2 : ℂ)⁻¹ := by simp [Complex.I_mul_I]
  simp only [projOneZero_apply, map_smul, map_sub, hsq, smul_sub, smul_smul, smul_neg,
    sub_neg_eq_add]
  rw [show Complex.I * (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * Complex.I by ring, hI, neg_smul,
    sub_neg_eq_add, add_comm]

/-- The image of `projZeroOne J` lies in the $-i$-eigenspace $T^{0,1}$. -/
theorem projZeroOne_mem_eigenspace_neg_I (J : AlmostComplexStructure V) (z : ℂ ⊗[ℝ] V) :
    projZeroOne J z ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I) := by
  rw [Module.End.mem_eigenspace_iff]
  have hsq : J.toLinearMap.baseChange ℂ (J.toLinearMap.baseChange ℂ z) = -z := by
    simpa using LinearMap.congr_fun J.baseChange_comp_self z
  have hI : (-Complex.I) * ((2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
    calc (-Complex.I) * ((2 : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ * (Complex.I * Complex.I) := by ring
      _ = (2 : ℂ)⁻¹ := by simp [Complex.I_mul_I]
  simp only [projZeroOne_apply, map_smul, map_add, hsq, smul_add, smul_smul, smul_neg]
  rw [show (-Complex.I) * (2 : ℂ)⁻¹ = -((2 : ℂ)⁻¹ * Complex.I) by ring, hI, neg_smul, add_comm]

/-- **Lemma 4.1 (complexified $T^{1,0} \oplus T^{0,1}$ equivalence, `main.tex:411-431`)**:
A sesquilinear form $h$ on $\mathbb{C} \otimes_{\mathbb{R}} V$ is $J_{\mathbb{C}}$-invariant iff
it vanishes on $T^{1,0} \times T^{0,1}$ and $T^{0,1} \times T^{1,0}$. -/
theorem lemma_4_1_complexified_J_invariant_iff_vanish_cross
    (J : AlmostComplexStructure V) (h : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ⋆[ℂ] ℂ) :
    (∀ z w, h (J.toLinearMap.baseChange ℂ z) (J.toLinearMap.baseChange ℂ w) = h z w) ↔
      (∀ z₁ ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I,
        ∀ w₂ ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I), h z₁ w₂ = 0) ∧
      (∀ z₂ ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I),
        ∀ w₁ ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I, h z₂ w₁ = 0) := by
  constructor
  · intro hinv
    refine ⟨fun z₁ hz₁ w₂ hw₂ ↦ ?_, fun z₂ hz₂ w₁ hw₁ ↦ ?_⟩
    · have h1 := hinv z₁ w₂
      rw [Module.End.mem_eigenspace_iff.mp hz₁, Module.End.mem_eigenspace_iff.mp hw₂,
        map_smul h, LinearMap.smul_apply, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg,
        smul_eq_mul, smul_eq_mul] at h1
      have hneg : -h z₁ w₂ = h z₁ w₂ := by
        calc -h z₁ w₂ = (Complex.I * Complex.I) * h z₁ w₂ := by simp [Complex.I_mul_I]
          _ = Complex.I * (Complex.I * h z₁ w₂) := by ring
          _ = h z₁ w₂ := h1
      exact (mul_eq_zero.mp (show (2 : ℂ) * h z₁ w₂ = 0 by linear_combination -hneg)).resolve_left
        two_ne_zero
    · have h1 := hinv z₂ w₁
      rw [Module.End.mem_eigenspace_iff.mp hz₂, Module.End.mem_eigenspace_iff.mp hw₁,
        map_smul h, LinearMap.smul_apply, map_smulₛₗ, Complex.conj_I,
        smul_eq_mul, smul_eq_mul] at h1
      have hneg : -h z₂ w₁ = h z₂ w₁ := by
        calc -h z₂ w₁ = (Complex.I * Complex.I) * h z₂ w₁ := by simp [Complex.I_mul_I]
          _ = -Complex.I * (-Complex.I * h z₂ w₁) := by ring
          _ = h z₂ w₁ := h1
      exact (mul_eq_zero.mp (show (2 : ℂ) * h z₂ w₁ = 0 by linear_combination -hneg)).resolve_left
        two_ne_zero
  · rintro ⟨h12, h21⟩ z w
    have hz := (projOneZero_add_projZeroOne J z).symm
    have hw := (projOneZero_add_projZeroOne J w).symm
    have hz1 := Module.End.mem_eigenspace_iff.mp (projOneZero_mem_eigenspace_I J z)
    have hz2 := Module.End.mem_eigenspace_iff.mp (projZeroOne_mem_eigenspace_neg_I J z)
    have hw1 := Module.End.mem_eigenspace_iff.mp (projOneZero_mem_eigenspace_I J w)
    have hw2 := Module.End.mem_eigenspace_iff.mp (projZeroOne_mem_eigenspace_neg_I J w)
    have hcross1 :=
      h12 _ (projOneZero_mem_eigenspace_I J z) _ (projZeroOne_mem_eigenspace_neg_I J w)
    have hcross2 :=
      h21 _ (projZeroOne_mem_eigenspace_neg_I J z) _ (projOneZero_mem_eigenspace_I J w)
    conv_lhs => rw [hz, hw]
    conv_rhs => rw [hz, hw]
    simp only [map_add, LinearMap.add_apply, hz1, hz2, hw1, hw2, map_smul h, LinearMap.smul_apply,
      map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_eq_mul, hcross1, hcross2, mul_zero,
      add_zero, zero_add]
    have hI2 : -(Complex.I * Complex.I) = (1 : ℂ) := by simp [Complex.I_mul_I]
    calc -Complex.I * (Complex.I * h (projOneZero J z) (projOneZero J w)) +
            Complex.I * (-Complex.I * h (projZeroOne J z) (projZeroOne J w))
        = (-(Complex.I * Complex.I)) * h (projOneZero J z) (projOneZero J w) +
            (-(Complex.I * Complex.I)) * h (projZeroOne J z) (projZeroOne J w) := by ring
      _ = h (projOneZero J z) (projOneZero J w) + h (projZeroOne J z) (projZeroOne J w) := by
          rw [hI2, one_mul, one_mul]

/-- **$T^{1,0} \oplus T^{0,1}$ splitting $h = h_1 + h_2$ (`main.tex:433-434`)**: Every
$J_{\mathbb{C}}$-invariant sesquilinear form splits on $T^{1,0} \oplus T^{0,1}$. -/
theorem hermitian_split_oneZero_zeroOne (J : AlmostComplexStructure V)
    (h : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ⋆[ℂ] ℂ)
    (hinv : ∀ z w, h (J.toLinearMap.baseChange ℂ z) (J.toLinearMap.baseChange ℂ w) = h z w)
    (z w : ℂ ⊗[ℝ] V) :
    h z w = h (projOneZero J z) (projOneZero J w) + h (projZeroOne J z) (projZeroOne J w) := by
  obtain ⟨h12, h21⟩ := (lemma_4_1_complexified_J_invariant_iff_vanish_cross J h).mp hinv
  conv_lhs => rw [(projOneZero_add_projZeroOne J z).symm, (projOneZero_add_projZeroOne J w).symm]
  simp only [map_add, LinearMap.add_apply,
    h12 _ (projOneZero_mem_eigenspace_I J z) _ (projZeroOne_mem_eigenspace_neg_I J w),
    h21 _ (projZeroOne_mem_eigenspace_neg_I J z) _ (projOneZero_mem_eigenspace_I J w),
    add_zero, zero_add]

/-- Specialization of $h = h_1 + h_2$ to real vectors $u, v \in V$. -/
theorem hermitian_split_real_vectors (J : AlmostComplexStructure V)
    (h : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ⋆[ℂ] ℂ)
    (hinv : ∀ z w, h (J.toLinearMap.baseChange ℂ z) (J.toLinearMap.baseChange ℂ w) = h z w)
    (u v : V) :
    h ((1 : ℂ) ⊗ₜ[ℝ] u) ((1 : ℂ) ⊗ₜ[ℝ] v) =
      h (J.holomorphicPart u) (J.holomorphicPart v) +
        h (J.antiholomorphicPart u) (J.antiholomorphicPart v) := by
  simpa only [projOneZero_one_tmul, projZeroOne_one_tmul] using
    hermitian_split_oneZero_zeroOne J h hinv ((1 : ℂ) ⊗ₜ[ℝ] u) ((1 : ℂ) ⊗ₜ[ℝ] v)

end ComplexifiedSplitting

/-! ### Proposition 4.1: Compatibility Characterization and Kähler Criterion -/

section Proposition41

section AlgebraicCompatibility

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Proposition 4.1 (algebraic compatibility relations, `main.tex:453-459`)**:
If $\sigma$ and $J$ are compatible and $g = \sigma(\cdot, J\cdot)$, then $g(v, w) = \sigma(v, J w)$,
$\sigma(v, w) = g(J v, w)$, and $g$ is symmetric, $J$-invariant, and positive-definite. -/
theorem compatible_triple_relations {σ : SymplecticForm V} {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V}
    (hcomp : σ.Compatible J) (hg : g = σ.associatedBilinForm J) :
    (∀ v w, g v w = σ v (J w)) ∧ (∀ v w, σ v w = g (J v) w) ∧
      g.IsSymm ∧ (∀ v w, g (J v) (J w) = g v w) ∧ g.toQuadraticMap.PosDef := by
  subst hg
  refine ⟨fun v w ↦ σ.associatedBilinForm_apply J v w, fun v w ↦ ?_,
    hcomp.associatedBilinForm_isSymm, fun v w ↦ ?_, hcomp.positive⟩
  · rw [σ.associatedBilinForm_apply, hcomp.invariant_apply]
  · rw [σ.associatedBilinForm_apply, σ.associatedBilinForm_apply, hcomp.invariant_apply]

/-- **Proposition 4.1 (musical-isomorphism uniqueness, `main.tex:457`)**:
$J$ is the unique $\mathbb{R}$-linear endomorphism satisfying $g(L v, w) = \sigma(v, w)$
($J = \sharp_g^{-1} \circ \sharp_\sigma$). -/
theorem musical_isomorphism_unique {σ : SymplecticForm V} {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V}
    (hcomp : σ.Compatible J) (hg : g = σ.associatedBilinForm J) (L : V →ₗ[ℝ] V) :
    (∀ v w, g (L v) w = σ v w) ↔ L = J.toLinearMap := by
  subst hg
  constructor
  · intro hL; ext v
    have hsep := (σ.associatedBilinForm_nondegenerate J).1
    exact sub_eq_zero.mp (hsep (L v - J v) fun w ↦ by
      rw [map_sub, LinearMap.sub_apply, hL v w, σ.associatedBilinForm_apply,
        hcomp.invariant_apply, sub_self])
  · rintro rfl v w; rw [σ.associatedBilinForm_apply]; exact hcomp.invariant_apply v w

/-- **Proposition 4.1 (converse, `main.tex:459`)**: If $\sigma(\cdot, J\cdot)$ is symmetric and
positive-definite, then $\sigma$ and $J$ are compatible. -/
theorem compatible_of_associatedBilinForm_isSymm_posDef {σ : SymplecticForm V}
    {J : AlmostComplexStructure V}
    (hsym : (σ.associatedBilinForm J).IsSymm)
    (hpos : (σ.associatedBilinForm J).toQuadraticMap.PosDef) : σ.Compatible J := by
  refine ⟨?_, hpos⟩
  rw [SymplecticForm.invariant_iff]
  intro v w
  have hswap : σ (J v) (J w) = σ w (J (J v)) := by
    simpa only [SymplecticForm.associatedBilinForm_apply] using hsym.eq (J v) w
  rw [hswap, J.apply_apply]
  change σ.toBilinForm w (-v) = σ.toBilinForm v w
  rw [map_neg]; exact σ.neg_eq w v

/-- Compatibility equivalence in terms of $g = \sigma(\cdot, J\cdot)$ (`main.tex:459`). -/
theorem compatible_iff_associatedBilinForm_isSymm_posDef (σ : SymplecticForm V)
    (J : AlmostComplexStructure V) :
    σ.Compatible J ↔
      (σ.associatedBilinForm J).IsSymm ∧ (σ.associatedBilinForm J).toQuadraticMap.PosDef :=
  ⟨fun h ↦ ⟨h.associatedBilinForm_isSymm, h.positive⟩,
    fun ⟨hsym, hpos⟩ ↦ compatible_of_associatedBilinForm_isSymm_posDef hsym hpos⟩

end AlgebraicCompatibility

section ManifoldProposition41

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Proposition 4.1 (`\label{Prop}`, `main.tex:448-460`)**: On a complex manifold $M$, any
symplectic $2$-form $\sigma$ compatible with $J_M = \mathrm{ofComplexManifold}\, E\, M$ is Kähler.
-/
theorem prop_4_1_isKahler_of_isSymplectic_compatible {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSymplectic)
    (hcomp : σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    σ.IsKahler E :=
  SmoothTwoForm.isKahler_iff.mpr ⟨hσ.isClosed, hcomp⟩

/-- **Proposition 4.1 (with integrability)**: On a finite-dimensional complex manifold $M$,
a compatible symplectic $2$-form is Kähler and $J_M$ has vanishing Nijenhuis tensor. -/
theorem prop_4_1_isKahler_and_integrable [FiniteDimensional ℂ E] {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSymplectic)
    (hcomp : σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    σ.IsKahler E ∧ (SmoothAlmostComplexStructure.ofComplexManifold E M).nijenhuis = 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  exact ⟨SmoothTwoForm.isKahler_iff.mpr ⟨hσ.isClosed, hcomp⟩,
    SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold⟩

/-- **Proposition 4.1 (pointwise Riemannian criterion)**: If $\sigma$ is symplectic and
$\sigma_x(\cdot, J_x \cdot)$ is symmetric and positive-definite at every $x \in M$, then $\sigma$
is Kähler. -/
theorem prop_4_1_isKahler_of_associated_riemannian {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSymplectic)
    (hriem : ∀ x : M,
      let g := (hσ.isNondegenerate.symplecticFormAt x).associatedBilinForm
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x)
      g.IsSymm ∧ g.toQuadraticMap.PosDef) :
    σ.IsKahler E :=
  SmoothTwoForm.isKahler_iff.mpr
    ⟨hσ.isClosed, (hσ.isNondegenerate.compatible_iff).mpr fun x ↦
      compatible_of_associatedBilinForm_isSymm_posDef (hriem x).1 (hriem x).2⟩

/-- Kähler forms on a complex manifold are precisely symplectic forms compatible with $J_M$. -/
theorem isKahler_iff_isSymplectic_and_compatible (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsKahler E ↔
      σ.IsSymplectic ∧ σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  ⟨fun h ↦ ⟨h.isSymplectic, h.compatible⟩,
    fun ⟨hσ, hcomp⟩ ↦ SmoothTwoForm.isKahler_iff.mpr ⟨hσ.isClosed, hcomp⟩⟩

end ManifoldProposition41

end Proposition41

/-! ### Theorem 4.1: Hermitian Manifolds, Refutation on $\mathbb{C}^2$, and Sharp $n = 1$ -/

section Theorem41

section DimOneSharp

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Sharp positive $n = 1$ case**: On any $1$-dimensional complex manifold ($\dim_{\mathbb{C}} E
= 1$, so $\dim_{\mathbb{R}} E = 2$), every smooth $2$-form is closed. -/
theorem isClosed_of_finrank_complex_eq_one [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 1) (σ : SmoothTwoForm 𝓘(ℝ, E) M) : σ.IsClosed := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hreal : Module.finrank ℝ E ≤ 2 := by rw [finrank_real_of_complex E, hdim]
  exact SmoothForm.isClosed_of_finrank_le hreal σ

/-- **Sharp positive $n = 1$ theorem**: On any $1$-dimensional complex manifold, every Hermitian
fundamental $2$-form is automatically Kähler. -/
theorem isKahler_of_isHermitian_dim_one [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 1) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    σ.IsKahler E :=
  SmoothTwoForm.isKahler_iff_isClosed_and_isHermitian.mpr
    ⟨isClosed_of_finrank_complex_eq_one hdim σ, hσ⟩

/-- On a $1$-dimensional complex manifold, `SmoothTwoForm.IsKahler` and
`SmoothTwoForm.IsHermitian` coincide. -/
theorem isKahler_iff_isHermitian_dim_one [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 1) (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsKahler E ↔ σ.IsHermitian E :=
  ⟨SmoothTwoForm.IsKahler.isHermitian, isKahler_of_isHermitian_dim_one hdim⟩

end DimOneSharp

section CounterexampleC2

/-- **Refutation of Theorem 4.1 (`main.tex:462-467`, `arXiv:2307.12739`)**:
Not every Hermitian manifold is Kähler. On the connected $2$-dimensional complex manifold
$\mathbb{C} \times \mathbb{C}$, `TauCeti.complexTwoSpaceNonKahlerHermitianForm` is a globally
smooth Hermitian fundamental $2$-form which fails to be closed and is therefore not Kähler. -/
theorem theorem_4_1_hermitian_not_kahler :
    ∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
      σ.IsHermitian (ℂ × ℂ) ∧ ¬ σ.IsKahler (ℂ × ℂ) :=
  ⟨TauCeti.complexTwoSpaceNonKahlerHermitianForm,
    TauCeti.isHermitian_and_not_isKahler_complexTwoSpaceNonKahlerHermitianForm⟩

/-- Non-vacuity witnesses for `SmoothTwoForm.IsHermitian` and `SmoothTwoForm.IsKahler` on
$\mathbb{C}$ and on the connected complex $2$-manifold $\mathbb{C} \times \mathbb{C}$. -/
theorem hermitian_nonvacuity_witnesses :
    ConnectedSpace (ℂ × ℂ) ∧ Nontrivial (ℂ × ℂ) ∧
      (complexPlaneKahlerForm.IsHermitian ℂ ∧ complexPlaneKahlerForm.IsKahler ℂ) ∧
      (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
        σ.IsHermitian (ℂ × ℂ) ∧ σ.IsKahler (ℂ × ℂ)) := by
  let σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
    SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm +
      SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm
  have hclosed : σ.IsClosed :=
    (isKahler_complexPlaneKahlerForm.isClosed.mpullback Prod.fst contDiff_fst.contMDiff).add
      (isKahler_complexPlaneKahlerForm.isClosed.mpullback Prod.snd contDiff_snd.contMDiff)
  have hinv : σ.IsRealOneOne (ℂ × ℂ) :=
    (SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
      (contDiff_fst (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isRealOneOne).add
      (SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
        (contDiff_snd (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isRealOneOne)
  have htames : σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) := by
    rw [SmoothTwoForm.tames_iff]
    intro p v hv
    have hfst_mf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
        NormedSpace.fromTangentSpace p.1 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst p u) =
          (NormedSpace.fromTangentSpace p u).1 := by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
    have hsnd_mf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
        NormedSpace.fromTangentSpace p.2 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.snd p u) =
          (NormedSpace.fromTangentSpace p u).2 := by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_eq_fderiv, hasFDerivAt_snd.fderiv]; rfl
    have hJ : NormedSpace.fromTangentSpace p
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v) =
        Complex.I • NormedSpace.fromTangentSpace p v :=
      (NormedSpace.fromTangentSpace_apply p _).trans
        ((SmoothAlmostComplexStructure.ofComplexManifold_apply
          (E := ℂ × ℂ) (M := ℂ × ℂ) p v).trans
          (congrArg (Complex.I • ·) (NormedSpace.fromTangentSpace_apply p v).symm))
    rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      complexPlaneKahlerForm_eval₂, complexPlaneKahlerForm_eval₂, hfst_mf, hfst_mf,
      hsnd_mf, hsnd_mf, hJ]
    set u : ℂ × ℂ := NormedSpace.fromTangentSpace p v
    have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace p).injective
      (h0.trans (map_zero _).symm))
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    have hsq : 0 < Complex.normSq u.1 + Complex.normSq u.2 := by
      rcases not_and_or.mp (mt Prod.ext_iff.mpr hu) with h1 | h2
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h1) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h2)
    rw [Complex.normSq_apply, Complex.normSq_apply] at hsq
    linarith
  have hK : σ.IsKahler (ℂ × ℂ) :=
    SmoothTwoForm.isKahler_iff.mpr ⟨hclosed, SmoothTwoForm.isRealOneOne_iff.mp hinv, htames⟩
  exact ⟨inferInstance, inferInstance,
    ⟨isHermitian_complexPlaneKahlerForm, isKahler_complexPlaneKahlerForm⟩,
    ⟨σ, hK.isHermitian, hK⟩⟩

end CounterexampleC2

end Theorem41

end Papers.arxiv_2307_12739

end
