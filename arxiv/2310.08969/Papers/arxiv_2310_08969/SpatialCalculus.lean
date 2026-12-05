module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# Spatial Differential Calculus and Linear Potential Double Commutator

This module develops the coordinate-free spatial differential calculus on finite-dimensional real
inner product spaces `E` required by Blanes, Casas, González, and Thalhammer (`arXiv:2310.08969`).
We pair the Mathlib Laplacian `Δ` (`Mathlib.Analysis.InnerProductSpace.Laplacian`) with the
unconjugated Euclidean gradient pairing
$$(\nabla u(x))^{\mathsf{T}} \nabla v(x)
  = \sum_{j=1}^d \partial_{x_j} u(x) \, \partial_{x_j} v(x)$$
evaluated along any orthonormal basis of `E`.

## Main declarations

* `gradPair`: the unconjugated Euclidean gradient pairing $(\nabla u(x))^{\mathsf{T}} \nabla v(x)$
  for scalar-valued maps `u v : E → 𝕜`.
* `gradPair_eq_sum_orthonormalBasis` and `laplacian_eq_sum_lineDeriv`: orthonormal basis
  invariance of `gradPair` and representation of `Δ` as a sum of iterated directional derivatives.
* `gradPair_star_star`, `gradPair_star_self_im`, `gradPair_star_self_re`, and `laplacian_star`:
  complex conjugation and reality identities for `gradPair` and `Δ`.
* `gradPair_mul_left`, `gradPair_mul_right`, `laplacian_mul`, `laplacian_sq`,
  `laplacian_cube_real`, and `laplacian_sq_mul_star`: Leibniz and power product rules for
  `gradPair` and `Δ`.
* `laplacian_add_apply`, `hasDerivAt_lineDeriv_spaceTime`, and `hasDerivAt_laplacian_spaceTime`:
  pointwise additivity and space-time derivative commutation for directional derivatives and `Δ`.
* `linOpA`, `linOpB`, and `linear_double_commutator_potential`: derivation of the linear
  force-gradient double-commutator identity
  $[B, [B, A]] v = 2 \bar{c} |c|^2 (\nabla V)^{\mathsf{T}} (\nabla V) v$
  under standard Lean axioms.

## Source correspondence

* Section 2, equations `\eqref{eq:B}`–`\eqref{eq:BBA}` (lines 366–384 of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex`): linear operators $A = c \Delta$ and
  $B = \bar{c} V$, and the double commutator $[B, [B, A]]$.
* Section 4, equations `\eqref{eq:G2Parabolic}`–`\eqref{eq:G2GPE}` (lines 465–535): product rules
  for $\Delta(V v)$, $\Delta(v^3)$, and $\Delta(v^2 \bar{v})$.
* Section 5, equation `\eqref{eq:fDefinition}`: gradient pairings $(\nabla v)^{\mathsf{T}} \nabla v$
  and $(\nabla v)^{\mathsf{T}} \nabla \bar{v}$.

## Formalization Notes

* None in the sections formalized here.
-/

public section

namespace Papers.arxiv_2310_08969

open scoped ContDiff
open InnerProductSpace Laplacian LineDeriv

section LineDerivHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lineDeriv_const_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x w : E) : lineDeriv ℝ (fun _ : E ↦ c) x w = 0 := by
  simp [lineDeriv]

private lemma lineDeriv_neg_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x w : E) : lineDeriv ℝ (fun y ↦ -f y) x w = -lineDeriv ℝ f x w := by
  simp [lineDeriv]

private lemma lineDeriv_const_smul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (w : E) :
    lineDeriv ℝ (fun y ↦ c • f y) x w = c • lineDeriv ℝ f x w :=
  (hf.lineDifferentiableAt.hasLineDerivAt.const_smul c).deriv

private lemma lineDeriv_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : E) :
    lineDeriv ℝ (fun y ↦ f y + g y) x w = lineDeriv ℝ f x w + lineDeriv ℝ g x w :=
  (hf.lineDifferentiableAt.hasLineDerivAt.add hg.lineDifferentiableAt.hasLineDerivAt).deriv

private lemma lineDeriv_sub_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : E) :
    lineDeriv ℝ (fun y ↦ f y - g y) x w = lineDeriv ℝ f x w - lineDeriv ℝ g x w :=
  (hf.lineDifferentiableAt.hasLineDerivAt.sub hg.lineDifferentiableAt.hasLineDerivAt).deriv

private lemma lineDeriv_const_mul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (c : 𝕜) {f : E → 𝕜} {x : E} (hf : DifferentiableAt ℝ f x) (w : E) :
    lineDeriv ℝ (fun y ↦ c * f y) x w = c * lineDeriv ℝ f x w :=
  (hf.lineDifferentiableAt.hasLineDerivAt.const_mul c).deriv

private lemma lineDeriv_mul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f g : E → 𝕜} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : E) :
    lineDeriv ℝ (fun y ↦ f y * g y) x w =
      lineDeriv ℝ f x w * g x + f x * lineDeriv ℝ g x w := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (x + t • w)) (lineDeriv ℝ f x w) 0 :=
    hf.lineDifferentiableAt.hasLineDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ g (x + t • w)) (lineDeriv ℝ g x w) 0 :=
    hg.lineDifferentiableAt.hasLineDerivAt
  have h := (h1.fun_mul h2).deriv
  simp only [zero_smul, add_zero] at h
  exact h

private lemma lineDeriv_star_apply {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (w : E) :
    lineDeriv ℝ (fun y ↦ star (f y)) x w = star (lineDeriv ℝ f x w) := by
  have h1 : HasFDerivAt (fun y ↦ Complex.conjCLE (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  change lineDeriv ℝ (fun y ↦ Complex.conjCLE (f y)) x w = Complex.conjCLE (lineDeriv ℝ f x w)
  rw [h1.differentiableAt.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, h1.fderiv]
  rfl

private lemma lineDeriv_ofReal_apply {V : E → ℝ} {x : E} (hV : DifferentiableAt ℝ V x) (w : E) :
    lineDeriv ℝ (fun y ↦ (V y : ℂ)) x w = (lineDeriv (F := ℝ) ℝ V x w : ℂ) := by
  have h1 : HasFDerivAt (fun y ↦ Complex.ofRealCLM (V y))
      (Complex.ofRealCLM.comp (fderiv ℝ V x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hV.hasFDerivAt
  change lineDeriv ℝ (fun y ↦ Complex.ofRealCLM (V y)) x w =
    Complex.ofRealCLM (lineDeriv (F := ℝ) ℝ V x w)
  rw [h1.differentiableAt.lineDeriv_eq_fderiv, hV.lineDeriv_eq_fderiv, h1.fderiv]
  rfl

private lemma differentiableAt_fderiv_of_contDiff_two
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    DifferentiableAt ℝ (fderiv ℝ f) x := by
  have hiter : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    hf.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  let e := (continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv
  have h2 : DifferentiableAt ℝ (fun y ↦ e (iteratedFDeriv ℝ 1 f y)) x :=
    e.differentiableAt.comp x hiter
  have h3 : (fun y ↦ e (iteratedFDeriv ℝ 1 f y)) = fderiv ℝ f := by
    ext y v
    simp [e, iteratedFDeriv_one_apply]
  rwa [h3] at h2

private lemma differentiableAt_lineDeriv_of_contDiff_two
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (w : E) (x : E) :
    DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ f y w) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have heq : (fun y ↦ lineDeriv ℝ f y w) = fun y ↦ fderiv ℝ f y w := by
    ext y
    exact (hf1 y).lineDeriv_eq_fderiv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ F w).differentiableAt.comp x
    (differentiableAt_fderiv_of_contDiff_two hf x)

end LineDerivHelpers

section GradientPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E}

/-- Unconjugated Euclidean gradient pairing
$(\nabla u(x))^{\mathsf{T}} \nabla v(x) = \sum_i (\partial_{e_i} u(x)) (\partial_{e_i} v(x))$
evaluated along the standard orthonormal basis of `E`. Note that there is no complex conjugation
on the first factor, matching the bilinear pairing $(\nabla u)^T \nabla v$ used throughout
`arXiv:2310.08969`. -/
noncomputable def gradPair {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u v : E → 𝕜) (x : E) : 𝕜 :=
  ∑ i, lineDeriv ℝ u x (stdOrthonormalBasis ℝ E i) * lineDeriv ℝ v x (stdOrthonormalBasis ℝ E i)

/-- Definitional unfolding of `gradPair`. -/
theorem gradPair_def {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u v : E → 𝕜) (x : E) :
    gradPair u v x =
      ∑ i, lineDeriv ℝ u x (stdOrthonormalBasis ℝ E i) *
        lineDeriv ℝ v x (stdOrthonormalBasis ℝ E i) := by
  unfold gradPair
  rfl

/-- Basis independence of `gradPair`: for differentiable functions `u` and `v`, `gradPair u v x`
equals the sum of products of directional derivatives along any finite orthonormal basis `b`. -/
theorem gradPair_eq_sum_orthonormalBasis {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u v : E → 𝕜} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradPair u v x = ∑ i, lineDeriv ℝ u x (b i) * lineDeriv ℝ v x (b i) := by
  let w := stdOrthonormalBasis ℝ E
  let Lu := fderiv ℝ u x
  let Lv := fderiv ℝ v x
  have hLu : ∀ y, lineDeriv ℝ u x y = Lu y := fun y ↦ hu.lineDeriv_eq_fderiv
  have hLv : ∀ y, lineDeriv ℝ v x y = Lv y := fun y ↦ hv.lineDeriv_eq_fderiv
  simp only [gradPair_def, hLu, hLv]
  have hrepr : ∀ m, w m = ∑ i, ⟪w m, b i⟫_ℝ • b i := fun m ↦ by
    simpa only [real_inner_comm] using (b.sum_repr' (w m)).symm
  have hLu_m : ∀ m, Lu (w m) = ∑ i, ⟪w m, b i⟫_ℝ • Lu (b i) := fun m ↦ by
    conv_lhs => rw [hrepr m]
    rw [map_sum]
    simp only [map_smul]
  have hLv_m : ∀ m, Lv (w m) = ∑ j, ⟪w m, b j⟫_ℝ • Lv (b j) := fun m ↦ by
    conv_lhs => rw [hrepr m]
    rw [map_sum]
    simp only [map_smul]
  calc
    ∑ m, Lu (w m) * Lv (w m)
      = ∑ m, (∑ i, ⟪w m, b i⟫_ℝ • Lu (b i)) * (∑ j, ⟪w m, b j⟫_ℝ • Lv (b j)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hLu_m m, hLv_m m]
    _ = ∑ m, ∑ i, ∑ j, (⟪w m, b i⟫_ℝ * ⟪w m, b j⟫_ℝ) • (Lu (b i) * Lv (b j)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, (∑ m, ⟪b i, w m⟫_ℝ * ⟪w m, b j⟫_ℝ) • (Lu (b i) * Lv (b j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_smul]
          simp only [real_inner_comm (w _)]
    _ = ∑ i, ∑ j, ⟪b i, b j⟫_ℝ • (Lu (b i) * Lv (b j)) := by
          simp only [OrthonormalBasis.sum_inner_mul_inner w]
    _ = ∑ i, Lu (b i) * Lv (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [b.orthonormal.1 i]
          · intro j _ hji
            simp [b.orthonormal.2 hji.symm]
          · intro hi
            exact absurd (Finset.mem_univ i) hi

/-- Representation of the Laplacian `Δ f x` as the sum of second directional derivatives along
any finite orthonormal basis `b` of `E`. -/
theorem laplacian_eq_sum_lineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    Δ f x = ∑ i, lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y (b i)) x (b i) := by
  have hlap := congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x
  rw [hlap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have heq : (fun y ↦ lineDeriv ℝ f y (b i)) = fun y ↦ fderiv ℝ f y (b i) := by
    ext y
    exact (hf1 y).lineDeriv_eq_fderiv
  have hdiff : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ f y (b i)) x :=
    differentiableAt_lineDeriv_of_contDiff_two hf (b i) x
  have hcur : DifferentiableAt ℝ (fderiv ℝ f) x :=
    differentiableAt_fderiv_of_contDiff_two hf x
  rw [hdiff.lineDeriv_eq_fderiv]
  simp only [heq]
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hcur (differentiableAt_const _)]
  simp

/-- Symmetry of `gradPair` over a commutative normed field. -/
theorem gradPair_comm {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u v : E → 𝕜) (x : E) : gradPair u v x = gradPair v u x := by
  simp only [gradPair_def, mul_comm]

/-- Left constancy for `gradPair`. -/
@[simp]
theorem gradPair_const_left {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (c : 𝕜) (v : E → 𝕜) (x : E) : gradPair (fun _ ↦ c) v x = 0 := by
  simp [gradPair_def, lineDeriv_const_apply]

/-- Right constancy for `gradPair`. -/
@[simp]
theorem gradPair_const_right {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u : E → 𝕜) (c : 𝕜) (x : E) : gradPair u (fun _ ↦ c) x = 0 := by
  simp [gradPair_def, lineDeriv_const_apply]

/-- Left negation for `gradPair`. -/
@[simp]
theorem gradPair_neg_left {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u v : E → 𝕜) (x : E) : gradPair (fun y ↦ -u y) v x = -gradPair u v x := by
  simp [gradPair_def, lineDeriv_neg_apply, Finset.sum_neg_distrib]

/-- Right negation for `gradPair`. -/
@[simp]
theorem gradPair_neg_right {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u v : E → 𝕜) (x : E) : gradPair u (fun y ↦ -v y) x = -gradPair u v x := by
  simp [gradPair_def, lineDeriv_neg_apply, Finset.sum_neg_distrib]

/-- Left real-scalar homogeneity for `gradPair`. -/
@[simp]
theorem gradPair_smul_left {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (c : ℝ) {u : E → 𝕜} (hu : DifferentiableAt ℝ u x) (v : E → 𝕜) :
    gradPair (fun y ↦ c • u y) v x = c • gradPair u v x := by
  simp [gradPair_def, lineDeriv_const_smul_apply c hu, Finset.smul_sum]

/-- Right real-scalar homogeneity for `gradPair`. -/
@[simp]
theorem gradPair_smul_right {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u : E → 𝕜) (c : ℝ) {v : E → 𝕜} (hv : DifferentiableAt ℝ v x) :
    gradPair u (fun y ↦ c • v y) x = c • gradPair u v x := by
  simp [gradPair_def, lineDeriv_const_smul_apply c hv, Finset.smul_sum]

/-- Left scalar multiplication for `gradPair` by a constant in `𝕜`. -/
@[simp]
theorem gradPair_const_mul_left {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (c : 𝕜) {u : E → 𝕜} (hu : DifferentiableAt ℝ u x) (v : E → 𝕜) :
    gradPair (fun y ↦ c * u y) v x = c * gradPair u v x := by
  simp [gradPair_def, lineDeriv_const_mul_apply c hu, mul_assoc, Finset.mul_sum]

/-- Right scalar multiplication for `gradPair` by a constant in `𝕜`. -/
@[simp]
theorem gradPair_const_mul_right {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u : E → 𝕜) (c : 𝕜) {v : E → 𝕜} (hv : DifferentiableAt ℝ v x) :
    gradPair u (fun y ↦ c * v y) x = c * gradPair u v x := by
  rw [gradPair_comm, gradPair_const_mul_left c hv, gradPair_comm]

/-- Left additivity of `gradPair`. -/
theorem gradPair_add_left {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {u₁ u₂ : E → 𝕜} (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (v : E → 𝕜) :
    gradPair (fun y ↦ u₁ y + u₂ y) v x = gradPair u₁ v x + gradPair u₂ v x := by
  simp [gradPair_def, lineDeriv_add_apply hu₁ hu₂, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `gradPair`. -/
theorem gradPair_add_right {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u : E → 𝕜) {v₁ v₂ : E → 𝕜} (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    gradPair u (fun y ↦ v₁ y + v₂ y) x = gradPair u v₁ x + gradPair u v₂ x := by
  simp [gradPair_def, lineDeriv_add_apply hv₁ hv₂, mul_add, Finset.sum_add_distrib]

/-- Left subtractivity of `gradPair`. -/
theorem gradPair_sub_left {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {u₁ u₂ : E → 𝕜} (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (v : E → 𝕜) :
    gradPair (fun y ↦ u₁ y - u₂ y) v x = gradPair u₁ v x - gradPair u₂ v x := by
  simp [gradPair_def, lineDeriv_sub_apply hu₁ hu₂, sub_mul, Finset.sum_sub_distrib]

/-- Right subtractivity of `gradPair`. -/
theorem gradPair_sub_right {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u : E → 𝕜) {v₁ v₂ : E → 𝕜} (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    gradPair u (fun y ↦ v₁ y - v₂ y) x = gradPair u v₁ x - gradPair u v₂ x := by
  simp [gradPair_def, lineDeriv_sub_apply hv₁ hv₂, mul_sub, Finset.sum_sub_distrib]

/-- Compatibility of `gradPair` with the canonical embedding `ℝ → ℂ`. -/
theorem gradPair_ofReal_ofReal {u v : E → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradPair (fun y ↦ (u y : ℂ)) (fun y ↦ (v y : ℂ)) x = (gradPair (𝕜 := ℝ) u v x : ℂ) := by
  simp only [gradPair_def, lineDeriv_ofReal_apply hu, lineDeriv_ofReal_apply hv,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]

end GradientPairing

section ConjugationAndReality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E}

/-- Complex conjugation distributes over `gradPair` for differentiable complex-valued functions. -/
theorem gradPair_star_star {u v : E → ℂ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradPair (fun y ↦ star (u y)) (fun y ↦ star (v y)) x = star (gradPair u v x) := by
  simp only [gradPair_def, lineDeriv_star_apply hu, lineDeriv_star_apply hv,
    star_mul, star_sum, mul_comm]

/-- Pairing `star ∘ v` with `v` yields the sum of squared moduli of the basis derivatives. -/
theorem gradPair_star_self {v : E → ℂ} (hv : DifferentiableAt ℝ v x) :
    gradPair (fun y ↦ star (v y)) v x =
      ∑ i, (Complex.normSq (lineDeriv ℝ v x (stdOrthonormalBasis ℝ E i)) : ℂ) := by
  simp only [gradPair_def, lineDeriv_star_apply hv]
  simp only [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]

/-- The imaginary part of `gradPair (fun y ↦ star (v y)) v x` vanishes identically. -/
theorem gradPair_star_self_im {v : E → ℂ} (hv : DifferentiableAt ℝ v x) :
    (gradPair (fun y ↦ star (v y)) v x).im = 0 := by
  rw [gradPair_star_self hv]
  simp

/-- The real part of `gradPair (fun y ↦ star (v y)) v x` equals the squared Euclidean norm of
the gradient of `v`. -/
theorem gradPair_star_self_re {v : E → ℂ} (hv : DifferentiableAt ℝ v x) :
    (gradPair (fun y ↦ star (v y)) v x).re =
      ∑ i, Complex.normSq (lineDeriv ℝ v x (stdOrthonormalBasis ℝ E i)) := by
  rw [gradPair_star_self hv]
  simp

/-- The Laplacian commutes with pointwise complex conjugation. -/
theorem laplacian_star (v : E → ℂ) (x : E) :
    Δ (fun y ↦ star (v y)) x = star (Δ v x) := by
  have h := congr_fun (InnerProductSpace.laplacian_CLE_comp_left (f := v) (l := Complex.conjCLE)) x
  simpa [Function.comp_def, Complex.conjCLE_apply] using h

/-- The Laplacian commutes with the canonical embedding `ℝ → ℂ`. -/
theorem laplacian_ofReal {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E) :
    Δ (fun y ↦ (V y : ℂ)) x = (Δ V x : ℂ) := by
  have h := hV.contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM) (x := x)
  simpa [Function.comp_def, Complex.ofRealCLM_coe] using h

end ConjugationAndReality

section ProductRules

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E}

/-- Left Leibniz rule for `gradPair`. -/
theorem gradPair_mul_left {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {u v : E → 𝕜} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (w : E → 𝕜) :
    gradPair (fun y ↦ u y * v y) w x = u x * gradPair v w x + v x * gradPair u w x := by
  simp only [gradPair_def, lineDeriv_mul_apply hu hv, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right Leibniz rule for `gradPair`. -/
theorem gradPair_mul_right {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u : E → 𝕜) {v w : E → 𝕜} (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    gradPair u (fun y ↦ v y * w y) x = v x * gradPair u w x + w x * gradPair u v x := by
  rw [gradPair_comm, gradPair_mul_left hv hw, gradPair_comm v u, gradPair_comm w u]

/-- Product rule for the Laplacian:
$\Delta (u v) = (\Delta u) v + 2 (\nabla u)^{\mathsf{T}} \nabla v + u (\Delta v)$. -/
theorem laplacian_mul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {u v : E → 𝕜} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : E) :
    Δ (fun y ↦ u y * v y) x = Δ u x * v x + 2 * gradPair u v x + u x * Δ v x := by
  let b := stdOrthonormalBasis ℝ E
  have huv : ContDiff ℝ 2 (fun y ↦ u y * v y) := hu.mul hv
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  rw [laplacian_eq_sum_lineDeriv b huv x, laplacian_eq_sum_lineDeriv b hu x,
    laplacian_eq_sum_lineDeriv b hv x, gradPair_def]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfirst : (fun y ↦ lineDeriv ℝ (fun z ↦ u z * v z) y (b i)) =
      fun y ↦ lineDeriv ℝ u y (b i) * v y + u y * lineDeriv ℝ v y (b i) := by
    ext y
    exact lineDeriv_mul_apply (hu1 y) (hv1 y) (b i)
  have hdu_diff : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ u y (b i)) x :=
    differentiableAt_lineDeriv_of_contDiff_two hu (b i) x
  have hdv_diff : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ v y (b i)) x :=
    differentiableAt_lineDeriv_of_contDiff_two hv (b i) x
  rw [hfirst,
    lineDeriv_add_apply (hdu_diff.fun_mul (hv1 x)) ((hu1 x).fun_mul hdv_diff) (b i),
    lineDeriv_mul_apply hdu_diff (hv1 x) (b i),
    lineDeriv_mul_apply (hu1 x) hdv_diff (b i)]
  ring

/-- Laplacian of a square: $\Delta (u^2) = 2 u \Delta u + 2 (\nabla u)^{\mathsf{T}} \nabla u$. -/
theorem laplacian_sq {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {u : E → 𝕜} (hu : ContDiff ℝ 2 u) (x : E) :
    Δ (fun y ↦ (u y) ^ 2) x = 2 * u x * Δ u x + 2 * gradPair u u x := by
  have hsq : (fun y ↦ (u y) ^ 2) = fun y ↦ u y * u y := by
    ext y
    ring
  rw [hsq, laplacian_mul hu hu x]
  ring

/-- Laplacian of a real cube:
$\Delta (v^3) = 3 v^2 \Delta v + 6 v (\nabla v)^{\mathsf{T}} \nabla v$. -/
theorem laplacian_cube_real {v : E → ℝ} (hv : ContDiff ℝ 2 v) (x : E) :
    Δ (fun y ↦ (v y) ^ 3) x = 3 * (v x) ^ 2 * Δ v x + 6 * v x * gradPair v v x := by
  have hcube : (fun y ↦ (v y) ^ 3) = fun y ↦ (v y) ^ 2 * v y := by
    ext y
    ring
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hv2 : ContDiff ℝ 2 (fun y ↦ (v y) ^ 2) := hv.pow 2
  rw [hcube, laplacian_mul hv2 hv x, laplacian_sq hv x]
  have hgp : gradPair (fun y ↦ (v y) ^ 2) v x = 2 * v x * gradPair v v x := by
    have hsq : (fun y ↦ (v y) ^ 2) = fun y ↦ v y * v y := by
      ext y
      ring
    rw [hsq, gradPair_mul_left hv1 hv1 v]
    ring
  rw [hgp]
  ring

/-- Laplacian of the Gross--Pitaevskii cubic nonlinearity $v^2 \bar{v}$ (lines 473–476):
$\Delta (v^2 \bar{v}) = 2 (\Delta v) \bar{v} v + (\Delta \bar{v}) v^2
  + 2 (\nabla v)^{\mathsf{T}} (\nabla v) \bar{v} + 4 (\nabla v)^{\mathsf{T}} (\nabla \bar{v}) v$. -/
theorem laplacian_sq_mul_star {v : E → ℂ} (hv : ContDiff ℝ 2 v) (x : E) :
    Δ (fun y ↦ (v y) ^ 2 * star (v y)) x =
      2 * Δ v x * star (v x) * v x + Δ (fun y ↦ star (v y)) x * (v x) ^ 2 +
        2 * gradPair v v x * star (v x) + 4 * gradPair v (fun y ↦ star (v y)) x * v x := by
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hv2 : ContDiff ℝ 2 (fun y ↦ (v y) ^ 2) := hv.pow 2
  have hvstar : ContDiff ℝ 2 (fun y ↦ star (v y)) := by
    change ContDiff ℝ 2 (Complex.conjCLE ∘ v)
    exact Complex.conjCLE.contDiff.comp hv
  rw [laplacian_mul hv2 hvstar x, laplacian_sq hv x]
  have hgp : gradPair (fun y ↦ (v y) ^ 2) (fun y ↦ star (v y)) x =
      2 * v x * gradPair v (fun y ↦ star (v y)) x := by
    have hsq : (fun y ↦ (v y) ^ 2) = fun y ↦ v y * v y := by
      ext y
      ring
    rw [hsq, gradPair_mul_left hv1 hv1]
    ring
  rw [hgp]
  ring

end ProductRules

section LinearDoubleCommutator

/-- Linear potential multiplication operator $(B v)(x) = \bar{c} \, V(x) \, v(x)$ from
`\eqref{eq:B}`. -/
def linOpB {E : Type*} (c : ℂ) (V : E → ℝ) (v : E → ℂ) (x : E) : ℂ :=
  star c * (V x : ℂ) * v x

/-- Definitional unfolding of `linOpB`. -/
theorem linOpB_def {E : Type*} (c : ℂ) (V : E → ℝ) (v : E → ℂ) (x : E) :
    linOpB c V v x = star c * (V x : ℂ) * v x := by
  unfold linOpB
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear Laplacian operator $(A v)(x) = c \, \Delta v(x)$ from `\eqref{eq:B}`. -/
noncomputable def linOpA (c : ℂ) (v : E → ℂ) (x : E) : ℂ :=
  c * Δ v x

/-- Definitional unfolding of `linOpA`. -/
theorem linOpA_def (c : ℂ) (v : E → ℂ) (x : E) :
    linOpA c v x = c * Δ v x := by
  unfold linOpA
  rfl

/-- Linear force-gradient double-commutator identity `\eqref{eq:BBA}` (lines 377–383):
$$[B, [B, A]] v(x) = (B^2 A - 2 B A B + A B^2) v(x)
  = 2 \bar{c} |c|^2 (\nabla V(x))^{\mathsf{T}} \nabla V(x) \, v(x).$$ -/
theorem linear_double_commutator_potential (c : ℂ) {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    {v : E → ℂ} (hv : ContDiff ℝ 2 v) (x : E) :
    linOpB c V (linOpB c V (linOpA c v)) x -
      2 * linOpB c V (linOpA c (linOpB c V v)) x +
      linOpA c (linOpB c V (linOpB c V v)) x =
      2 * star c * (Complex.normSq c : ℂ) * ((gradPair V V x : ℝ) : ℂ) * v x := by
  let Vℂ : E → ℂ := fun y ↦ (V y : ℂ)
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by norm_num) x
  have hVℂ : ContDiff ℝ 2 Vℂ := by
    change ContDiff ℝ 2 (Complex.ofRealCLM ∘ V)
    exact Complex.ofRealCLM.contDiff.comp hV
  have hVℂ1 : DifferentiableAt ℝ Vℂ x := hVℂ.differentiable (by norm_num) x
  have h1 : linOpB c V (linOpB c V (linOpA c v)) x =
      star c * (Complex.normSq c : ℂ) * (Vℂ x) ^ 2 * Δ v x := by
    simp only [linOpB_def, linOpA_def, Vℂ, RCLike.star_def]
    have hc : c * starRingEnd ℂ c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    calc
      starRingEnd ℂ c * (V x : ℂ) * (starRingEnd ℂ c * (V x : ℂ) * (c * Δ v x))
        = starRingEnd ℂ c * (c * starRingEnd ℂ c) * (V x : ℂ) ^ 2 * Δ v x := by ring
      _ = starRingEnd ℂ c * (Complex.normSq c : ℂ) * (V x : ℂ) ^ 2 * Δ v x := by rw [hc]
  have h2 : linOpB c V (linOpA c (linOpB c V v)) x =
      star c * (Complex.normSq c : ℂ) * Vℂ x *
        (Δ Vℂ x * v x + 2 * gradPair Vℂ v x + Vℂ x * Δ v x) := by
    have hsmul : linOpB c V v = (star c) • (fun y ↦ Vℂ y * v y) := by
      ext y
      simp [linOpB_def, Vℂ, smul_eq_mul, mul_assoc]
    have hlap : Δ (linOpB c V v) x = star c * Δ (fun y ↦ Vℂ y * v y) x := by
      rw [hsmul, InnerProductSpace.laplacian_smul (star c) (hVℂ.mul hv).contDiffAt, smul_eq_mul]
    simp only [linOpB_def, linOpA_def, Vℂ]
    rw [hlap, laplacian_mul hVℂ hv x]
    have hc : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    calc
      star c * (V x : ℂ) * (c * (star c * (Δ Vℂ x * v x + 2 * gradPair Vℂ v x + Vℂ x * Δ v x)))
        = star c * (c * star c) * (V x : ℂ) *
            (Δ Vℂ x * v x + 2 * gradPair Vℂ v x + Vℂ x * Δ v x) := by ring
      _ = star c * (Complex.normSq c : ℂ) * (V x : ℂ) *
            (Δ Vℂ x * v x + 2 * gradPair Vℂ v x + Vℂ x * Δ v x) := by rw [hc]
  have h3 : linOpA c (linOpB c V (linOpB c V v)) x =
      star c * (Complex.normSq c : ℂ) *
        ((2 * Vℂ x * Δ Vℂ x + 2 * gradPair Vℂ Vℂ x) * v x +
          4 * Vℂ x * gradPair Vℂ v x + (Vℂ x) ^ 2 * Δ v x) := by
    have hsmul : linOpB c V (linOpB c V v) = (star c ^ 2) • (fun y ↦ (Vℂ y) ^ 2 * v y) := by
      ext y
      simp only [linOpB_def, Vℂ, Pi.smul_apply, smul_eq_mul]
      ring
    have hlap : Δ (linOpB c V (linOpB c V v)) x =
        star c ^ 2 * Δ (fun y ↦ (Vℂ y) ^ 2 * v y) x := by
      rw [hsmul, InnerProductSpace.laplacian_smul (star c ^ 2)
        ((hVℂ.pow 2).mul hv).contDiffAt, smul_eq_mul]
    have hgp : gradPair (fun y ↦ (Vℂ y) ^ 2) v x = 2 * Vℂ x * gradPair Vℂ v x := by
      have hsq : (fun y ↦ (Vℂ y) ^ 2) = fun y ↦ Vℂ y * Vℂ y := by
        ext y
        ring
      rw [hsq, gradPair_mul_left hVℂ1 hVℂ1]
      ring
    simp only [linOpA_def]
    rw [hlap, laplacian_mul (hVℂ.pow 2) hv x, laplacian_sq hVℂ x, hgp]
    have hc : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    calc
      c * (star c ^ 2 * ((2 * Vℂ x * Δ Vℂ x + 2 * gradPair Vℂ Vℂ x) * v x +
            2 * (2 * Vℂ x * gradPair Vℂ v x) + (Vℂ x) ^ 2 * Δ v x))
        = star c * (c * star c) * ((2 * Vℂ x * Δ Vℂ x + 2 * gradPair Vℂ Vℂ x) * v x +
            4 * Vℂ x * gradPair Vℂ v x + (Vℂ x) ^ 2 * Δ v x) := by ring
      _ = star c * (Complex.normSq c : ℂ) *
            ((2 * Vℂ x * Δ Vℂ x + 2 * gradPair Vℂ Vℂ x) * v x +
              4 * Vℂ x * gradPair Vℂ v x + (Vℂ x) ^ 2 * Δ v x) := by rw [hc]
  rw [h1, h2, h3, gradPair_ofReal_ofReal hV1 hV1]
  ring

end LinearDoubleCommutator

section SpaceTimeCalculus

private lemma contDiff_lineDeriv_apply_order1 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (v : E) :
    ContDiff ℝ 1 (fun y ↦ lineDeriv ℝ f y v) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have heq : (fun y ↦ lineDeriv ℝ f y v) = fun y ↦ fderiv ℝ f y v := by
    ext y
    exact (hf1 y).lineDeriv_eq_fderiv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ F v).contDiff.comp (hf.fderiv_right (m := 1) le_rfl)

/-- Pointwise additivity of the Laplacian for globally `C^2` maps. -/
theorem laplacian_add_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (fun y ↦ f y + g y) x = Δ f x + Δ g x := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_lineDeriv b (hf.add hg) x,
    laplacian_eq_sum_lineDeriv b hf x, laplacian_eq_sum_lineDeriv b hg x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfirst : (fun y ↦ lineDeriv ℝ (fun z ↦ f z + g z) y (b i)) =
      fun y ↦ lineDeriv ℝ f y (b i) + lineDeriv ℝ g y (b i) := by
    ext y
    exact ((hf1 y).lineDifferentiableAt.hasLineDerivAt.add
      (hg1 y).lineDifferentiableAt.hasLineDerivAt).deriv
  have hdf : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ f y (b i)) x :=
    ((contDiff_lineDeriv_apply_order1 hf (b i)).differentiable (by norm_num)) x
  have hdg : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ g y (b i)) x :=
    ((contDiff_lineDeriv_apply_order1 hg (b i)).differentiable (by norm_num)) x
  rw [hfirst]
  exact (hdf.lineDifferentiableAt.hasLineDerivAt.add
    hdg.lineDifferentiableAt.hasLineDerivAt).deriv

/-- Commutation of time derivative and spatial directional derivative for a `C^2` space-time
function. -/
theorem hasDerivAt_lineDeriv_spaceTime {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × E → F} (hg : ContDiff ℝ 2 g) (t : ℝ) (x e : E) :
    HasDerivAt (fun s ↦ lineDeriv ℝ (fun y ↦ g (s, y)) x e)
      (lineDeriv ℝ (fun y ↦ deriv (fun s ↦ g (s, y)) t) x e) t := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfderiv_g : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) le_rfl
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ g) := hfderiv_g.differentiable (by norm_num)
  have h_space : ∀ (s : ℝ) (y : E),
      lineDeriv ℝ (fun z ↦ g (s, z)) y e = fderiv ℝ g (s, y) (0, e) := by
    intro s y
    have hcomp : HasFDerivAt (fun z ↦ g (s, z))
        ((fderiv ℝ g (s, y)).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) y :=
      (hg1 (s, y)).hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
    rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]
    simp
  have h_time : ∀ (s : ℝ) (y : E),
      HasDerivAt (fun r ↦ g (r, y)) (fderiv ℝ g (s, y) (1, 0)) s := by
    intro s y
    have hcomp : HasDerivAt (fun r ↦ g (r, y))
        ((fderiv ℝ g (s, y)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) 1) s :=
      (hg1 (s, y)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    simpa using hcomp
  have h_lhs : HasDerivAt (fun s ↦ lineDeriv ℝ (fun y ↦ g (s, y)) x e)
      (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, e)) t := by
    have heq : (fun s ↦ lineDeriv ℝ (fun y ↦ g (s, y)) x e) =
        fun s ↦ (ContinuousLinearMap.apply ℝ F (0, e)) (fderiv ℝ g (s, x)) := by
      ext s
      exact h_space s x
    rw [heq]
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ g (s, x))
        ((fderiv ℝ (fderiv ℝ g) (t, x)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) 1) t :=
      (hfderiv_diff (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have hcomp2 := ((ContinuousLinearMap.apply ℝ F (0, e)).hasFDerivAt).comp_hasDerivAt t hcomp
    simpa [Function.comp_def] using hcomp2
  have h_rhs : lineDeriv ℝ (fun y ↦ deriv (fun s ↦ g (s, y)) t) x e =
      fderiv ℝ (fderiv ℝ g) (t, x) (0, e) (1, 0) := by
    have heq : (fun y ↦ deriv (fun s ↦ g (s, y)) t) =
        fun y ↦ (ContinuousLinearMap.apply ℝ F (1, 0)) (fderiv ℝ g (t, y)) := by
      ext y
      exact (h_time t y).deriv
    rw [heq]
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ g (t, y))
        ((fderiv ℝ (fderiv ℝ g) (t, x)).comp
          ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) x :=
      (hfderiv_diff (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have hcomp2 := ((ContinuousLinearMap.apply ℝ F (1, 0)).hasFDerivAt).comp x hcomp
    have hcomp2' :
        HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ F (1, 0)) (fderiv ℝ g (t, y)))
          ((ContinuousLinearMap.apply ℝ F (1, 0)).comp
            ((fderiv ℝ (fderiv ℝ g) (t, x)).comp
              ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))) x := hcomp2
    rw [hcomp2'.differentiableAt.lineDeriv_eq_fderiv, hcomp2'.fderiv]
    simp
  have hsymm : fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, e) =
      fderiv ℝ (fderiv ℝ g) (t, x) (0, e) (1, 0) :=
    (hg.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, e)
  rwa [h_rhs, ← hsymm]

/-- Commutation of time derivative and spatial Laplacian for a `C^3` space-time function. -/
theorem hasDerivAt_laplacian_spaceTime {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ × E → F} (hψ : ContDiff ℝ 3 ψ) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ Δ (fun y ↦ ψ (s, y)) x)
      (Δ (fun y ↦ deriv (fun s ↦ ψ (s, y)) t) x) t := by
  let b := stdOrthonormalBasis ℝ E
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have h_slice : ∀ s : ℝ, ContDiff ℝ 2 (fun y ↦ ψ (s, y)) := fun s ↦
    hψ2.comp (contDiff_const.prodMk contDiff_id)
  have h_dt_eq : (fun y ↦ deriv (fun s ↦ ψ (s, y)) t) =
      fun y ↦ (ContinuousLinearMap.apply ℝ F (1, 0)) (fderiv ℝ ψ (t, y)) := by
    ext y
    have hcomp : HasDerivAt (fun r ↦ ψ (r, y))
        ((fderiv ℝ ψ (t, y)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) 1) t :=
      (hψ1 (t, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    simpa using hcomp.deriv
  have h_dt_contDiff : ContDiff ℝ 2 (fun y ↦ deriv (fun s ↦ ψ (s, y)) t) := by
    rw [h_dt_eq]
    exact (ContinuousLinearMap.apply ℝ F (1, 0)).contDiff.comp
      ((hψ.fderiv_right (m := 2) le_rfl).comp (contDiff_const.prodMk contDiff_id))
  have heq_lhs : (fun s ↦ Δ (fun y ↦ ψ (s, y)) x) =
      fun s ↦ ∑ i, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ ψ (s, z)) y (b i)) x (b i) := by
    ext s
    exact laplacian_eq_sum_lineDeriv b (h_slice s) x
  rw [heq_lhs, laplacian_eq_sum_lineDeriv b h_dt_contDiff x]
  have hsum : HasDerivAt
      (fun s ↦ ∑ i, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ ψ (s, z)) y (b i)) x (b i))
      (∑ i, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ deriv (fun s ↦ ψ (s, z)) t) y (b i)) x
        (b i)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hg1_eq : (fun p : ℝ × E ↦ lineDeriv ℝ (fun z ↦ ψ (p.1, z)) p.2 (b i)) =
        fun p : ℝ × E ↦ (ContinuousLinearMap.apply ℝ F (0, b i)) (fderiv ℝ ψ p) := by
      ext ⟨s, y⟩
      have hcomp : HasFDerivAt (fun z ↦ ψ (s, z))
          ((fderiv ℝ ψ (s, y)).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) y :=
        (hψ1 (s, y)).hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
      rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]
      simp
    have hg1 : ContDiff ℝ 2 (fun p : ℝ × E ↦ lineDeriv ℝ (fun z ↦ ψ (p.1, z)) p.2 (b i)) := by
      rw [hg1_eq]
      exact (ContinuousLinearMap.apply ℝ F (0, b i)).contDiff.comp
        (hψ.fderiv_right (m := 2) le_rfl)
    have hstep := hasDerivAt_lineDeriv_spaceTime hg1 t x (b i)
    have hinner : (fun y ↦ deriv (fun s ↦ lineDeriv ℝ (fun z ↦ ψ (s, z)) y (b i)) t) =
        fun y ↦ lineDeriv ℝ (fun z ↦ deriv (fun s ↦ ψ (s, z)) t) y (b i) := by
      ext y
      exact (hasDerivAt_lineDeriv_spaceTime hψ2 t y (b i)).deriv
    rwa [hinner] at hstep
  exact hsum

end SpaceTimeCalculus

end Papers.arxiv_2310_08969
