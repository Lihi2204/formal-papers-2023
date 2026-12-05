module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şenay Bulut, Pınar İnselöz,
   "Para-Sasaki-like Manifolds with Generalized Symmetric Metric Connection", arXiv:2304.00911,
   https://arxiv.org/abs/2304.00911. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00911/README.md.
-/

public import Papers.arxiv_2304_00911.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Differential Operators and Lie Derivatives for `arXiv:2304.00911`

Generalized divergence, Hessian, Laplace–Beltrami operator (Section 3, Theorem `\label{113}`),
and metric Lie derivatives along `ξ` and collinear fields `k • ξ` (Section 4, equations
`\label{54}`, and the Theorem 3 proof identity) with respect to the
generalized symmetric metric connection `∇̅`.

## Main declarations

- `genDiv`, `genHess`, `genLaplacian`: divergence, Hessian, and Laplacian (`div̅ ∘ grad`) with
  respect to `∇̅ = genSymConn S α β`.
- `genDiv_eq`, `genHess_eq`, `genLaplacian_eq`: Section 3 Theorem `\label{113}` formulas.
- `riemannianLieDerivMetric`, `genLieDerivMetric`: Lie derivative `(ℒ_v g)(x, y)` and
  `(ℒ̅_v g)(x, y) = g(∇̅_x v, y) + g(x, ∇̅_y v)`.
- `lieDerivMetric_ξ_eq`, `genLieDerivMetric_ξ_eq`: equations `(59)` and `(52)`.
- `riemannianLieDerivMetric_smul_ξ`, `genLieDerivMetric_smul_ξ_eq`: metric Lie derivatives along
  a collinear field `v = k • ξ` (repairing the missing factor `k` in `-2β k g(x, φ y)` at
  `main.tex:453`).

## Source correspondence

- Section 3 (`main.tex`, Theorem `\label{113}`, `L334–353`).
- Section 4 (`main.tex`, eqs. `\label{54}`, and proof identity at `L453`).

## Formalization Notes

- `main.tex:453`: the Theorem 3 proof formula for `ℒ̅_v g` (`v = k ξ`) writes `-2β g(x, φ y)`
  instead of `-2β k g(x, φ y)`. Theorem `genLieDerivMetric_smul_ξ_eq` formalizes the exact
  identity.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Real TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2304_00911

section DifferentialOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem sum_inner_basis_op {ι : Type*} [Fintype ι] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : OrthonormalBasis ι ℝ V) (u v : V) :
    ∑ i, inner ℝ (b i) u * inner ℝ (b i) v = inner ℝ u v := by
  simpa [real_inner_comm] using b.sum_inner_mul_inner u v

/-- Divergence `div̅ X = tr(u ↦ ∇̅_u X)` with respect to `genSymConn S α β`. -/
def genDiv (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  divVec (genSymConn S α β) X x

/-- Unfolding lemma for `genDiv`. -/
theorem genDiv_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) :
    genDiv S α β X x = divVec (genSymConn S α β) X x := by
  rw [genDiv]

/-- Hessian `Hess̅ f (u, v) = g(∇̅_u (grad f), v)` with respect to `genSymConn S α β`. -/
def genHess (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) (f : M → ℝ)
    (x : M) (u v : TangentSpace I x) : ℝ :=
  inner ℝ (genSymConn S α β (mgradient I f) x u) v

/-- Unfolding lemma for `genHess`. -/
theorem genHess_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) (f : M → ℝ)
    (x : M) (u v : TangentSpace I x) :
    genHess S α β f x u v = inner ℝ (genSymConn S α β (mgradient I f) x u) v := by
  rw [genHess]

/-- Laplace–Beltrami operator `Δ̅ f = div̅ (grad f)` with respect to `genSymConn S α β`. -/
def genLaplacian (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) (f : M → ℝ)
    (x : M) : ℝ :=
  genDiv S α β (mgradient I f) x

/-- Unfolding lemma for `genLaplacian`. -/
theorem genLaplacian_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) (f : M → ℝ)
    (x : M) :
    genLaplacian S α β f x = genDiv S α β (mgradient I f) x := by
  rw [genLaplacian]

/-- **Section 3, Theorem `\label{113}` (part 1)**: `div̅ X = div X - 2n α η(X)` on an `apapR`
manifold of dimension `2n + 1` (`n = halfDim I M`). -/
theorem genDiv_eq {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S)
    (α β : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) :
    genDiv S α β X x =
      divergence I X x - 2 * (halfDim I M : ℝ) * α x * S.η x (X x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    ‹IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)›.of_le (by simp)
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : ∑ i, inner ℝ (b i) (S.φ x (b i)) = 0 := by
    rw [← LinearMap.trace_eq_sum_inner (S.φ x) b, hap.trace_φ_eq_zero x]
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      2 * (halfDim I M : ℝ) + 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hap.finrank_eq_two_mul_halfDim_add_one x
  have hη_X : ∑ i, inner ℝ (b i) (X x) * S.η x (b i) = S.η x (X x) := by
    simpa only [S.inner_ξ_right] using sum_inner_basis_op b (X x) (S.ξ x)
  have hη_φX : ∑ i, inner ℝ (b i) (S.φ x (X x)) * S.η x (b i) = 0 := by
    simpa only [S.inner_ξ_right, S.η_φ] using sum_inner_basis_op b (S.φ x (X x)) (S.ξ x)
  rw [genDiv_def, divVec_def, LinearMap.trace_eq_sum_inner _ b,
    divergence_eq_sum_inner I X x b]
  have hterm (i) :
      inner ℝ (b i) ((genSymConn S α β X x).toLinearMap (b i)) =
        inner ℝ (leviCivitaConnection I M X x (b i)) (b i) +
          α x * (inner ℝ (b i) (X x) * S.η x (b i) - S.η x (X x) * 1) +
          β x * (inner ℝ (b i) (S.φ x (X x)) * S.η x (b i) -
            S.η x (X x) * inner ℝ (b i) (S.φ x (b i))) := by
    change inner ℝ (b i) (genSymConn S α β X x (b i)) = _
    rw [genSymConn_apply, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, b.inner_eq_one,
      S.inner_ξ_right, S.inner_φ_left x (b i) (X x),
      real_inner_comm (leviCivitaConnection I M X x (b i)) (b i)]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, hη_X, hη_φX,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdim]
  ring

/-- **Section 3, Theorem `\label{113}` (part 2)**:
`Hess̅ f (u, v) = Hess f (u, v) + α(u f) η(v) - α(ξ f) g(u, v) + β((φ u) f) η(v) -
β(ξ f) g(φ u, v)`. -/
theorem genHess_eq (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) (f : M → ℝ)
    (x : M) (u v : TangentSpace I x) :
    genHess S α β f x u v =
      hessian I f x u v + α x * (mvfderiv I f x u * S.η x v) -
        α x * (mvfderiv I f x (S.ξ x) * inner ℝ u v) +
        β x * (mvfderiv I f x (S.φ x u) * S.η x v) -
        β x * (mvfderiv I f x (S.ξ x) * inner ℝ (S.φ x u) v) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    ‹IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)›.of_le (by simp)
  have hm (z : TangentSpace I x) : inner ℝ z (mgradient I f x) = mvfderiv I f x z := by
    rw [real_inner_comm, inner_mgradient]
  have hηm : S.η x (mgradient I f x) = mvfderiv I f x (S.ξ x) := by
    rw [← S.inner_ξ_right, inner_mgradient]
  rw [genHess_def, genSymConn_apply, hessian_def, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    S.inner_ξ_left, hηm, hm u, hm (S.φ x u)]
  ring

/-- **Section 3, Theorem `\label{113}` (part 3)**: `Δ̅ f = Δ f - 2n α (ξ f)` on an `apapR`
manifold of dimension `2n + 1` (`n = halfDim I M`). -/
theorem genLaplacian_eq {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S)
    (α β : M → ℝ) (f : M → ℝ) (x : M) :
    genLaplacian S α β f x =
      laplaceBeltrami I f x - 2 * (halfDim I M : ℝ) * α x * mvfderiv I f x (S.ξ x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    ‹IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)›.of_le (by simp)
  rw [genLaplacian_def, genDiv_eq hap, laplaceBeltrami_def, ← S.inner_ξ_right, inner_mgradient]

end DifferentialOperators

/-- Riemannian metric Lie derivative `(ℒ_V g)(u, v) = g(∇_u V, v) + g(u, ∇_v V)`
(`main.tex`, eq. `\label{54}`). -/
def riemannianLieDerivMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (V : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).lieDerivMetric
    (leviCivitaConnection I M) V x

section LieDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unfolding lemma for `riemannianLieDerivMetric`. -/
theorem riemannianLieDerivMetric_def (V : Π x : M, TangentSpace I x) (x : M) :
    riemannianLieDerivMetric I V x =
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).lieDerivMetric
        (leviCivitaConnection I M) V x := by
  rw [riemannianLieDerivMetric]

/-- Pointwise evaluation of `riemannianLieDerivMetric`. -/
@[simp] theorem riemannianLieDerivMetric_apply (V : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    riemannianLieDerivMetric I V x u v =
      inner ℝ (leviCivitaConnection I M V x u) v +
        inner ℝ u (leviCivitaConnection I M V x v) := by
  rw [riemannianLieDerivMetric_def, ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]

/-- Generalized metric Lie derivative `(ℒ̅_V g)(u, v) = g(∇̅_u V, v) + g(u, ∇̅_v V)` with
respect to `genSymConn S α β`. -/
def genLieDerivMetric (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (V : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).lieDerivMetric (genSymConn S α β) V x

/-- Unfolding lemma for `genLieDerivMetric`. -/
theorem genLieDerivMetric_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (V : Π x : M, TangentSpace I x) (x : M) :
    genLieDerivMetric S α β V x =
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).lieDerivMetric
        (genSymConn S α β) V x := by
  rw [genLieDerivMetric]

/-- Pointwise evaluation of `genLieDerivMetric`. -/
@[simp] theorem genLieDerivMetric_apply (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    genLieDerivMetric S α β V x u v =
      inner ℝ (genSymConn S α β V x u) v + inner ℝ u (genSymConn S α β V x v) := by
  rw [genLieDerivMetric_def, ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]

/-- **Section 4, eq. `\label{59}`**: `(ℒ_ξ g)(u, v) = 2 g(u, φ v)` on a para-Sasaki-like
manifold. -/
theorem lieDerivMetric_ξ_eq [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (x : M) (u v : TangentSpace I x) :
    riemannianLieDerivMetric I S.ξ x u v = 2 * inner ℝ u (S.φ x v) := by
  rw [riemannianLieDerivMetric_apply, h.covDeriv_ξ x u, h.covDeriv_ξ x v, S.inner_φ_left]
  ring

/-- **Section 4, eq. `\label{52}`**:
`(ℒ̅_ξ g)(u, v) = (ℒ_ξ g)(u, v) - 2 α g(φ u, φ v) - 2 β g(φ u, v)`. -/
theorem genLieDerivMetric_ξ_eq (S : AlmostParacontactMetricStructure I M)
    (α β : M → ℝ) (x : M) (u v : TangentSpace I x) :
    genLieDerivMetric S α β S.ξ x u v =
      riemannianLieDerivMetric I S.ξ x u v -
        2 * α x * inner ℝ (S.φ x u) (S.φ x v) - 2 * β x * inner ℝ (S.φ x u) v := by
  rw [genLieDerivMetric_apply, riemannianLieDerivMetric_apply, genSymConn_apply, genSymConn_apply,
    S.inner_φ_φ']
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, S.inner_ξ_left, S.inner_ξ_right, S.η_ξ, S.η_φ,
    S.inner_φ_left]
  ring

/-- Levi-Civita metric Lie derivative along a collinear field `v = k • ξ`:
`(ℒ_{k ξ} g)(u, v) = (u k) η(v) + (v k) η(u) + 2 k g(u, φ v)`. -/
theorem riemannianLieDerivMetric_smul_ξ [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) {k : M → ℝ} {x : M} (hk : MDiffAt k x)
    (u v : TangentSpace I x) :
    riemannianLieDerivMetric I (fun y ↦ k y • S.ξ y) x u v =
      mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u +
        2 * k x * inner ℝ u (S.φ x v) := by
  let cov := leviCivitaConnection I M
  rw [riemannianLieDerivMetric_apply]
  change inner ℝ (cov (k • S.ξ) x u) v + inner ℝ u (cov (k • S.ξ) x v) = _
  have hξx : MDiffAt (T% S.ξ) x := (S.contMDiff_ξ x).mdifferentiableAt (by simp)
  rw [cov.covariantDerivative_smul_section_apply hk hξx u,
    cov.covariantDerivative_smul_section_apply hk hξx v,
    h.covDeriv_ξ x u, h.covDeriv_ξ x v]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    S.inner_ξ_left, S.inner_ξ_right, S.inner_φ_left]
  ring

/-- **Section 4, Theorem 3 proof identity (`main.tex:453`, repaired)**:
`(ℒ̅_{k ξ} g)(u, v) = (ℒ_{k ξ} g)(u, v) + 2 α k η(u) η(v) - 2 α k g(u, v) - 2 β k g(u, φ v)`.
(Repairs `main.tex:453`, which omits the factor `k` from `-2 β k g(u, φ v)`.) -/
theorem genLieDerivMetric_smul_ξ_eq (S : AlmostParacontactMetricStructure I M)
    (α β k : M → ℝ) (x : M) (u v : TangentSpace I x) :
    genLieDerivMetric S α β (fun y ↦ k y • S.ξ y) x u v =
      riemannianLieDerivMetric I (fun y ↦ k y • S.ξ y) x u v +
        2 * α x * k x * (S.η x u * S.η x v) -
        2 * α x * k x * inner ℝ u v -
        2 * β x * k x * inner ℝ u (S.φ x v) := by
  rw [genLieDerivMetric_apply, riemannianLieDerivMetric_apply, genSymConn_apply, genSymConn_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, S.inner_ξ_left, S.inner_ξ_right, map_smul, smul_eq_mul,
    S.η_ξ, S.φ_ξ, smul_zero, inner_zero_right, S.inner_φ_left]
  ring

end LieDerivatives

end Papers.arxiv_2304_00911

end
