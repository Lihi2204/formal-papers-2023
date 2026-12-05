module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şenay Bulut, Pınar İnselöz,
   "Para-Sasaki-like Manifolds with Generalized Symmetric Metric Connection", arXiv:2304.00911v1,
   https://arxiv.org/abs/2304.00911v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00911/README.md.
-/

public import Papers.arxiv_2304_00911.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature, Ricci Tensor, and Scalar Curvature for `arXiv:2304.00911v1`

Section 3 curvature formulas for a generalized symmetric metric connection `∇̅` on a
para-Sasaki-like Riemannian manifold `(M, φ, ξ, η, g)`.

## Main declarations

- `prop1_covDerivPhi`, `prop1_covDerivξ`, `prop1_covDerivEta_repaired`,
  `prop1_covDerivEta_literal_counterexample`: Section 3 Proposition 2 (including the repaired
  `(∇̅_X η)(Y)` identity and a counterexample on `TauCeti.Sol` to the literal expression missing
  the factor `α` in `+ η(x) η(y)`).
- `prop2_curvatureTensor`: 24-term general curvature formula for `R̅(x, y) z` with smooth parameter
  functions `α, β : M → ℝ` (Proposition 3, Eq. `(17)`).
- `curvatureTensor_genSymConnConst`, `curvatureTensor_genSymConnConst_ξ_right`,
  `curvatureTensor_genSymConnConst_ξ_left_right`: specialized curvature formulas Eqs. `(19)`,
  `(20)`, and `(21)` for constant `α, β : ℝ`.
- `ricciTensor_genSymConnConst`, `ricciTensor_genSymConnConst_comm`,
  `ricciTensor_genSymConnConst_ξ_right`, `ricciTensor_genSymConnConst_ξ_left`: Ricci tensor
  formulas (Theorem 4, Eq. `(23)`, and consequences).
- `scalarCurvature_genSymConnConst`: scalar curvature formula `scal̅ = scal + 2n (β² + (1 - 2n)α²)`
  (Theorem 5, Eq. `(24)`).

## Source correspondence

- Section 3 (Proposition 2, Proposition 3, Eqs. `(19)`–`(21)`, Theorem 4 (Eq. `(23)`), and
  Theorem 5 (Eq. `(24)`)).

## Formalization notes

- Proposition 2 (Eq. `(16)`): the printed identity
  `(∇̅_x η) y = (1 - β) g(φ x, y) - α g(x, y) + η(x) η(y)` omits the factor `α` on `η(x) η(y)`.
  Disproved on `TauCeti.Sol` in `prop1_covDerivEta_literal_counterexample` and repaired in
  `prop1_covDerivEta_repaired`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Real TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2304_00911

section Prop1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Section 3, Proposition 2 (part 1)**: covariant derivative of `φ` with respect to `∇̅`:
`(∇̅_X φ)(Y) = (β - 1)(⟪φ X, φ Y⟫ ξ + η(Y) φ² X) + α(⟪X, φ Y⟫ ξ + η(Y) φ X)`. -/
theorem prop1_covDerivPhi {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (α β : M → ℝ)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    genCovDerivPhi S α β X Y x =
      (β x - 1) • (inner ℝ (S.φ x (X x)) (S.φ x (Y x)) • S.ξ x +
        S.η x (Y x) • S.φ x (S.φ x (X x))) +
      α x • (inner ℝ (X x) (S.φ x (Y x)) • S.ξ x + S.η x (Y x) • S.φ x (X x)) := by
  have hLC : S.covDerivPhi X Y x =
      -(inner ℝ (S.φ x (X x)) (S.φ x (Y x)) • S.ξ x) -
        S.η x (Y x) • S.φ x (S.φ x (X x)) :=
    (isParaSasakian_iff_covDerivPhi_φ S).mp h hX hY x
  rw [genCovDerivPhi_def, genSymConn_apply, genSymConn_apply]
  have hcov :
      leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
          S.φ x (leviCivitaConnection I M Y x (X x)) =
        -(inner ℝ (S.φ x (X x)) (S.φ x (Y x)) • S.ξ x) -
          S.η x (Y x) • S.φ x (S.φ x (X x)) := by
    simpa only [AlmostParacontactMetricStructure.covDerivPhi_def] using hLC
  simp only [map_add, map_sub, map_smul, S.η_φ, S.φ_ξ, smul_zero, zero_smul, sub_zero]
  rw [show leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) +
        α x • inner ℝ (X x) (S.φ x (Y x)) • S.ξ x +
        β x • inner ℝ (S.φ x (X x)) (S.φ x (Y x)) • S.ξ x -
        (S.φ x (leviCivitaConnection I M Y x (X x)) +
          α x • (0 - S.η x (Y x) • S.φ x (X x)) +
          β x • (0 - S.η x (Y x) • S.φ x (S.φ x (X x)))) =
      (leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
          S.φ x (leviCivitaConnection I M Y x (X x))) +
        α x • (inner ℝ (X x) (S.φ x (Y x)) • S.ξ x + S.η x (Y x) • S.φ x (X x)) +
        β x • (inner ℝ (S.φ x (X x)) (S.φ x (Y x)) • S.ξ x +
          S.η x (Y x) • S.φ x (S.φ x (X x))) by module, hcov]
  module

/-- **Section 3, Proposition 2 (part 2)**: covariant derivative of `ξ` with respect to `∇̅`:
`∇̅_u ξ = (1 - β) φ u - α φ² u`. -/
theorem prop1_covDerivξ [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (α β : M → ℝ) (x : M) (u : TangentSpace I x) :
    genSymConn S α β S.ξ x u = (1 - β x) • S.φ x u - α x • S.φ x (S.φ x u) := by
  rw [genSymConn_apply, h.covDeriv_ξ x u, S.φ_apply_φ, S.inner_ξ_right, S.η_ξ,
    S.inner_ξ_right, S.η_φ, zero_smul, zero_sub, one_smul]
  module

/-- **Section 3, Proposition 2 (part 3, repaired)**: covariant derivative of `η` with respect
to `∇̅`: `(∇̅_X η)(Y) = (1 - β) ⟪φ X, Y⟫ - α ⟪X, Y⟫ + α η(X) η(Y)`. (Repairs Eq. `(16)`, which
omits `α` from the `+ α η(X) η(Y)` term.) -/
theorem prop1_covDerivEta_repaired [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (α β : M → ℝ)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) :
    genCovDerivEta S α β X Y x =
      (1 - β x) * inner ℝ (S.φ x (X x)) (Y x) - α x * inner ℝ (X x) (Y x) +
        α x * (S.η x (X x) * S.η x (Y x)) := by
  have hLC := h.covDerivEta_eq X hY x
  rw [AlmostParacontactMetricStructure.covDerivEta_def] at hLC
  rw [genCovDerivEta_def, genSymConn_apply]
  simp only [map_add, map_sub, map_smul, S.η_ξ, S.η_φ, smul_eq_mul, mul_one, mul_zero]
  linarith

/-- **Counterexample to Proposition 2 (part 3, Eq. `(16)`)**: on the para-Sasaki-like manifold
`TauCeti.Sol`, taking `α = 0`, `β = 0`, and `X = Y = ξ`, the true covariant derivative
`(∇̅_ξ η)(ξ)` is `0`, whereas the literal printed right-hand side
`(1 - β) g(φ ξ, ξ) - α g(ξ, ξ) + η(ξ) η(ξ)` evaluates to `1`. -/
theorem prop1_covDerivEta_literal_counterexample :
    solParaSasakianStructure.IsParaSasakian ∧
      genCovDerivEta solParaSasakianStructure (fun _ ↦ 0) (fun _ ↦ 0)
          solParaSasakianStructure.ξ solParaSasakianStructure.ξ (1 : TauCeti.Sol) ≠
        (1 - (0 : ℝ)) * inner ℝ
            (solParaSasakianStructure.φ 1 (solParaSasakianStructure.ξ 1))
            (solParaSasakianStructure.ξ 1) -
          (0 : ℝ) * inner ℝ (solParaSasakianStructure.ξ 1) (solParaSasakianStructure.ξ 1) +
          solParaSasakianStructure.η 1 (solParaSasakianStructure.ξ 1) *
            solParaSasakianStructure.η 1 (solParaSasakianStructure.ξ 1) := by
  refine ⟨isParaSasakian_solParaSasakianStructure, ?_⟩
  have h := prop1_covDerivEta_repaired isParaSasakian_solParaSasakianStructure
    (fun _ ↦ 0) (fun _ ↦ 0) solParaSasakianStructure.ξ
    solParaSasakianStructure.contMDiff_ξ 1
  change genCovDerivEta solParaSasakianStructure (fun _ ↦ 0) (fun _ ↦ 0)
    solParaSasakianStructure.ξ solParaSasakianStructure.ξ 1 = _ at h
  rw [h]
  simp only [AlmostParacontactMetricStructure.φ_ξ, AlmostParacontactMetricStructure.η_ξ,
    inner_zero_left, mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul, ne_eq,
    zero_ne_one, not_false_eq_true]

end Prop1

section Prop2AndConsequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem mvfderiv_η_apply [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      inner ℝ (S.φ x (X x)) (Y x) + S.η x (leviCivitaConnection I M Y x (X x)) := by
  have he := h.covDerivEta_eq X hY x
  rw [AlmostParacontactMetricStructure.covDerivEta_def] at he
  linarith

private theorem covDeriv_φ_apply [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x u =
      S.φ x (leviCivitaConnection I M Y x u) - inner ℝ u (Y x) • S.ξ x -
        S.η x (Y x) • u + (2 * S.η x u * S.η x (Y x)) • S.ξ x := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hc := h hX hY x
  rw [AlmostParacontactMetricStructure.covDerivPhi_def, hXu, sub_eq_iff_eq_add] at hc
  rw [hc]
  abel

private theorem leviCivitaConnection_genSymOneForm [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (h : S.IsParaSasakian) {α β : M → ℝ}
    (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β)
    {X Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    leviCivitaConnection I M (fun y ↦ genSymOneForm S α β y (Z y) (Y y)) x (X x) -
        genSymOneForm S α β x (leviCivitaConnection I M Z x (X x)) (Y x) -
        genSymOneForm S α β x (Z x) (leviCivitaConnection I M Y x (X x)) =
      (mvfderiv I α x (X x) * inner ℝ (Y x) (Z x)) • S.ξ x -
        (mvfderiv I α x (X x) * S.η x (Z x)) • Y x +
        (α x * inner ℝ (Y x) (Z x)) • S.φ x (X x) -
        (α x * inner ℝ (S.φ x (X x)) (Z x)) • Y x +
        (mvfderiv I β x (X x) * inner ℝ (S.φ x (Y x)) (Z x)) • S.ξ x -
        (mvfderiv I β x (X x) * S.η x (Z x)) • S.φ x (Y x) +
        (β x * inner ℝ (S.φ x (Y x)) (Z x)) • S.φ x (X x) -
        (β x * inner ℝ (S.φ x (X x)) (Z x)) • S.φ x (Y x) -
        (β x * S.η x (Y x) * inner ℝ (X x) (Z x)) • S.ξ x +
        (β x * S.η x (Y x) * S.η x (Z x)) • X x := by
  let cov := leviCivitaConnection I M
  have hαd : MDiffAt α x := hα.contMDiffAt.mdifferentiableAt (by simp)
  have hβd : MDiffAt β x := hβ.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  have hφY := S.contMDiff_φ_apply hY
  have hφYd : MDiffAt (T% (fun y ↦ S.φ y (Y y))) x := hφY.mdifferentiableAt (by simp)
  have hgYZ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hY hZ
  have hgφYZ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hφY hZ
  have hgYZd : MDiffAt (fun y ↦ inner ℝ (Y y) (Z y)) x :=
    hgYZ.contMDiffAt.mdifferentiableAt (by simp)
  have hgφYZd : MDiffAt (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) x :=
    hgφYZ.contMDiffAt.mdifferentiableAt (by simp)
  have hηZ := S.contMDiff_η_apply hZ
  have hηZd : MDiffAt (fun y ↦ S.η y (Z y)) x := S.mdifferentiableAt_η_apply hZ x
  let f₁ : M → ℝ := fun y ↦ α y * inner ℝ (Y y) (Z y)
  let f₂ : M → ℝ := fun y ↦ α y * S.η y (Z y)
  let f₃ : M → ℝ := fun y ↦ β y * inner ℝ (S.φ y (Y y)) (Z y)
  let f₄ : M → ℝ := fun y ↦ β y * S.η y (Z y)
  have hf₁ : MDiffAt f₁ x := hαd.mul hgYZd
  have hf₂ : MDiffAt f₂ x := hαd.mul hηZd
  have hf₃ : MDiffAt f₃ x := hβd.mul hgφYZd
  have hf₄ : MDiffAt f₄ x := hβd.mul hηZd
  have hs₁₂ : MDiffAt (T% (f₁ • S.ξ - f₂ • Y)) x :=
    (((hα.mul hgYZ).smul_section S.contMDiff_ξ).sub_section
      ((hα.mul hηZ).smul_section hY)).contMDiffAt.mdifferentiableAt (by simp)
  have hs₃₄ : MDiffAt (T% (f₃ • S.ξ - f₄ • fun y ↦ S.φ y (Y y))) x :=
    (((hβ.mul hgφYZ).smul_section S.contMDiff_ξ).sub_section
      ((hβ.mul hηZ).smul_section hφY)).contMDiffAt.mdifferentiableAt (by simp)
  have hd_gYZ : mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) =
      inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x)) :=
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X hYd hZd
  have hd_gφYZ : mvfderiv I (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) x (X x) =
      inner ℝ (S.φ x (cov Y x (X x))) (Z x) - inner ℝ (X x) (Y x) * S.η x (Z x) -
        S.η x (Y x) * inner ℝ (X x) (Z x) + 2 * S.η x (X x) * S.η x (Y x) * S.η x (Z x) +
        inner ℝ (S.φ x (Y x)) (cov Z x (X x)) := by
    rw [(isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X hφYd hZd]
    dsimp only
    rw [covDeriv_φ_apply h hY x (X x), inner_add_left, inner_sub_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, S.inner_ξ_left]
  have hd_f₁ : mvfderiv I f₁ x (X x) =
      mvfderiv I α x (X x) * inner ℝ (Y x) (Z x) +
        α x * (inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x))) := by
    rw [mvfderiv_fun_mul hαd hgYZd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hd_gYZ]
    ring
  have hd_f₂ : mvfderiv I f₂ x (X x) =
      mvfderiv I α x (X x) * S.η x (Z x) +
        α x * (inner ℝ (S.φ x (X x)) (Z x) + S.η x (cov Z x (X x))) := by
    rw [mvfderiv_fun_mul hαd hηZd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      mvfderiv_η_apply h X hZ x]
    ring
  have hd_f₃ : mvfderiv I f₃ x (X x) =
      mvfderiv I β x (X x) * inner ℝ (S.φ x (Y x)) (Z x) +
        β x * mvfderiv I (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) x (X x) := by
    rw [mvfderiv_fun_mul hβd hgφYZd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hd_f₄ : mvfderiv I f₄ x (X x) =
      mvfderiv I β x (X x) * S.η x (Z x) +
        β x * (inner ℝ (S.φ x (X x)) (Z x) + S.η x (cov Z x (X x))) := by
    rw [mvfderiv_fun_mul hβd hηZd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      mvfderiv_η_apply h X hZ x]
    ring
  have hfun : (fun y ↦ genSymOneForm S α β y (Z y) (Y y)) =
      (f₁ • S.ξ - f₂ • Y) + (f₃ • S.ξ - f₄ • (fun y ↦ S.φ y (Y y))) := funext fun y ↦ by
    change _ = (f₁ y • S.ξ y - f₂ y • Y y) + (f₃ y • S.ξ y - f₄ y • S.φ y (Y y))
    simp only [genSymOneForm_apply, f₁, f₂, f₃, f₄, smul_sub, mul_smul]
  change cov (fun y ↦ genSymOneForm S α β y (Z y) (Y y)) x (X x) - _ - _ = _
  rw [hfun, cov.isCovariantDerivativeOnUniv.add hs₁₂ hs₃₄, add_apply,
    cov.isCovariantDerivativeOnUniv.sub (hf₁.smul_section (S.mdifferentiableAt_ξ x))
      (hf₂.smul_section hYd), sub_apply,
    cov.isCovariantDerivativeOnUniv.sub (hf₃.smul_section (S.mdifferentiableAt_ξ x))
      (hf₄.smul_section hφYd), sub_apply,
    cov.covariantDerivative_smul_section_apply hf₁ (S.mdifferentiableAt_ξ x) (X x),
    cov.covariantDerivative_smul_section_apply hf₂ hYd (X x),
    cov.covariantDerivative_smul_section_apply hf₃ (S.mdifferentiableAt_ξ x) (X x),
    cov.covariantDerivative_smul_section_apply hf₄ hφYd (X x),
    h.covDeriv_ξ x (X x), covDeriv_φ_apply h hY x (X x), hd_f₁, hd_f₂, hd_f₃, hd_f₄, hd_gφYZ]
  simp only [genSymOneForm_apply, f₁, f₂, f₃, f₄]
  module

/-- **Section 3, Proposition 3 (Eq. `(17)`)**: full 24-term curvature tensor relation between the
generalized symmetric metric connection `∇̅ = genSymConn S α β` and the Levi-Civita connection `∇`
for smooth parameter functions `α, β : M → ℝ`. -/
theorem prop2_curvatureTensor [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) {α β : M → ℝ}
    (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β)
    [ContMDiffCovariantDerivative (genSymConn S α β) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (genSymConn S α β).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        (mvfderiv I α x u * inner ℝ v w) • S.ξ x +
        ((α x - α x * β x) * inner ℝ v w) • S.φ x u -
        (mvfderiv I α x u * S.η x w) • v +
        (mvfderiv I β x u * inner ℝ (S.φ x v) w) • S.ξ x +
        ((2 * β x - β x ^ 2) * inner ℝ (S.φ x v) w) • S.φ x u -
        (mvfderiv I β x u * S.η x w) • S.φ x v +
        ((α x ^ 2 + β x) * inner ℝ v w * S.η x u) • S.ξ x +
        (α x * β x * inner ℝ (S.φ x v) w * S.η x u) • S.ξ x -
        (α x ^ 2 * inner ℝ v w) • u +
        ((α x ^ 2 + β x) * S.η x v * S.η x w) • u +
        ((α x - α x * β x) * inner ℝ (S.φ x v) w) • u +
        (α x * β x * S.η x v * S.η x w) • S.φ x u -
        (mvfderiv I α x v * inner ℝ u w) • S.ξ x +
        (mvfderiv I α x v * S.η x w) • u -
        (mvfderiv I β x v * inner ℝ (S.φ x u) w) • S.ξ x +
        ((β x ^ 2 - 2 * β x) * inner ℝ (S.φ x u) w) • S.φ x v +
        (mvfderiv I β x v * S.η x w) • S.φ x u -
        ((α x ^ 2 + β x) * S.η x v * inner ℝ u w) • S.ξ x -
        (α x * β x * inner ℝ (S.φ x u) w * S.η x v) • S.ξ x +
        (α x ^ 2 * inner ℝ u w) • v -
        ((α x ^ 2 + β x) * S.η x u * S.η x w) • v +
        ((α x * β x - α x) * inner ℝ (S.φ x u) w) • v -
        (α x * β x * S.η x u * S.η x w) • S.φ x v +
        ((α x * β x - α x) * inner ℝ u w) • S.φ x v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hXY : inner ℝ (Y x) (X x) = inner ℝ (X x) (Y x) := real_inner_comm _ _
  have hquad :
      genSymOneForm S α β x (genSymOneForm S α β x (Z x) (Y x)) (X x) -
          genSymOneForm S α β x (genSymOneForm S α β x (Z x) (X x)) (Y x) =
        (α x ^ 2 * (inner ℝ (Y x) (Z x) * S.η x (X x) - inner ℝ (X x) (Z x) * S.η x (Y x))) •
            S.ξ x -
          (α x ^ 2 * inner ℝ (Y x) (Z x) - α x ^ 2 * S.η x (Y x) * S.η x (Z x)) • X x +
          (α x ^ 2 * inner ℝ (X x) (Z x) - α x ^ 2 * S.η x (X x) * S.η x (Z x)) • Y x +
          (α x * β x * (inner ℝ (S.φ x (Y x)) (Z x) * S.η x (X x) -
            inner ℝ (S.φ x (X x)) (Z x) * S.η x (Y x))) • S.ξ x -
          (α x * β x * inner ℝ (S.φ x (Y x)) (Z x)) • X x +
          (α x * β x * inner ℝ (S.φ x (X x)) (Z x)) • Y x -
          (α x * β x * inner ℝ (Y x) (Z x) - α x * β x * S.η x (Y x) * S.η x (Z x)) •
            S.φ x (X x) +
          (α x * β x * inner ℝ (X x) (Z x) - α x * β x * S.η x (X x) * S.η x (Z x)) •
            S.φ x (Y x) -
          (β x ^ 2 * inner ℝ (S.φ x (Y x)) (Z x)) • S.φ x (X x) +
          (β x ^ 2 * inner ℝ (S.φ x (X x)) (Z x)) • S.φ x (Y x) := by
    simp only [genSymOneForm_apply, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
      S.η_ξ, S.η_φ, S.inner_ξ_right]
    have hφXY : inner ℝ (X x) (S.φ x (Y x)) = inner ℝ (Y x) (S.φ x (X x)) := by
      rw [S.inner_φ_right]
      exact real_inner_comm _ _
    rw [S.inner_φ_comm x (X x) (Y x), S.inner_φ_φ' x (X x) (Y x), S.inner_φ_φ' x (Y x) (X x),
      hXY, S.inner_φ_left x (Y x) (Z x), S.inner_φ_left x (X x) (Z x), hφXY]
    module
  rw [(genSymConn S α β).curvatureTensor_apply x hX hY hZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ, genSymConn_def,
    curvatureOperator_addOneForm_of_torsion_eq_zero (leviCivitaConnection I M)
      (torsion_leviCivitaConnection_eq_zero I) (genSymOneForm S α β)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (((leviCivitaConnection I M).contMDiff_apply hX hZ).mdifferentiableAt (by simp))
      (((leviCivitaConnection I M).contMDiff_apply hY hZ).mdifferentiableAt (by simp))
      (mdifferentiableAt_genSymOneForm_apply S hα hβ hX hZ x)
      (mdifferentiableAt_genSymOneForm_apply S hα hβ hY hZ x),
    leviCivitaConnection_genSymOneForm h hα hβ hY hZ x,
    leviCivitaConnection_genSymOneForm h hα hβ hX hZ x, hquad]
  module

/-- **Section 3, Eq. `(19)`**: curvature tensor of `genSymConnConst S α β` for constant scalars
`α, β : ℝ`. -/
theorem curvatureTensor_genSymConnConst [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (α β : ℝ) (x : M) (u v w : TangentSpace I x) :
    (genSymConnConst S α β).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        ((α - α * β) * inner ℝ v w) • S.φ x u +
        ((2 * β - β ^ 2) * inner ℝ (S.φ x v) w) • S.φ x u +
        ((α ^ 2 + β) * inner ℝ v w * S.η x u) • S.ξ x +
        (α * β * inner ℝ (S.φ x v) w * S.η x u) • S.ξ x -
        (α ^ 2 * inner ℝ v w) • u +
        ((α ^ 2 + β) * S.η x v * S.η x w) • u +
        ((α - α * β) * inner ℝ (S.φ x v) w) • u +
        (α * β * S.η x v * S.η x w) • S.φ x u +
        ((β ^ 2 - 2 * β) * inner ℝ (S.φ x u) w) • S.φ x v -
        ((α ^ 2 + β) * S.η x v * inner ℝ u w) • S.ξ x -
        (α * β * inner ℝ (S.φ x u) w * S.η x v) • S.ξ x +
        (α ^ 2 * inner ℝ u w) • v -
        ((α ^ 2 + β) * S.η x u * S.η x w) • v +
        ((α * β - α) * inner ℝ (S.φ x u) w) • v +
        ((α * β - α) * inner ℝ u w) • S.φ x v -
        (α * β * S.η x u * S.η x w) • S.φ x v := by
  let _ : ContMDiffCovariantDerivative (genSymConn S (fun _ ↦ α) (fun _ ↦ β)) ∞ :=
    contMDiffCovariantDerivative_genSymConn S contMDiff_const contMDiff_const
  rw [CovariantDerivative.curvatureTensor_congr
      (cov := genSymConnConst S α β) (cov' := genSymConn S (fun _ ↦ α) (fun _ ↦ β))
      (fun σ _ y ↦ by rw [genSymConnConst_def]) x,
    prop2_curvatureTensor h contMDiff_const contMDiff_const x u v w]
  have hmc (c : ℝ) (z : TangentSpace I x) : mvfderiv I (fun _ : M ↦ c) x z = 0 := by
    rw [mvfderiv, mfderiv_const]
    simp
  simp only [hmc, zero_mul, zero_smul, add_zero, sub_zero]
  module

/-- **Section 3, Eq. `(20)`**: `R̅(u, v) ξ = α η(v) φ u + (β - 1) η(v) u - (β - 1) η(u) v -
α η(u) φ v`. -/
theorem curvatureTensor_genSymConnConst_ξ_right [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (h : S.IsParaSasakian)
    (α β : ℝ) (x : M) (u v : TangentSpace I x) :
    (genSymConnConst S α β).curvatureTensor x u v (S.ξ x) =
      (α * S.η x v) • S.φ x u + ((β - 1) * S.η x v) • u -
        ((β - 1) * S.η x u) • v - (α * S.η x u) • S.φ x v := by
  rw [curvatureTensor_genSymConnConst h α β x u v (S.ξ x), h.curvatureTensor_ξ_right x u v,
    S.inner_ξ_right, S.inner_ξ_right, S.inner_ξ_right, S.inner_ξ_right, S.η_φ, S.η_φ, S.η_ξ]
  module

/-- **Section 3, Eq. `(21)`**: `R̅(ξ, v) ξ = (1 - β) φ² v - α φ v`. -/
theorem curvatureTensor_genSymConnConst_ξ_left_right [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (h : S.IsParaSasakian)
    (α β : ℝ) (x : M) (v : TangentSpace I x) :
    (genSymConnConst S α β).curvatureTensor x (S.ξ x) v (S.ξ x) =
      (1 - β) • S.φ x (S.φ x v) - α • S.φ x v := by
  rw [curvatureTensor_genSymConnConst_ξ_right h α β x (S.ξ x) v, S.φ_ξ, S.η_ξ, S.φ_apply_φ]
  module

end Prop2AndConsequences

section RicciAndScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem sum_inner_basis {ι : Type*} [Fintype ι] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : OrthonormalBasis ι ℝ V) (u v : V) :
    ∑ i, inner ℝ (b i) u * inner ℝ (b i) v = inner ℝ u v := by
  simpa [real_inner_comm] using b.sum_inner_mul_inner u v

/-- **Section 3, Theorem 4 (Eq. `(23)`)**: Ricci tensor of the generalized symmetric metric
connection `∇̅` on a `(2n + 1)`-dimensional `apapR` para-Sasaki-like manifold
(`n = halfDim I M`). -/
theorem ricciTensor_genSymConnConst [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (hap : IsApapR S) (h : S.IsParaSasakian) (α β : ℝ) (x : M) (u v : TangentSpace I x) :
    (genSymConnConst S α β).ricciTensor x u v =
      (leviCivitaConnection I M).ricciTensor x u v +
        (β ^ 2 - β + (1 - 2 * (halfDim I M : ℝ)) * α ^ 2) * inner ℝ u v +
        ((2 * (halfDim I M : ℝ) + 1) * β - β ^ 2 +
          (2 * (halfDim I M : ℝ) - 1) * α ^ 2) * (S.η x u * S.η x v) +
        ((α * β - α) * (2 - 2 * (halfDim I M : ℝ)) + α) * inner ℝ u (S.φ x v) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : ∑ i, inner ℝ (b i) (S.φ x (b i)) = 0 := by
    rw [← LinearMap.trace_eq_sum_inner (S.φ x) b, hap.trace_φ_eq_zero x]
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      2 * (halfDim I M : ℝ) + 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hap.finrank_eq_two_mul_halfDim_add_one x
  have hη_sq : ∑ i, S.η x (b i) * S.η x (b i) = 1 := by
    simpa only [S.inner_ξ_right, S.η_ξ] using sum_inner_basis b (S.ξ x) (S.ξ x)
  have hη_u : ∑ i, S.η x (b i) * inner ℝ (b i) u = S.η x u := by
    simpa only [S.inner_ξ_left, S.inner_ξ_right] using sum_inner_basis b (S.ξ x) u
  have hη_v : ∑ i, inner ℝ (b i) v * S.η x (b i) = S.η x v := by
    simpa only [S.inner_ξ_right] using sum_inner_basis b v (S.ξ x)
  have hη_φv : ∑ i, inner ℝ (b i) (S.φ x v) * S.η x (b i) = 0 := by
    simpa only [S.inner_ξ_right, S.η_φ] using sum_inner_basis b (S.φ x v) (S.ξ x)
  have hη_φu : ∑ i, inner ℝ (b i) (S.φ x u) * S.η x (b i) = 0 := by
    simpa only [S.inner_ξ_right, S.η_φ] using sum_inner_basis b (S.φ x u) (S.ξ x)
  have hφ_uv : ∑ i, inner ℝ (b i) (S.φ x u) * inner ℝ (b i) (S.φ x v) =
      inner ℝ u v - S.η x u * S.η x v := by
    rw [sum_inner_basis b (S.φ x u) (S.φ x v), S.inner_φ_φ']
  have hφv_u : ∑ i, inner ℝ (b i) (S.φ x v) * inner ℝ (b i) u = inner ℝ u (S.φ x v) := by
    rw [sum_inner_basis b (S.φ x v) u, real_inner_comm (S.φ x v) u]
  have hv_φu : ∑ i, inner ℝ (b i) v * inner ℝ (b i) (S.φ x u) = inner ℝ u (S.φ x v) := by
    rw [sum_inner_basis b v (S.φ x u), S.inner_φ_right, real_inner_comm (S.φ x v) u]
  rw [(genSymConnConst S α β).ricciTensor_eq_sum_inner x b u v,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u v]
  have hterm (i) :
      inner ℝ (b i) ((genSymConnConst S α β).curvatureTensor x (b i) u v) =
        inner ℝ (b i) ((leviCivitaConnection I M).curvatureTensor x (b i) u v) +
          ((α - α * β) * inner ℝ u v + (2 * β - β ^ 2) * inner ℝ (S.φ x u) v) *
            inner ℝ (b i) (S.φ x (b i)) +
          ((α ^ 2 + β) * inner ℝ u v + α * β * inner ℝ (S.φ x u) v) *
            (S.η x (b i) * S.η x (b i)) +
          ((α ^ 2 + β) * S.η x u * S.η x v + (α - α * β) * inner ℝ (S.φ x u) v -
            α ^ 2 * inner ℝ u v) * 1 +
          (α * β * S.η x u * S.η x v) * inner ℝ (b i) (S.φ x (b i)) +
          (β ^ 2 - 2 * β) * (inner ℝ (b i) (S.φ x u) * inner ℝ (b i) (S.φ x v)) -
          (α ^ 2 + β) * S.η x u * (inner ℝ (b i) v * S.η x (b i)) -
          α * β * S.η x u * (inner ℝ (b i) (S.φ x v) * S.η x (b i)) +
          α ^ 2 * (inner ℝ (b i) v * inner ℝ (b i) u) -
          (α ^ 2 + β) * S.η x v * (S.η x (b i) * inner ℝ (b i) u) +
          (α * β - α) * (inner ℝ (b i) (S.φ x v) * inner ℝ (b i) u) +
          (α * β - α) * (inner ℝ (b i) v * inner ℝ (b i) (S.φ x u)) -
          α * β * S.η x v * (inner ℝ (b i) (S.φ x u) * S.η x (b i)) := by
    rw [curvatureTensor_genSymConnConst h α β x (b i) u v]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, b.inner_eq_one,
      S.inner_ξ_right]
    rw [S.inner_φ_left x (b i) v, S.inner_φ_left x u v]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, hη_sq, hη_u,
    hη_v, hη_φv, hη_φu, hφ_uv, hφv_u, hv_φu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hdim]
  rw [sum_inner_basis b v u, real_inner_comm v u, S.inner_φ_right x u v]
  ring

/-- Symmetry of the generalized Ricci tensor `Ric̅(u, v) = Ric̅(v, u)`. -/
theorem ricciTensor_genSymConnConst_comm [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (hap : IsApapR S) (h : S.IsParaSasakian) (α β : ℝ) (x : M) (u v : TangentSpace I x) :
    (genSymConnConst S α β).ricciTensor x u v = (genSymConnConst S α β).ricciTensor x v u := by
  have hsymm := IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x u v
  have hφ : inner ℝ u (S.φ x v) = inner ℝ v (S.φ x u) := by
    rw [S.inner_φ_right]
    exact real_inner_comm _ _
  rw [ricciTensor_genSymConnConst hap h α β x u v, ricciTensor_genSymConnConst hap h α β x v u,
    hsymm, real_inner_comm u v, hφ]
  ring

/-- Generalized Ricci curvature along `ξ` (right slot): `Ric̅(u, ξ) = 2n (β - 1) η(u)`. -/
theorem ricciTensor_genSymConnConst_ξ_right [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (hap : IsApapR S) (h : S.IsParaSasakian) (α β : ℝ) (x : M) (u : TangentSpace I x) :
    (genSymConnConst S α β).ricciTensor x u (S.ξ x) =
      2 * (halfDim I M : ℝ) * (β - 1) * S.η x u := by
  rw [ricciTensor_genSymConnConst hap h α β x u (S.ξ x), h.ricciTensor_ξ_right x u,
    S.inner_ξ_right, S.φ_ξ, inner_zero_right, S.η_ξ, hap.finrank_eq_two_mul_halfDim_add_one x]
  push_cast
  ring

/-- Generalized Ricci curvature along `ξ` (left slot): `Ric̅(ξ, u) = 2n (β - 1) η(u)`. -/
theorem ricciTensor_genSymConnConst_ξ_left [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (hap : IsApapR S) (h : S.IsParaSasakian) (α β : ℝ) (x : M) (u : TangentSpace I x) :
    (genSymConnConst S α β).ricciTensor x (S.ξ x) u =
      2 * (halfDim I M : ℝ) * (β - 1) * S.η x u := by
  rw [ricciTensor_genSymConnConst_comm hap h α β x (S.ξ x) u,
    ricciTensor_genSymConnConst_ξ_right hap h α β x u]

/-- **Section 3, Theorem 5 (Eq. `(24)`)**:
`scal̅ = scal + 2n (β² + (1 - 2n) α²)` where `n = halfDim I M`. -/
theorem scalarCurvature_genSymConnConst [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (hap : IsApapR S) (h : S.IsParaSasakian) (α β : ℝ) (x : M) :
    (genSymConnConst S α β).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature x +
        2 * (halfDim I M : ℝ) * (β ^ 2 + (1 - 2 * (halfDim I M : ℝ)) * α ^ 2) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : ∑ i, inner ℝ (b i) (S.φ x (b i)) = 0 := by
    rw [← LinearMap.trace_eq_sum_inner (S.φ x) b, hap.trace_φ_eq_zero x]
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      2 * (halfDim I M : ℝ) + 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hap.finrank_eq_two_mul_halfDim_add_one x
  have hη_sq : ∑ i, S.η x (b i) * S.η x (b i) = 1 := by
    simpa only [S.inner_ξ_right, S.η_ξ] using sum_inner_basis b (S.ξ x) (S.ξ x)
  rw [(genSymConnConst S α β).scalarCurvature_eq_sum x b,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  simp_rw [ricciTensor_genSymConnConst hap h α β x]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, b.inner_eq_one, htr, hη_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdim]
  ring

end RicciAndScalar

end Papers.arxiv_2304_00911

end
