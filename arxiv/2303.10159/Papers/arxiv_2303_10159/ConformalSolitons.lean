module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehraj Ahmad Lone, Towseef Ali Wani,
   "Conformal Ricci solitons on generalized ($\kappa, \mu$)-space forms", arXiv:2303.10159,
   https://arxiv.org/abs/2303.10159, DOI: https://doi.org/10.1142/S0219887822502267. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10159.CurvatureIdentities

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Conformal Ricci Solitons on Generalized $(\kappa, \mu)$-Space Forms

Formalization of Section 3 (Theorems 3.1, 3.2, and 3.3) of Lone–Wani (`arXiv:2303.10159`,
`solitons.tex`) under standard Lean axioms, built on `IsConformalRicciSoliton`,
`TauCeti.Manifold.AlmostContactMetricStructure.hOp`, and `ContactGeometry`:

- **Theorem 3.1**: Soliton constant formula `λ = 2n(f₁ - f₃) + p/2 + 1/(2n + 1)` under
  `∇_ξ ξ = 0` and pointwise `ξ(η(V)) = 0` (`soliton_lambda_eq_of_covDeriv_ξ_ξ`,
  `theorem_3_1_of_covDeriv_ξ_ξ`, `theorem_3_1_of_isContactMetric`, and `(2.5)` variants
  `soliton_lambda_eq_of_mvfderiv_η_ξ`, `theorem_3_1_shrinking`, `theorem_3_1_steady`,
  `theorem_3_1_expanding`, `theorem_3_1`), with repaired shrinking/steady/expanding classification.
- **Theorem 3.2**: On a `(2n + 1)`-dimensional Ricci semi-symmetric generalized `(κ, μ)`-space
  form admitting a conformal Ricci soliton with `f₄ = f₆` and `f₁ ≠ f₃`, `M` is Einstein with
  `Ric = 2n(f₁ - f₃) g` and `V` is a conformal Killing vector field (`theorem_3_2`).
- **Theorem 3.3**: On a `(2n + 1)`-dimensional preconnected generalized `(κ, μ)`-space form
  satisfying `(2.5)` and nonvanishing `dη ≠ 0`, a conformal Ricci soliton whose potential `V` is
  pointwise collinear with `ξ` (`V = b ξ`) has constant `b`, is Einstein, and has scalar
  curvature `r = 2n(2n + 1)(f₁ - f₃)` (`theorem_3_3`, `theorem_3_3_collinear`,
  `theorem_3_3_of_ne`, and `theorem_3_3_of_isContactMetric`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10159

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

section ConformalSolitons

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_horiz_nonnull
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n) (x : M) :
    ∃ u : TangentSpace I x, S.η x u = 0 ∧ inner ℝ u u ≠ 0 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  by_contra hall
  push Not at hall
  have he_col : ∀ i, e i = S.η x (e i) • S.ξ x := by
    intro i
    have hηi : S.η x (e i - S.η x (e i) • S.ξ x) = 0 := by simp
    have hi0 := hall (e i - S.η x (e i) • S.ξ x) hηi
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hi0
    exact hi0
  have hsum_η2 : (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      S.η x (e i) * S.η x (e i)) = 1 := by
    simpa [S.inner_ξ_left, S.inner_ξ_right, S.η_ξ] using e.sum_inner_mul_inner (S.ξ x) (S.ξ x)
  have hsum_e : (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      inner ℝ (e i) (e i)) = 2 * (n : ℝ) + 1 := by
    have hb_self : ∀ i, inner ℝ (e i) (e i) = 1 := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, e.norm_eq_one i, one_pow]
    have hfin : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := hdim
    simp only [hb_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hfin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hsum_eq : (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      inner ℝ (e i) (e i)) = 1 := by
    calc (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), inner ℝ (e i) (e i))
        = ∑ i, S.η x (e i) * S.η x (e i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [he_col i]
          rw [inner_smul_left, inner_smul_right, S.inner_ξ_ξ, RCLike.conj_to_real]; ring
      _ = 1 := hsum_η2
  have : n = 0 := Nat.cast_eq_zero.mp (by linarith : (n : ℝ) = 0)
  omega

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem apply_eq_of_mvfderiv_eq_zero [PreconnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hzero : ∀ (x : M) (u : TangentSpace I x), mvfderiv I g x u = 0) (x y : M) :
    g x = g y :=
  (hg.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext fun u ↦ hzero z u)) x y

/-! ### 1. Theorem 3.1: Conformal Ricci Soliton Classification -/

/-- **Theorem 3.1 (minimal geodesic-Reeb soliton constant identity)** of Lone–Wani
(`arXiv:2303.10159`, line 270–280): on a `(2n + 1)`-dimensional generalized `(κ, μ)`-space form
admitting a conformal Ricci soliton `(V, λ, p)` with `∇_ξ ξ = 0` and `ξ(η(V)) = 0` at `x`, the
soliton constant satisfies `λ = 2n(f₁ - f₃) + p / 2 + 1 / (2n + 1)`. -/
theorem soliton_lambda_eq_of_covDeriv_ξ_ξ
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (x : M) (hξ : leviCivitaConnection I M S.ξ x (S.ξ x) = 0)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    lam = 2 * (n : ℝ) * (f₁ x - f₃ x) + (p x / 2 + 1 / (2 * (n : ℝ) + 1)) := by
  obtain ⟨hV, hsol_eq⟩ := isConformalRicciSoliton_iff.mp hsol
  have heq := hsol_eq x (S.ξ x) (S.ξ x)
  have hcov := S.covDerivEta_eq_inner_covDeriv_ξ S.ξ hV x
  rw [S.covDerivEta_def, hξ, inner_zero_left, hηV, zero_sub, neg_eq_zero] at hcov
  have hlie : TauCeti.Manifold.lieDerivMetric I V x (S.ξ x) (S.ξ x) = 0 := by
    rw [TauCeti.Manifold.lieDerivMetric_apply, S.inner_ξ_right, S.inner_ξ_left, hcov]; ring
  rw [hlie, hgm.ricciTensor_ξ_right hdim x (S.ξ x), S.η_ξ, S.inner_ξ_ξ, hdim] at heq
  push_cast at heq
  linear_combination -(1 / 2 : ℝ) * heq

/-- **Theorem 3.1 (minimal geodesic-Reeb classification)** of Lone–Wani (`arXiv:2303.10159`,
lines 245–283): repaired shrinking, steady, and expanding equivalence under `∇_ξ ξ = 0` and
pointwise `ξ(η(V)) = 0`. -/
theorem theorem_3_1_of_covDeriv_ξ_ξ
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (x : M) (hξ : leviCivitaConnection I M S.ξ x (S.ξ x) = 0)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    (IsShrinking lam ↔ 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1) < p x) ∧
      (IsSteady lam ↔ p x = 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1)) ∧
      (IsExpanding lam ↔ p x < 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1)) := by
  have hlam := soliton_lambda_eq_of_covDeriv_ξ_ξ hgm hdim hsol x hξ hηV
  have hrel : 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1) - p x =
      -2 * (2 * (n : ℝ) * (f₁ x - f₃ x) + (p x / 2 + 1 / (2 * (n : ℝ) + 1))) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [isShrinking_iff, hlam]; constructor <;> intro h <;> linarith
  · rw [isSteady_iff, hlam]
    exact ⟨fun heq ↦ by linear_combination 2 * heq,
      fun heq ↦ by linear_combination (1 / 2 : ℝ) * heq⟩
  · rw [isExpanding_iff, hlam]; constructor <;> intro h <;> linarith

/-- **Theorem 3.1 (contact metric specialization)** of Lone–Wani (`arXiv:2303.10159`,
lines 245–283): on a contact metric generalized `(κ, μ)`-space form, `∇_ξ ξ = 0` holds
unconditionally via Blair's identity, yielding the classification from pointwise `ξ(η(V)) = 0`. -/
theorem theorem_3_1_of_isContactMetric
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hcm : S.IsContactMetric) (x : M)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    (IsShrinking lam ↔ 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1) < p x) ∧
      (IsSteady lam ↔ p x = 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1)) ∧
      (IsExpanding lam ↔ p x < 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1)) := by
  have ⟨ha₀, hcov⟩ := isAdaptedPhiTensor_and_covDeriv_ξ_of_isContactMetric hcm
  have hξ : leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
    rw [hcov x (S.ξ x), S.φ_ξ, ha₀.h_ξ, map_zero, neg_zero, sub_zero]
  exact theorem_3_1_of_covDeriv_ξ_ξ hgm hdim hsol x hξ hηV

/-- **Theorem 3.1 (soliton constant identity)** of Lone–Wani (`arXiv:2303.10159`, line 280):
on a `(2n + 1)`-dimensional generalized `(κ, μ)`-space form admitting a conformal Ricci soliton
`(V, λ, p)` with `∇_u ξ = (f₃ - f₁) φ u + (f₆ - f₄) φ(h u)` and `ξ(η(V)) = 0` at `x`, the
soliton constant satisfies `λ = 2n(f₁ - f₃) + p / 2 + 1 / (2n + 1)`. -/
theorem soliton_lambda_eq_of_mvfderiv_η_ξ
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (x : M)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    lam = 2 * (n : ℝ) * (f₁ x - f₃ x) + (p x / 2 + 1 / (2 * (n : ℝ) + 1)) :=
  soliton_lambda_eq_of_covDeriv_ξ_ξ hgm hdim hsol x
    (hr.covDeriv_ξ_ξ hgm.isAdaptedPhiTensor x) hηV

/-- **Theorem 3.1 (shrinking case)** of Lone–Wani (`arXiv:2303.10159`, line 248, repaired
inequality direction under `(1.1)`). -/
theorem theorem_3_1_shrinking
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (x : M)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    IsShrinking lam ↔ 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1) < p x :=
  (theorem_3_1_of_covDeriv_ξ_ξ hgm hdim hsol x
    (hr.covDeriv_ξ_ξ hgm.isAdaptedPhiTensor x) hηV).1

/-- **Theorem 3.1 (steady case)** of Lone–Wani (`arXiv:2303.10159`, line 249). -/
theorem theorem_3_1_steady
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (x : M)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    IsSteady lam ↔ p x = 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1) :=
  (theorem_3_1_of_covDeriv_ξ_ξ hgm hdim hsol x
    (hr.covDeriv_ξ_ξ hgm.isAdaptedPhiTensor x) hηV).2.1

/-- **Theorem 3.1 (expanding case)** of Lone–Wani (`arXiv:2303.10159`, line 250, repaired
inequality direction under `(1.1)`). -/
theorem theorem_3_1_expanding
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (x : M)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    IsExpanding lam ↔ p x < 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1) :=
  (theorem_3_1_of_covDeriv_ξ_ξ hgm hdim hsol x
    (hr.covDeriv_ξ_ξ hgm.isAdaptedPhiTensor x) hηV).2.2

/-- **Theorem 3.1** of Lone–Wani (`arXiv:2303.10159`, lines 245–252): repaired shrinking, steady,
and expanding equivalence for conformal Ricci solitons on a generalized `(κ, μ)`-space form. -/
theorem theorem_3_1
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (x : M)
    (hηV : mvfderiv I (fun y ↦ S.η y (V y)) x (S.ξ x) = 0) :
    (IsShrinking lam ↔ 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1) < p x) ∧
      (IsSteady lam ↔ p x = 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1)) ∧
      (IsExpanding lam ↔ p x < 4 * (n : ℝ) * (f₃ x - f₁ x) - 2 / (2 * (n : ℝ) + 1)) :=
  theorem_3_1_of_covDeriv_ξ_ξ hgm hdim hsol x
    (hr.covDeriv_ξ_ξ hgm.isAdaptedPhiTensor x) hηV

/-! ### 2. Theorem 3.2: Ricci Semi-Symmetric Generalized `(κ, μ)`-Space Forms -/

/-- **Theorem 3.2** of Lone–Wani (`arXiv:2303.10159`, lines 284–337): on a `(2n + 1)`-dimensional
Ricci semi-symmetric generalized `(κ, μ)`-space form admitting a conformal Ricci soliton `(V, λ, p)`
with `f₄ = f₆` and `f₁ ≠ f₃`, the Ricci tensor is `Ric = 2n(f₁ - f₃) g`, `M` is Einstein, and
`V` is a conformal Killing vector field. -/
theorem theorem_3_2
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsemi : (leviCivitaConnection I M).IsRicciPseudosymmetric 0)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hf₄₆ : ∀ x : M, f₄ x = f₆ x) (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x) :
    (∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        (2 * (n : ℝ) * (f₁ x - f₃ x)) * inner ℝ u v) ∧
      (leviCivitaConnection I M).IsEinstein ∧
      TauCeti.Manifold.IsConformalKillingField I V := by
  have hric : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        (2 * (n : ℝ) * (f₁ x - f₃ x)) * inner ℝ u v := by
    intro x u v
    have hs := (((leviCivitaConnection I M).isRicciPseudosymmetricAt_iff x 0).mp
      (((leviCivitaConnection I M).isRicciPseudosymmetric_iff_forall 0).mp hsemi x)) (S.ξ x) u
    have hsw := congrArg (fun B ↦ B v (S.ξ x)) hs
    simp only [LinearMap.endoDeriv02_apply, zero_smul, LinearMap.zero_apply] at hsw
    have hR1 : S.η x ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v) =
        (f₁ x - f₃ x) * (inner ℝ u v - S.η x v * S.η x u) := by
      rw [hgm.curvatureTensor_ξ_left x u v, hf₄₆ x, sub_self, zero_smul, add_zero, map_smul,
        map_sub, map_smul, map_smul, S.η_ξ, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    have hR2 : (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u (S.ξ x) =
        (f₁ x - f₃ x) • (S.η x u • S.ξ x - u) := by
      rw [hgm.curvatureTensor_ξ x (S.ξ x) u, hf₄₆ x, sub_self, zero_smul, add_zero, S.η_ξ,
        one_smul]
    rw [hgm.ricciTensor_ξ_right hdim x _, hR1, hR2, map_smul, map_sub, map_smul, smul_eq_mul,
      smul_eq_mul, hgm.ricciTensor_ξ_right hdim x v,
      IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
        (torsion_leviCivitaConnection_eq_zero I) x v u] at hsw
    have hfac : (f₁ x - f₃ x) * ((leviCivitaConnection I M).ricciTensor x u v -
        (2 * (n : ℝ) * (f₁ x - f₃ x)) * inner ℝ u v) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) (hf₁₃ x)
    · exact sub_eq_zero.mp h0
  refine ⟨hric, ?_, ?_⟩
  · rw [(leviCivitaConnection I M).isEinstein_iff]
    intro x
    have hpos : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
      change 1 ≤ Module.finrank ℝ E; omega
    rw [(leviCivitaConnection I M).isEinsteinAt_iff_exists_ricciTensor_eq_smul x hpos]
    refine ⟨2 * (n : ℝ) * (f₁ x - f₃ x), ?_⟩
    ext u v; simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply, hric x u v]
  · obtain ⟨hV, hsol_eq⟩ := isConformalRicciSoliton_iff.mp hsol
    rw [TauCeti.Manifold.isConformalKillingField_iff]
    refine ⟨fun x ↦ lam - 2 * (n : ℝ) * (f₁ x - f₃ x) -
      (p x / 2 + 1 / (2 * (n : ℝ) + 1)), ?_⟩
    rw [TauCeti.Manifold.isConformalKillingFieldWith_iff_lieDerivMetric_eq]
    refine ⟨hV, fun x u v ↦ ?_⟩
    have heq := hsol_eq x u v
    rw [hric x u v, hdim] at heq
    push_cast at heq; linear_combination heq

/-! ### 3. Theorem 3.3: Potential Collinear with the Reeb Vector Field -/

private theorem theorem_3_3_core
    [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) {c₁ c₂ : M → ℝ}
    (hre : ∀ (x : M) (u : TangentSpace I x),
      leviCivitaConnection I M S.ξ x u = c₁ x • S.φ x u + c₂ x • S.φ x (h x u))
    (hdη : ∀ x : M, ∃ (X Y : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧
        (∀ y : M, S.η y (X y) = 0) ∧ (∀ y : M, S.η y (Y y) = 0) ∧ S.twoDEta X Y x ≠ 0)
    {b : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I (b • S.ξ) lam p) :
    (∀ x y : M, b x = b y) ∧ (leviCivitaConnection I M).IsEinstein ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x =
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (f₁ x - f₃ x)) := by
  obtain ⟨hV, hsol_eq⟩ := isConformalRicciSoliton_iff.mp hsol
  have hb : ContMDiff I 𝓘(ℝ) ∞ b := (S.contMDiff_η_apply hV).congr fun y ↦ by simp
  have ha := hgm.isAdaptedPhiTensor
  have hcov_bξ : ∀ (x : M) (u : TangentSpace I x),
      leviCivitaConnection I M (b • S.ξ) x u =
        mvfderiv I b x u • S.ξ x + b x • leviCivitaConnection I M S.ξ x u := fun x u ↦ by
    have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
    rw [hcov.leibniz (S.mdifferentiableAt_ξ x) (hb.contMDiffAt.mdifferentiableAt (by simp))
      (Set.mem_univ x), add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  have hraw : ∀ (x : M) (u v : TangentSpace I x),
      mvfderiv I b x u * S.η x v + mvfderiv I b x v * S.η x u +
        2 * b x * c₂ x * inner ℝ (S.φ x (h x u)) v +
        2 * (leviCivitaConnection I M).ricciTensor x u v =
        (2 * lam - (p x + 2 / (2 * (n : ℝ) + 1))) * inner ℝ u v := by
    intro x u v
    have heq := hsol_eq x u v
    have hinv2 : (2 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) = 2 / (2 * (n : ℝ) + 1) := by push_cast; ring
    rw [TauCeti.Manifold.lieDerivMetric_apply, hcov_bξ x u, hcov_bξ x v, hre x u, hre x v,
      hdim, hinv2] at heq
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      S.inner_ξ_left, S.inner_ξ_right, RCLike.conj_to_real] at heq
    rw [S.inner_φ_left x u v, ← ha.inner_φ_h x u v] at heq
    linear_combination heq
  have hvan_term : ∀ (x : M) (u v : TangentSpace I x),
      b x * c₂ x * inner ℝ (S.φ x (h x u)) v = 0 := by
    intro x u v
    let u₀ : TangentSpace I x := u - S.η x u • S.ξ x
    have hu₀_η : S.η x u₀ = 0 := by simp [u₀]
    have hu₀_h : h x u₀ = h x u := by simp [u₀, ha.h_ξ]
    have h1 := hraw x u₀ (S.φ x (h x u₀))
    have h2 := hraw x (S.φ x u₀) (h x u₀)
    have hric1 : (leviCivitaConnection I M).ricciTensor x u₀ (S.φ x (h x u₀)) =
        (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) * inner ℝ u₀ (S.φ x (h x u₀)) := by
      rw [hgm.ricciTensor_eq hdim x u₀ (S.φ x (h x u₀)),
        S.inner_φ_right x (h x u₀) (h x u₀), S.inner_φ_self x (h x u₀)]
      simp only [hu₀_η, S.η_φ, mul_zero, sub_zero, neg_zero, add_zero]
    have hric2 : (leviCivitaConnection I M).ricciTensor x (S.φ x u₀) (h x u₀) =
        -(2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) * inner ℝ u₀ (S.φ x (h x u₀)) := by
      rw [hgm.ricciTensor_eq hdim x (S.φ x u₀) (h x u₀)]
      simp only [S.η_φ, ha.η_apply, mul_zero, sub_zero, ha.h_φ, inner_neg_left, S.inner_φ_self,
        neg_zero, add_zero, S.inner_φ_left]
      ring
    simp only [hu₀_η, S.η_φ, mul_zero, zero_add, S.inner_φ_φ', ha.η_apply, sub_zero, hric1] at h1
    simp only [S.η_φ, ha.η_apply, mul_zero, zero_add, ha.φ_h_φ,
      S.inner_φ_left x u₀ (h x u₀), hric2] at h2
    rcases mul_eq_zero.mp (by linarith : (b x * c₂ x) * inner ℝ (h x u₀) (h x u₀) = 0) with
      hbc | hh0
    · rw [hbc, zero_mul]
    · rw [inner_self_eq_zero, hu₀_h] at hh0
      rw [hh0, map_zero, inner_zero_left, mul_zero]
  have h34 : ∀ (x : M) (u v : TangentSpace I x),
      mvfderiv I b x u * S.η x v + mvfderiv I b x v * S.η x u +
        2 * (leviCivitaConnection I M).ricciTensor x u v =
        (2 * lam - (p x + 2 / (2 * (n : ℝ) + 1))) * inner ℝ u v := fun x u v ↦ by
    linear_combination hraw x u v - 2 * hvan_term x u v
  have h36 : ∀ x : M, mvfderiv I b x (S.ξ x) =
      lam - (p x / 2 + 1 / (2 * (n : ℝ) + 1)) - 2 * (n : ℝ) * (f₁ x - f₃ x) := fun x ↦ by
    have h1 := h34 x (S.ξ x) (S.ξ x)
    rw [S.η_ξ, S.inner_ξ_ξ, hgm.ricciTensor_ξ_right hdim x (S.ξ x), S.η_ξ] at h1
    linear_combination (1 / 2 : ℝ) * h1
  have h37 : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I b x u = mvfderiv I b x (S.ξ x) * S.η x u := fun x u ↦ by
    have h1 := h34 x u (S.ξ x)
    rw [S.η_ξ, S.inner_ξ_right, hgm.ricciTensor_ξ_right hdim x u] at h1
    linear_combination h1 - 2 * S.η x u * h36 x
  have hdb_ξ : ∀ x : M, mvfderiv I b x (S.ξ x) = 0 := by
    intro x
    have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    obtain ⟨X, Y, hX, hY, hηX, hηY, h2d⟩ := hdη x
    have hηX' : (fun y ↦ S.η y (X y)) = fun _ ↦ (0 : ℝ) := funext hηX
    have hηY' : (fun y ↦ S.η y (Y y)) = fun _ ↦ (0 : ℝ) := funext hηY
    have hbX : (fun y ↦ mvfderiv I b y (X y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      rw [h37 y (X y), hηX y, mul_zero]
    have hbY : (fun y ↦ mvfderiv I b y (Y y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      rw [h37 y (Y y), hηY y, mul_zero]
    have hbr_b : mvfderiv I b x (mlieBracket I X Y x) = 0 := by
      simp only [mvfderiv_mlieBracket (hb.contMDiffAt (x := x)) (by simp)
        (hX.contMDiffAt.mdifferentiableAt (by simp))
        (hY.contMDiffAt.mdifferentiableAt (by simp)),
        hbY, hbX, mvfderiv_const, zero_apply, sub_zero]
    have h2d_eq : S.twoDEta X Y x = -S.η x (mlieBracket I X Y x) := by
      simp only [S.twoDEta_def, hηY', hηX', mvfderiv_const, zero_apply, sub_zero, zero_sub]
    have hη_br : S.η x (mlieBracket I X Y x) ≠ 0 :=
      fun h0 ↦ h2d (by rw [h2d_eq, h0, neg_zero])
    have h37_br := h37 x (mlieBracket I X Y x)
    rw [hbr_b] at h37_br
    exact (mul_eq_zero.mp h37_br.symm).resolve_right hη_br
  have hdb_zero : ∀ (x : M) (u : TangentSpace I x), mvfderiv I b x u = 0 := fun x u ↦ by
    rw [h37 x u, hdb_ξ x, zero_mul]
  have hric : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        (2 * (n : ℝ) * (f₁ x - f₃ x)) * inner ℝ u v := fun x u v ↦ by
    have h1 := h34 x u v; rw [hdb_zero x u, hdb_zero x v] at h1
    have h2 := h36 x; rw [hdb_ξ x] at h2
    linear_combination (1 / 2 : ℝ) * h1 - inner ℝ u v * h2
  refine ⟨apply_eq_of_mvfderiv_eq_zero hb hdb_zero, ?_, ?_⟩
  · rw [(leviCivitaConnection I M).isEinstein_iff]
    intro x
    have hpos : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
      change 1 ≤ Module.finrank ℝ E; omega
    rw [(leviCivitaConnection I M).isEinsteinAt_iff_exists_ricciTensor_eq_smul x hpos]
    refine ⟨2 * (n : ℝ) * (f₁ x - f₃ x), ?_⟩
    ext u v; simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply, hric x u v]
  · intro x
    let e := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x e]
    have hb_self : ∀ i, inner ℝ (e i) (e i) = 1 := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, e.norm_eq_one i, one_pow]
    simp only [hric x, hb_self, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 from hdim,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

/-- **Theorem 3.3** of Lone–Wani (`arXiv:2303.10159`, lines 338–389): on a `(2n + 1)`-dimensional
preconnected generalized `(κ, μ)`-space form satisfying `(2.5)` and nonvanishing `dη ≠ 0`, any
conformal Ricci soliton with potential `V = b ξ` has constant `b` (with `b(f₆ - f₄) h = 0` derived
automatically), is Einstein, and has scalar curvature `r = 2n(2n + 1)(f₁ - f₃)`. -/
theorem theorem_3_3
    [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (hdη : ∀ x : M, ∃ (X Y : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ S.extDerivEta X Y x ≠ 0)
    {b : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I (b • S.ξ) lam p) :
    (∀ x y : M, b x = b y) ∧ (leviCivitaConnection I M).IsEinstein ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x =
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (f₁ x - f₃ x)) := by
  have ha := hgm.isAdaptedPhiTensor
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  refine theorem_3_3_core hgm hdim hr ?_ hsol
  intro x
  obtain ⟨X, Y, hX, hY, hd⟩ := hdη x
  let X' : Π y : M, TangentSpace I y := fun y ↦ X y - S.η y (X y) • S.ξ y
  let Y' : Π y : M, TangentSpace I y := fun y ↦ Y y - S.η y (Y y) • S.ξ y
  have hX' : CMDiff ∞ (T% X') := hX.sub_section ((S.contMDiff_η_apply hX).smul_section hξ)
  have hY' : CMDiff ∞ (T% Y') := hY.sub_section ((S.contMDiff_η_apply hY).smul_section hξ)
  refine ⟨X', Y', hX', hY', fun y ↦ by simp [X'], fun y ↦ by simp [Y'], ?_⟩
  rw [← S.two_mul_extDerivEta, hr.extDerivEta_eq ha hX' hY' x]
  have hφX' : S.φ x (X' x) = S.φ x (X x) := by simp [X', S.φ_ξ]
  have hinner : inner ℝ (S.φ x (X x)) (Y' x) = inner ℝ (S.φ x (X x)) (Y x) := by
    simp [Y', inner_sub_right, inner_smul_right, S.inner_ξ_right, S.η_φ]
  rw [hφX', hinner, ← hr.extDerivEta_eq ha hX hY x]
  exact mul_ne_zero two_ne_zero hd

/-- **Theorem 3.3 (pointwise collinear potential)** of Lone–Wani (`arXiv:2303.10159`,
lines 338–389): on a `(2n + 1)`-dimensional preconnected generalized `(κ, μ)`-space form
satisfying `(2.5)` and nonvanishing `dη ≠ 0`, any conformal Ricci soliton whose potential `V` is
pointwise collinear with the Reeb vector field `ξ` (`∀ x, ∃ c, V x = c • S.ξ x`) satisfies
`V = b₀ • S.ξ` for a constant `b₀ : ℝ`, is Einstein, and has scalar curvature
`r = 2n(2n + 1)(f₁ - f₃)`. -/
theorem theorem_3_3_collinear
    [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (hdη : ∀ x : M, ∃ (X Y : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ S.extDerivEta X Y x ≠ 0)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    (hcol : ∀ x : M, ∃ c : ℝ, V x = c • S.ξ x) :
    (∃ b₀ : ℝ, V = (fun _ : M ↦ b₀) • S.ξ) ∧ (leviCivitaConnection I M).IsEinstein ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x =
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (f₁ x - f₃ x)) := by
  let b : M → ℝ := fun x ↦ S.η x (V x)
  have hV : V = b • S.ξ := by
    funext x
    obtain ⟨c, hc⟩ := hcol x
    have hbc : b x = c := by simp [b, hc]
    change V x = b x • S.ξ x
    rw [hbc, hc]
  have hsol' : IsConformalRicciSoliton I (b • S.ξ) lam p := hV ▸ hsol
  obtain ⟨hb_const, hEin, hscal⟩ := theorem_3_3 hgm hdim hr hdη hsol'
  refine ⟨?_, hEin, hscal⟩
  by_cases hne : Nonempty M
  · let x₀ := Classical.arbitrary M
    refine ⟨b x₀, funext fun x ↦ ?_⟩
    rw [hV]
    change b x • S.ξ x = b x₀ • S.ξ x
    rw [hb_const x x₀]
  · exact ⟨0, funext fun x ↦ (hne ⟨x⟩).elim⟩

/-- **Theorem 3.3 (nondegenerate curvature case)** of Lone–Wani (`arXiv:2303.10159`,
lines 338–389): on a `(2n + 1)`-dimensional (`n ≥ 1`) preconnected generalized `(κ, μ)`-space
form satisfying `(2.5)` and `f₁ ≠ f₃`, nonvanishing `dη ≠ 0` holds automatically and any conformal
Ricci soliton with potential `V = b ξ` has constant `b`, is Einstein, and has scalar curvature
`r = 2n(2n + 1)(f₁ - f₃)`. -/
theorem theorem_3_3_of_ne
    [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    {b : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I (b • S.ξ) lam p) :
    (∀ x y : M, b x = b y) ∧ (leviCivitaConnection I M).IsEinstein ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x =
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (f₁ x - f₃ x)) :=
  theorem_3_3 hgm hdim hr
    (fun x ↦ hr.exists_extDerivEta_ne_zero_of_ne hgm.isAdaptedPhiTensor hdim hn (hf₁₃ x)) hsol

/-- **Theorem 3.3 (contact metric specialization)** of Lone–Wani (`arXiv:2303.10159`,
lines 338–389): on a `(2n + 1)`-dimensional (`n ≥ 1`) preconnected contact metric generalized
`(κ, μ)`-space form with `h = (1 / 2) 𝓛_ξ φ` (`S.hOp`), Blair's identity `∇_u ξ = -φ u - φ(h u)`
directly implies that any conformal Ricci soliton with `V = b ξ` has constant `b`, is Einstein, and
has scalar curvature `r = 2n(2n + 1)(f₁ - f₃)` without assuming `(2.5)` or `b(f₆ - f₄) = 0`. -/
theorem theorem_3_3_of_isContactMetric
    [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S S.hOp f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n) (hcm : S.IsContactMetric)
    {b : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I (b • S.ξ) lam p) :
    (∀ x y : M, b x = b y) ∧ (leviCivitaConnection I M).IsEinstein ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x =
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (f₁ x - f₃ x)) := by
  have hre : ∀ (x : M) (u : TangentSpace I x),
      leviCivitaConnection I M S.ξ x u =
        (-1 : ℝ) • S.φ x u + (-1 : ℝ) • S.φ x (S.hOp x u) := fun x u ↦ by
    rw [(isAdaptedPhiTensor_and_covDeriv_ξ_of_isContactMetric hcm).2 x u]; module
  refine theorem_3_3_core hgm hdim hre ?_ hsol
  intro x
  obtain ⟨u, huη, hunorm⟩ := exists_horiz_nonnull S hdim hn x
  obtain ⟨U, hU, hUu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  let X : Π y : M, TangentSpace I y := fun y ↦ U y - S.η y (U y) • S.ξ y
  let Y : Π y : M, TangentSpace I y := fun y ↦ S.φ y (X y)
  have hX : CMDiff ∞ (T% X) := hU.sub_section ((S.contMDiff_η_apply hU).smul_section hξ)
  have hY : CMDiff ∞ (T% Y) := S.contMDiff_φ_apply hX
  refine ⟨X, Y, hX, hY, fun y ↦ by simp [X], fun y ↦ S.η_φ y (X y), ?_⟩
  have h2d := S.isContactMetric_iff_twoDEta.mp hcm hX hY x
  have hXx : X x = u := by simp [X, hUu, huη]
  have hφYx : S.φ x (Y x) = -u := by simp [Y, hXx, S.φ_apply_φ, huη]
  rw [TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm_def, hXx, hφYx,
    inner_neg_right] at h2d
  rw [h2d]; exact fun h0 ↦ hunorm (by linarith)

end ConformalSolitons

end Papers.arxiv_2303_10159

end
