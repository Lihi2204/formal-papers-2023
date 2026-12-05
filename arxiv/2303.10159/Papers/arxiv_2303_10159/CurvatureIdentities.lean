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

public import Papers.arxiv_2303_10159.Defs

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Soliton Bridges and Section 2 Curvature Identities

Soliton bridges, conformal pressure smoothness, contact-metric adapted `φ`-tensor identity, and
Section 2 curvature and covariant-derivative recalls for Lone–Wani (`arXiv:2303.10159`):

1. **Conformal Ricci soliton bridges & pressure smoothness**:
   `isConformalRicciSoliton_iff_tauCeti`,
   `isConformalGradientRicciSoliton_iff_isConformalRicciSoliton`,
   `leviCivitaConnection_mgradient_eq_of_isConformalGradientRicciSoliton`,
   `contMDiff_p_of_isConformalRicciSoliton`, and
   `contMDiff_p_of_isConformalGradientRicciSoliton`.
2. **Contact-metric identity & Section 2 recalls (`(2.5)`–`(2.13)`)**:
   `isAdaptedPhiTensor_and_covDeriv_ξ_of_isContactMetric`, `curvatureTensor_ξ`,
   `curvatureTensor_ξ_left`, `ricciTensor_eq`, `ricciOperator_eq`, `ricciTensor_ξ_right`,
   `ricciOperator_ξ`, `scalarCurvature_eq`, `hasReebDerivativeFormula_of_isContactMetric`,
   `covDeriv_ξ_ξ_of_hasReebDerivativeFormula`, `covDerivEta_eq_of_hasReebDerivativeFormula`,
   `extDerivEta_eq_of_hasReebDerivativeFormula`, `exists_extDerivEta_ne_zero_of_ne`,
   `hasPhiCovariantFormula_of_isSasakian`, and `koufogiorgosSpaceForm_sub`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2303_10159

/-! ### 1. Conformal Ricci Soliton Bridges and Conformal Pressure Smoothness -/

section SolitonBridges

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Sign-convention bridge from `IsConformalRicciSoliton` (`(1.1)`) to
`TauCeti.Manifold.IsConformalRicciSoliton`. -/
theorem isConformalRicciSoliton_iff_tauCeti
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      TauCeti.Manifold.IsConformalRicciSoliton I V (-lam)
        (fun x ↦ -(p x + 4 / (Module.finrank ℝ E : ℝ))) :=
  Iff.rfl

/-- Pointwise characterization of `IsConformalRicciSoliton` matching equation `(1.1)`:
`𝓛_V g + 2 Ric = (2 λ - (p + 2 / dim M)) g`. -/
theorem isConformalRicciSoliton_iff
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I V x u v +
          2 * (leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v := by
  rw [isConformalRicciSoliton_iff_tauCeti, TauCeti.Manifold.isConformalRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- Pointwise characterization of `IsConformalGradientRicciSoliton` matching repaired `(1.2)`:
`Hess f + Ric = (λ - (p / 2 + 1 / dim M)) g`. -/
theorem isConformalGradientRicciSoliton_iff
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.hessian I f x u v + (leviCivitaConnection I M).ricciTensor x u v =
          (lam - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v := by
  rw [isConformalGradientRicciSoliton_def, isConformalRicciSoliton_iff]
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  constructor
  · rintro ⟨hf, _, h⟩
    refine ⟨hf, fun x u v ↦ ?_⟩
    have hx := h x u v
    rw [TauCeti.Manifold.lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v] at hx
    linear_combination (1 / 2 : ℝ) * hx
  · rintro ⟨hf, h⟩
    refine ⟨hf, TauCeti.Manifold.contMDiff_mgradient hf, fun x u v ↦ ?_⟩
    rw [TauCeti.Manifold.lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v]
    have hx := h x u v
    linear_combination 2 * hx

/-- Equivalence between `IsConformalGradientRicciSoliton` and `IsConformalRicciSoliton` with
potential `V = grad f`. -/
theorem isConformalGradientRicciSoliton_iff_isConformalRicciSoliton
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I f lam p ↔
      IsConformalRicciSoliton I (TauCeti.Manifold.mgradient I f) lam p := by
  rw [isConformalGradientRicciSoliton_def]
  exact and_iff_right hf

/-- On a conformal gradient Ricci soliton `(f, λ, p)`, the covariant derivative of `grad f`
satisfies `∇_u (grad f) = (λ - (p(x) / 2 + 1 / dim M)) u - Q u`. -/
theorem leviCivitaConnection_mgradient_eq_of_isConformalGradientRicciSoliton
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) x u =
      (lam - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) • u -
        TauCeti.Manifold.ricciOperator I x u := by
  apply ext_inner_right ℝ
  intro v
  have hs := (isConformalGradientRicciSoliton_iff.mp hsol).2 x u v
  rw [TauCeti.Manifold.hessian_def] at hs
  rw [inner_sub_left, inner_smul_left, TauCeti.Manifold.inner_ricciOperator]
  simp only [RCLike.conj_to_real]
  linarith

/-- Smoothness of the conformal pressure `p` of a conformal Ricci soliton on an odd-dimensional
manifold. -/
theorem contMDiff_p_of_isConformalRicciSoliton
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalRicciSoliton I V lam p)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) :
    ContMDiff I 𝓘(ℝ) ∞ p := by
  obtain ⟨hV, hsol_eq⟩ := isConformalRicciSoliton_iff.mp hsol
  intro x
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  let k₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  have hFk₀_ne : F k₀ x ≠ 0 := by
    rw [(hFeq k₀).self_of_nhds, e.localFrame_apply_of_mem_baseSet b hx]
    exact (e.basisAt b hx).ne_zero k₀
  have hGx_ne : inner ℝ (F k₀ x) (F k₀ x) ≠ 0 :=
    fun h ↦ hFk₀_ne (inner_self_eq_zero.mp h)
  have hL : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ TauCeti.Manifold.lieDerivMetric I V y (F k₀ y) (F k₀ y)) x :=
    TauCeti.Manifold.contMDiffAt_lieDerivMetric_apply hV
      (hF k₀).contMDiffAt (hF k₀).contMDiffAt
  have hR : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ (leviCivitaConnection I M).ricciTensor y (F k₀ y) (F k₀ y)) x :=
    (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply
      (hF k₀).contMDiffAt (hF k₀).contMDiffAt
  have hG : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (F k₀ y) (F k₀ y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (b := id) (hF k₀).contMDiffAt (hF k₀).contMDiffAt
  have hformula : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ 2 * lam - 2 / (Module.finrank ℝ E : ℝ) -
        (TauCeti.Manifold.lieDerivMetric I V y (F k₀ y) (F k₀ y) +
          2 * (leviCivitaConnection I M).ricciTensor y (F k₀ y) (F k₀ y)) /
          inner ℝ (F k₀ y) (F k₀ y)) x :=
    (contMDiffAt_const.sub contMDiffAt_const).sub
      ((hL.add ((contMDiffAt_const (c := (2 : ℝ))).mul hR)).div₀ hG hGx_ne)
  refine hformula.congr_of_eventuallyEq ?_
  filter_upwards [hG.continuousAt.eventually_ne hGx_ne] with y hGy
  have heq := hsol_eq y (F k₀ y) (F k₀ y)
  have hdiv :
      (TauCeti.Manifold.lieDerivMetric I V y (F k₀ y) (F k₀ y) +
        2 * (leviCivitaConnection I M).ricciTensor y (F k₀ y) (F k₀ y)) /
        inner ℝ (F k₀ y) (F k₀ y) =
      2 * lam - (p y + 2 / (Module.finrank ℝ E : ℝ)) := by
    rw [heq, mul_div_cancel_right₀ _ hGy]
  linarith

/-- Smoothness of the conformal pressure `p` of a conformal gradient Ricci soliton on an
odd-dimensional manifold. -/
theorem contMDiff_p_of_isConformalGradientRicciSoliton
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) :
    ContMDiff I 𝓘(ℝ) ∞ p :=
  contMDiff_p_of_isConformalRicciSoliton hsol.toIsConformalRicciSoliton hdim

end SolitonBridges

/-! ### 2. Contact-Metric Identity and Section 2 Recalls -/

section Section2Identities

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
  {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
  {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}

/-- On a contact metric manifold (`dη = Φ`), `h = S.hOp` is an adapted `φ`-tensor and satisfies
Blair's covariant derivative identity `∇_u ξ = -φ u - φ(h u)`. -/
theorem isAdaptedPhiTensor_and_covDeriv_ξ_of_isContactMetric (hcm : S.IsContactMetric) :
    IsAdaptedPhiTensor S S.hOp ∧
      ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M S.ξ x u = -S.φ x u - S.φ x (S.hOp x u) :=
  ⟨hcm.isAdaptedPhiTensor_hOp, hcm.covDeriv_ξ_eq⟩

/-- Curvature identity along `ξ` in the third slot:
`R(u, v) ξ = (f₁ - f₃) (η(v) u - η(u) v) + (f₄ - f₆) (η(v) h u - η(u) h v)`. -/
theorem curvatureTensor_ξ (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      (f₁ x - f₃ x) • (S.η x v • u - S.η x u • v) +
        (f₄ x - f₆ x) • (S.η x v • h x u - S.η x u • h x v) :=
  hgm.curvatureTensor_ξ x u v

/-- Curvature identity along `ξ` in the first slot:
`R(ξ, v) w = (f₁ - f₃) (⟪v, w⟫ ξ - η(w) v) + (f₄ - f₆) (⟪h v, w⟫ ξ - η(w) h v)`. -/
theorem curvatureTensor_ξ_left (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    (x : M) (v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) v w =
      (f₁ x - f₃ x) • (inner ℝ v w • S.ξ x - S.η x w • v) +
        (f₄ x - f₆ x) • (inner ℝ (h x v) w • S.ξ x - S.η x w • h x v) :=
  hgm.curvatureTensor_ξ_left x v w

/-- Ricci tensor formula in dimension `2n + 1`:
`S(u, v) = (2n f₁ + 3 f₂ - f₃) ⟪u, v⟫ - (3 f₂ + (2n - 1) f₃) η(u) η(v)
+ ((2n - 1) f₄ - f₆) ⟪h u, v⟫`. -/
theorem ricciTensor_eq (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) * inner ℝ u v -
        (3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * S.η x u * S.η x v +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) * inner ℝ (h x u) v :=
  hgm.ricciTensor_eq hdim x u v

/-- Ricci operator formula in dimension `2n + 1`:
`Q u = (2n f₁ + 3 f₂ - f₃) u - (3 f₂ + (2n - 1) f₃) η(u) ξ + ((2n - 1) f₄ - f₆) h u`. -/
theorem ricciOperator_eq (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    TauCeti.Manifold.ricciOperator I x u =
      (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) • u -
        ((3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * S.η x u) • S.ξ x +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) • h x u :=
  hgm.ricciOperator_eq hdim x u

/-- Ricci curvature along `ξ` in dimension `2n + 1`: `S(u, ξ) = 2n (f₁ - f₃) η(u)`. -/
theorem ricciTensor_ξ_right (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      2 * (n : ℝ) * (f₁ x - f₃ x) * S.η x u :=
  hgm.ricciTensor_ξ_right hdim x u

/-- Ricci operator on `ξ` in dimension `2n + 1`: `Q ξ = 2n (f₁ - f₃) ξ`. -/
theorem ricciOperator_ξ (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    TauCeti.Manifold.ricciOperator I x (S.ξ x) = (2 * (n : ℝ) * (f₁ x - f₃ x)) • S.ξ x :=
  hgm.ricciOperator_ξ hdim x

/-- Scalar curvature `r = 2n(2n + 1) f₁ + 6n f₂ - 4n f₃` in dimension `2n + 1`. -/
theorem scalarCurvature_eq (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) * f₁ x + 6 * (n : ℝ) * f₂ x - 4 * (n : ℝ) * f₃ x :=
  hgm.scalarCurvature_eq hdim x

/-- On a contact metric manifold (`dη = Φ`), `h = S.hOp` satisfies `HasReebDerivativeFormula`
whenever `f₃ - f₁ = -1` and `f₆ - f₄ = -1`. -/
theorem hasReebDerivativeFormula_of_isContactMetric (hcm : S.IsContactMetric)
    (hf₁₃ : ∀ x : M, f₃ x - f₁ x = -1) (hf₄₆ : ∀ x : M, f₆ x - f₄ x = -1) :
    HasReebDerivativeFormula S S.hOp f₁ f₃ f₄ f₆ :=
  ContactGeometry.HasReebDerivativeFormula.of_isContactMetric hcm hf₁₃ hf₄₆

omit [T2Space M] in
/-- Geodesic Reeb flow `∇_ξ ξ = 0` from `HasReebDerivativeFormula`. -/
theorem covDeriv_ξ_ξ_of_hasReebDerivativeFormula
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (ha : IsAdaptedPhiTensor S h) (x : M) :
    leviCivitaConnection I M S.ξ x (S.ξ x) = 0 :=
  hr.covDeriv_ξ_ξ ha x

omit [T2Space M] in
/-- Covariant derivative of `η`: `(∇_X η)(Y) = (f₃ - f₁) ⟪φ X, Y⟫ + (f₆ - f₄) ⟪φ(h X), Y⟫`. -/
theorem covDerivEta_eq_of_hasReebDerivativeFormula
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x =
      (f₃ x - f₁ x) * inner ℝ (S.φ x (X x)) (Y x) +
        (f₆ x - f₄ x) * inner ℝ (S.φ x (h x (X x))) (Y x) :=
  hr.covDerivEta_eq X hY x

omit [T2Space M] in
/-- Exterior derivative of `η`: `dη(X, Y) = (f₃ - f₁) ⟪φ X, Y⟫`. -/
theorem extDerivEta_eq_of_hasReebDerivativeFormula
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (ha : IsAdaptedPhiTensor S h)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.extDerivEta X Y x = (f₃ x - f₁ x) * inner ℝ (S.φ x (X x)) (Y x) :=
  hr.extDerivEta_eq ha hX hY x

/-- On a `(2n + 1)`-dimensional (`n ≥ 1`) almost contact metric manifold satisfying
`HasReebDerivativeFormula`, `f₁ x ≠ f₃ x` yields smooth vector fields `X, Y` with
`dη(X, Y)(x) ≠ 0`. -/
theorem exists_extDerivEta_ne_zero_of_ne
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (ha : IsAdaptedPhiTensor S h)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    {x : M} (hf₁₃ : f₁ x ≠ f₃ x) :
    ∃ (X Y : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ S.extDerivEta X Y x ≠ 0 :=
  hr.exists_extDerivEta_ne_zero_of_ne ha hdim hn hf₁₃

/-- On a Sasakian manifold, `h = S.hOp` satisfies `HasPhiCovariantFormula` whenever
`f₁ - f₃ = 1`. -/
theorem hasPhiCovariantFormula_of_isSasakian
    (hsas : S.IsSasakian) (hf₁₃ : ∀ x : M, f₁ x - f₃ x = 1) :
    HasPhiCovariantFormula S S.hOp f₁ f₃ f₄ f₆ :=
  ContactGeometry.HasPhiCovariantFormula.of_isSasakian hsas hf₁₃

/-- Specialization of `IsGeneralizedKappaMuSpaceForm` to Koufogiorgos's `(κ, μ)`-space forms
with `f₁ = (c + 3) / 4`, `f₂ = (c - 1) / 4`, `f₃ = (c + 3) / 4 - κ`, `f₄ = 1`, `f₅ = 1 / 2`,
and `f₆ = 1 - μ`. -/
theorem koufogiorgosSpaceForm_sub (hcm : S.IsContactMetric) (c κ μ : ℝ)
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        ((c + 3) / 4) • curvR1 S x u v w +
        ((c - 1) / 4) • curvR2 S x u v w +
        ((c + 3) / 4 - κ) • curvR3 S x u v w +
        curvR4 S S.hOp x u v w +
        (1 / 2 : ℝ) • curvR5 S S.hOp x u v w +
        (1 - μ) • curvR6 S S.hOp x u v w) :
    IsGeneralizedKappaMuSpaceForm S S.hOp
      (fun _ ↦ (c + 3) / 4) (fun _ ↦ (c - 1) / 4) (fun _ ↦ (c + 3) / 4 - κ)
      (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 - μ) :=
  ContactGeometry.isGeneralizedKappaMuSpaceForm_of_koufogiorgos hcm c κ μ hR

end Section2Identities

end Papers.arxiv_2303_10159

end
