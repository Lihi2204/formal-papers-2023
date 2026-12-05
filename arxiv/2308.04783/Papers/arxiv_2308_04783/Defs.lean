module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. García-Parrado, "An ideal conformally
   covariant characterization of the Kerr conformal structure", arXiv:2308.04783 (v1),
   https://arxiv.org/abs/2308.04783. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.ConformalKerrInvariants
public import PaperLib.Geometry.Lorentzian.EhlersKundtMetric
public import PaperLib.Geometry.Lorentzian.KerrWeyl
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Definitions and Conformal Geometry Preliminaries for arXiv:2308.04783

Formalization of Section 2 of A. García-Parrado,
*"An ideal conformally covariant characterization of the Kerr conformal structure"*
(`arXiv:2308.04783v1`):

1. Conformal metric relation $g_{ab} = \Theta^2 \tilde{g}_{ab}$ (`physicalToUnphysicalMetric`,
   Eq. 1), inverse metric identity (Eq. 2), inverse metric conformal relation (Eq. 3), volume
   element transformation (Eq. 4), Riemann, Ricci, Weyl, and Schouten curvature conventions
   (Eqs. 5--8), conformal connection transition tensor $\Gamma[\nabla, \tilde{\nabla}]$ (Eq. 9),
   and conformal invariance of $C_{abc}{}^d$ (Eq. 10).
2. Definitions 1 and 2 (`MetricConcomitant`, `IsConformallyCovariantWeight`, Eq. 11), together with
   a concrete `MetricConcomitant` instance (`metricConcomitant_weylScalar`) and the cross-reference
   correction on `main.tex:229` showing that the lowered `(0, 4)` Weyl tensor `penroseWeylTensor`
   (`eq:weylunphys-cov-to-weylphys`, Eq. 36a) has conformal weight `-2` rather than weight `0`
   (Eq. 10).
3. Canonical 1:1 recalls of all metric concomitants and conformal/Petrov/local-isometry predicates
   used in Sections 3--5.
-/

public section

namespace Papers.arxiv_2308_04783

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Metric Conformal Relation and Section 2 Identities (Eqs. 1--10) -/

section Section2ConformalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Unphysical metric $g_{ab} = \Theta^2 \tilde{g}_{ab}$ associated to a physical metric
`g₀ = \tilde{g}` and smooth nowhere-vanishing conformal factor `Θ`
(`eq:unphysicaltophysical-downstairs`, Eq. 1). -/
abbrev physicalToUnphysicalMetric
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  g₀.conformalScaleNeZero Θ hΘ hΘ_ne

/-- Eq. (1) (`eq:unphysicaltophysical-downstairs`): $g_{ab} = \Theta^2 \tilde{g}_{ab}$. -/
theorem eq_1_unphysicaltophysical_downstairs
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M) (u v : TangentSpace I x) :
    physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne x u v = Θ x ^ 2 * g₀ x u v :=
  g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x u v

variable [FiniteDimensional ℝ E]

/-- Eq. (2) (`main.tex:145`): $\tilde{g}^{ac} \tilde{g}_{cb} = \delta_b{}^a$, expressed via the
inverse musical isomorphisms `sharp` and `flat`. -/
theorem eq_2_inverse_metric
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) (φ : Module.Dual ℝ (TangentSpace I x)) :
    g₀.sharp x (g₀.flat x v) = v ∧ g₀ x (g₀.sharp x φ) v = φ v :=
  ⟨g₀.sharp_flat_apply x v, g₀.apply_sharp_apply x φ v⟩

/-- Eq. (3) (`eq:unphysicaltophysical-upstairs`): $g^{ab} = \tilde{g}^{ab} / \Theta^2$. -/
theorem eq_3_unphysicaltophysical_upstairs
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M)
    (φ : Module.Dual ℝ (TangentSpace I x)) :
    (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).sharp x φ = (Θ x ^ 2)⁻¹ • g₀.sharp x φ :=
  g₀.sharp_conformalScaleNeZero Θ hΘ hΘ_ne x φ

/-- Eq. (4) (`eq:etaunphystoetaphys`): $\tilde{\eta}_{abcd} = \eta_{abcd} / \Theta^4$. -/
theorem eq_4_etaunphystoetaphys
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    Lorentzian.lorentzianVolumeForm g₀ o x =
      (Θ x ^ 4)⁻¹ • Lorentzian.lorentzianVolumeForm
        (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.lorentzianVolumeForm_conformalScaleNeZero_inv g₀ Θ hΘ hΘ_ne o x

variable [T2Space M]

/-- Eq. (5) (`eq:define-riemann`): Ricci identity on smooth 1-forms
$\nabla_a \nabla_b \alpha_c - \nabla_b \nabla_a \alpha_c = R_{abc}{}^d \alpha_d$, where
$R_{abc}{}^d = -\mathrm{curvatureTensor}_x(a, b, c)$. -/
theorem eq_5_define_riemann
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) x (α x)))
    (x : M) (a b c : TangentSpace I x) :
    let lc := g.leviCivitaConnection
    let covα := lc.hom (CovariantDerivative.trivial ℝ)
    covα.secondCovariantDerivative lc α x a b c -
        covα.secondCovariantDerivative lc α x b a c =
      α x (-lc.curvatureTensor x a b c) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let lc := g.leviCivitaConnection
  let covα := lc.hom (CovariantDerivative.trivial ℝ)
  have htor : lc.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero lc).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hricci := congrArg (fun φ : TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x ↦ φ c)
    (covα.secondCovariantDerivative_sub_swap_of_isTorsionFree lc htor hα x a b)
  have htriv : (CovariantDerivative.trivial (I := I) (M := M) ℝ).curvatureTensor x a b (α x c) =
      0 := by
    obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
    obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
    let s : Π y : M, Bundle.Trivial M ℝ y := fun _ ↦ α x c
    have hs : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (s y)) := by
      intro y
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ) ∞ s y)
    rw [CovariantDerivative.curvatureTensor_apply _ x hA hB hs,
      CovariantDerivative.curvatureOperator_apply]
    simp only [CovariantDerivative.trivial_apply, s]
    have hconst : (fun y ↦ mvfderiv I (fun _ : M ↦ α x c) y (B y)) = 0 := by
      funext y; simp only [mvfderiv_const, _root_.zero_apply]; rfl
    have hconst2 : (fun y ↦ mvfderiv I (fun _ : M ↦ α x c) y (A y)) = 0 := by
      funext y; simp only [mvfderiv_const, _root_.zero_apply]; rfl
    rw [hconst, hconst2]
    simp only [mvfderiv_zero, mvfderiv_const, _root_.zero_apply, sub_zero]
  rw [_root_.sub_apply,
    CovariantDerivative.curvatureTensor_hom_apply lc (CovariantDerivative.trivial ℝ) x a b (α x) c,
    htriv, zero_sub, ← map_neg] at hricci
  exact hricci

/-- Eq. (6) (`eq:define-ricci`): $R_{ac} = R_{abc}{}^b$. -/
theorem eq_6_define_ricci {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      ∑ i, g.riemannTensor g.leviCivitaConnection x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u v (b i) :=
  g.ricciTensor_eq_sum_riemannTensor_dualBasis g.leviCivitaConnection x b u v

/-- Eq. (7) (`eq:define-weyl`): Weyl `(1, 3)` tensor decomposition in dimension `4`. -/
theorem eq_7_define_weyl
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (a b c : TangentSpace I x) :
    -g.weylEndo g.leviCivitaConnection x a b c =
      -g.leviCivitaConnection.curvatureTensor x a b c +
        (g x b c • (g x).toBilinForm.metricOp (g.nondegenerate x)
            (g.schoutenTensor g.leviCivitaConnection x) a +
          g.schoutenTensor g.leviCivitaConnection x b c • a -
          g.schoutenTensor g.leviCivitaConnection x a c • b -
          g x a c • (g x).toBilinForm.metricOp (g.nondegenerate x)
            (g.schoutenTensor g.leviCivitaConnection x) b) := by
  rw [g.weylEndo_apply g.leviCivitaConnection x a b c]; abel

/-- Eq. (8) (`eq:define-schouten`): $L_{ab} = \tfrac{1}{2}(R_{ab} - \tfrac{1}{6} R g_{ab})$
in dimension `4`. -/
theorem eq_8_define_schouten
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (x : M) (u v : TangentSpace I x) :
    g.schoutenTensor g.leviCivitaConnection x u v =
      (1 / 2 : ℝ) * (g.leviCivitaConnection.ricciTensor x u v -
        (1 / 6 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v) := by
  rw [g.schoutenTensor_apply, TauCeti.finrank_tangentSpace, hdim]
  simp only [Nat.cast_ofNat]; ring

omit [T2Space M] in
/-- Eq. (9) (`eq:define-upsilon`): conformal connection difference
$\Gamma[\nabla, \tilde{\nabla}]^e_{ac} = \delta_c^e \Upsilon_a - g_{ca} \Upsilon^e + \delta_a^e
\Upsilon_c$
with $\Upsilon_a = \Theta^{-1} \nabla_a \Theta$. -/
theorem eq_9_define_upsilon
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (v a c : TangentSpace I x) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    let Υ := logDerivForm (I := I) Θ
    g₀.leviCivitaConnection Y x v =
      g.leviCivitaConnection Y x v - g.conformalTransitionTensor Υ x (Y x) v ∧
      g.conformalTransitionTensor Υ x a c =
        Υ x c • a + Υ x a • c - g x a c • g.sharp x (Υ x) ∧
      Υ x a = (Θ x)⁻¹ * mvfderiv I Θ x a :=
  ⟨by simpa [weylConnection_apply] using
      g₀.leviCivitaConnection_of_conformalScaleNeZero Θ hΘ hΘ_ne hY v,
    conformalTransitionTensor_apply _ _ _ _ _,
    logDerivForm_apply Θ x a⟩

/-- Eq. (10) (`eq:weylunphystoweylphys`): conformal invariance $C_{abc}{}^d = \tilde{C}_{abc}{}^d$
(weight `0`) for `dim E ≠ 2`. -/
theorem eq_10_weylunphystoweylphys
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g₀.weylEndo g₀.leviCivitaConnection x =
      (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).weylEndo
        (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).leviCivitaConnection x :=
  g₀.weylEndo_conformalScaleNeZero Θ hΘ hΘ_ne hn x

end Section2ConformalGeometry

/-! ### 2. Metric Concomitants and Conformal Covariance (Definitions 1 & 2, Eq. 11) -/

section MetricConcomitants

/-- **Definition 1 (`Metric concomitant`)**: a scalar metric-dependent quantity natural under
every smooth local isometry `IsLocalIsometry`. -/
def MetricConcomitant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {𝕜 : Type*}
    (T : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ContMDiffNondegenerateMetric (I := I) (M := M) → M → 𝕜) : Prop :=
  ∀ {M₁ M₂ : Type} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂] [T2Space M₂]
    (g₁ : ContMDiffNondegenerateMetric (I := I) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I) (M := M₂)) (f : M₁ → M₂),
    g₁.IsLocalIsometry g₂ f → ∀ x : M₁, T g₁ x = T g₂ (f x)

theorem metricConcomitant_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {𝕜 : Type*}
    (T : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ContMDiffNondegenerateMetric (I := I) (M := M) → M → 𝕜) :
    MetricConcomitant T ↔
      ∀ {M₁ M₂ : Type} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁] [T2Space M₁]
        [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂] [T2Space M₂]
        (g₁ : ContMDiffNondegenerateMetric (I := I) (M := M₁))
        (g₂ : ContMDiffNondegenerateMetric (I := I) (M := M₂)) (f : M₁ → M₂),
        g₁.IsLocalIsometry g₂ f → ∀ x : M₁, T g₁ x = T g₂ (f x) := by rfl

/-- The quadratic Weyl scalar $C \cdot C$ is a `MetricConcomitant` (Definition 1). -/
theorem metricConcomitant_weylScalar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} :
    MetricConcomitant (I := I)
      (fun {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ g.weylScalar x) :=
  fun _ _ _ hf x ↦ Lorentzian.weylScalar_isLocalIsometry hf x

/-- **Definition 2 (`Conformally covariant metric concomitant`, Eq. 11)**: under
$g_{ab} = \Theta^2 \tilde{g}_{ab}$, $\tilde{T}(\tilde{g}) = \Theta^p T(g)$ everywhere on `M`. -/
def IsConformallyCovariantWeight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : M → Type*} [∀ x, AddCommMonoid (F x)] [∀ x, Module ℝ (F x)]
    (T : ContMDiffNondegenerateMetric (I := I) (M := M) → Π x : M, F x) (p : ℤ) : Prop :=
  ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M),
    T g₀ x = (Θ x ^ p) • T (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x

theorem isConformallyCovariantWeight_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : M → Type*} [∀ x, AddCommMonoid (F x)] [∀ x, Module ℝ (F x)]
    (T : ContMDiffNondegenerateMetric (I := I) (M := M) → Π x : M, F x) (p : ℤ) :
    IsConformallyCovariantWeight T p ↔
      ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
        (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M),
        T g₀ x = (Θ x ^ p) • T (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x := by rfl

/-- Conformal covariance with integer weight `p` on a metric-dependent domain locus `P g₀ x`. -/
def IsConformallyCovariantWeightOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : M → Type*} [∀ x, AddCommMonoid (F x)] [∀ x, Module ℝ (F x)]
    (P : ContMDiffNondegenerateMetric (I := I) (M := M) → M → Prop)
    (T : ContMDiffNondegenerateMetric (I := I) (M := M) → Π x : M, F x) (p : ℤ) : Prop :=
  ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M),
    P g₀ x → T g₀ x = (Θ x ^ p) • T (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x

theorem isConformallyCovariantWeightOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : M → Type*} [∀ x, AddCommMonoid (F x)] [∀ x, Module ℝ (F x)]
    (P : ContMDiffNondegenerateMetric (I := I) (M := M) → M → Prop)
    (T : ContMDiffNondegenerateMetric (I := I) (M := M) → Π x : M, F x) (p : ℤ) :
    IsConformallyCovariantWeightOn P T p ↔
      ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
        (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M),
        P g₀ x → T g₀ x = (Θ x ^ p) • T (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x := by rfl

/-- Eq. (36a) (`eq:weylunphys-cov-to-weylphys`) and cross-reference correction on `main.tex:229`:
the lowered `(0, 4)` Weyl tensor satisfies $C_{abcd} = \Theta^2 \tilde{W}_{abcd}$, so
$\tilde{W}_{abcd} = \Theta^{-2} C_{abcd}$ has conformal weight `-2` (whereas Eq. 10 $C_{abc}{}^d$
has weight `0`). -/
theorem eq_36a_weyl_cov_weight_neg_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (hn : Module.finrank ℝ E ≠ 2) :
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        Lorentzian.penroseWeylTensor g x) (-2) := by
  intro g₀ Θ hΘ hΘ_ne x
  change Lorentzian.penroseWeylTensor g₀ x =
    (Θ x ^ (-2 : ℤ)) • Lorentzian.penroseWeylTensor
      (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x
  have hsc := Lorentzian.penroseWeylTensor_conformalScaleNeZero g₀ Θ hΘ hΘ_ne hn x
  rw [zpow_neg, zpow_two, show (Θ x * Θ x) = Θ x ^ 2 from (sq _).symm,
    show physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne = g₀.conformalScaleNeZero Θ hΘ hΘ_ne from rfl,
    hsc, inv_smul_smul₀ (pow_ne_zero 2 (hΘ_ne x))]

end MetricConcomitants

/-! ### 3. Canonical Recalls of Concomitants and Conformal Predicates -/

section PaperRecalls

/-- Quadratic Weyl scalar $C \cdot C = C_{abcd} C^{abcd}$. -/
abbrev weylQuadScalar := @ContMDiffNondegenerateMetric.weylScalar

/-- Contravariant Gover--Nurowski vector $\Lambda^d$. -/
abbrev goverNurowskiVec := @ContMDiffNondegenerateMetric.goverNurowskiVec

/-- Covariant Gover--Nurowski 1-form $\Lambda_a$. -/
abbrev goverNurowskiForm := @ContMDiffNondegenerateMetric.goverNurowskiForm

/-- Gover--Nurowski conformal Einstein tensor $E_{ab}$. -/
abbrev goverNurowskiTensor := @ContMDiffNondegenerateMetric.goverNurowskiTensor

/-- Self-dual Weyl tensor $\mathcal{W}_{abcd}$. -/
abbrev selfDualWeyl := @Lorentzian.selfDualWeyl

/-- Right Hodge dual $W^*_{abcd}$ of the Penrose--Rindler Weyl tensor. -/
abbrev weylRightDual := @Lorentzian.weylRightDual

/-- Quadratic complex Weyl invariant $a = \mathcal{W}_{abcd} \mathcal{W}^{abcd}$. -/
abbrev weylScalarA := @Lorentzian.weylScalarA

/-- Cubic complex Weyl invariant
$b = \mathcal{W}_{abcd} \mathcal{W}^{cd}{}_{he} \mathcal{W}^{heab}$. -/
abbrev weylScalarB := @Lorentzian.weylScalarB

/-- Complex Weyl eigenvalue $w = -b / (2a)$. -/
abbrev weylScalarW := @Lorentzian.weylScalarW

/-- Bivector metric $G_{abcd} = g_{ac} g_{bd} - g_{ad} g_{bc}$. -/
abbrev bivectorMetricG := @Lorentzian.bivectorMetricG

/-- Self-dual bivector metric $\mathcal{G}_{abcd} = \frac{1}{2}(-i \eta_{abcd} + G_{abcd})$. -/
abbrev selfDualMetricG := @Lorentzian.selfDualMetricG

/-- Petrov type D concomitant $\mathcal{D}_{abhe}$. -/
abbrev petrovTensorD := @Lorentzian.petrovTensorD

/-- Complex exterior differential $\nabla_a w$. -/
abbrev gradWeylScalarW := @Lorentzian.gradWeylScalarW

/-- Conformally covariant Weyl 1-form $\lambda_a = 2 w \Lambda_a + \nabla_a w$. -/
abbrev conformalWeylOneForm := @Lorentzian.conformalWeylOneForm

/-- Complex Weyl gradient square scalar $Z = g^{ab} (\nabla_a w)(\nabla_b w)$. -/
abbrev weylGradSqScalar := @Lorentzian.weylGradSqScalar

/-- Conformal Kerr gradient square scalar $z = g^{ab} \lambda_a \lambda_b$. -/
abbrev conformalKerrGradSqScalar := @Lorentzian.conformalKerrGradSqScalar

/-- Kerr Weyl-gradient obstruction bilinear form $\Xi_{ac}$. -/
abbrev kerrWeylGradBilin := @Lorentzian.kerrWeylGradBilin

/-- Conformal Kerr obstruction bilinear form $\xi_{ac}$. -/
abbrev conformalKerrBilin := @Lorentzian.conformalKerrBilin

/-- Complex rank-one real-direction condition $\xi_{a[b} \xi^*_{c]d} = 0$. -/
abbrev IsComplexSymmetricRankOne := @Lorentzian.IsComplexSymmetricRankOne

/-- Kerr--NUT algebraic numerator $Z^3 (w^*)^8$. -/
abbrev kerrNutScalar := @Lorentzian.kerrNutScalar

/-- Kerr algebraic denominator $18 \mathrm{Re}(w^3 Z^*) - |Z|^2$. -/
abbrev kerrDenomScalar := @Lorentzian.kerrDenomScalar

/-- Ferrando--Sáez Kerr algebraic sign condition. -/
abbrev kerrSignCondition := @Lorentzian.kerrSignCondition

/-- Pointwise local conformality to an Einstein metric. -/
abbrev IsLocallyConformalToEinsteinAt :=
  @ContMDiffNondegenerateMetric.IsLocallyConformalToEinsteinAt

/-- Global local conformality to Einstein metrics. -/
abbrev IsLocallyConformalToEinstein :=
  @ContMDiffNondegenerateMetric.IsLocallyConformalToEinstein

/-- Pointwise genuine Petrov type D condition (`a ≠ 0` and `D = 0`). -/
abbrev IsPetrovTypeDAt := @Lorentzian.IsPetrovTypeDAt

/-- Global genuine Petrov type D condition. -/
abbrev IsPetrovTypeD := @Lorentzian.IsPetrovTypeD

/-- Pointwise local conformality to a genuine Petrov type D metric. -/
abbrev IsLocallyConformalToPetrovTypeDAt := @Lorentzian.IsLocallyConformalToPetrovTypeDAt

/-- Global local conformality to genuine Petrov type D metrics. -/
abbrev IsLocallyConformalToPetrovTypeD := @Lorentzian.IsLocallyConformalToPetrovTypeD

section LocalMetricEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- `(M, g)` is **locally isometric** at `x : M` to `(N, g₀)` if an open neighborhood `U` of `x`
admits a smooth local isometry `f : U → N` from `g|_U` to `g₀`. -/
def IsLocallyIsometricToMetricAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g₀ : ContMDiffNondegenerateMetric (I := J) (M := N)) (x : M) : Prop :=
  ∃ (U : Opens M) (_ : x ∈ U) (f : U → N), (g.restrictOpenTangentSpace U).IsLocalIsometry g₀ f

theorem isLocallyIsometricToMetricAt_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g₀ : ContMDiffNondegenerateMetric (I := J) (M := N)) (x : M) :
    IsLocallyIsometricToMetricAt g g₀ x ↔
      ∃ (U : Opens M) (_ : x ∈ U) (f : U → N),
        (g.restrictOpenTangentSpace U).IsLocalIsometry g₀ f := by rfl

/-- `(M, g)` is **locally conformal** at `x : M` to `(N, g₀)` if on an open neighborhood `U` of `x`,
`g|_U = Θ^2 g₁` for a nowhere-vanishing smooth `Θ` and a metric `g₁` locally isometric to `g₀`. -/
def IsLocallyConformalToMetricAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g₀ : ContMDiffNondegenerateMetric (I := J) (M := N)) (x : M) : Prop :=
  ∃ (U : Opens M) (_ : x ∈ U) (g₁ : ContMDiffNondegenerateMetric (I := I) (M := U))
    (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y : U, Θ y ≠ 0) (f : U → N),
    g₁.IsLocalIsometry g₀ f ∧
      g.restrictOpenTangentSpace U = physicalToUnphysicalMetric g₁ Θ hΘ hΘ_ne

theorem isLocallyConformalToMetricAt_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g₀ : ContMDiffNondegenerateMetric (I := J) (M := N)) (x : M) :
    IsLocallyConformalToMetricAt g g₀ x ↔
      ∃ (U : Opens M) (_ : x ∈ U) (g₁ : ContMDiffNondegenerateMetric (I := I) (M := U))
        (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y : U, Θ y ≠ 0) (f : U → N),
        g₁.IsLocalIsometry g₀ f ∧
          g.restrictOpenTangentSpace U = physicalToUnphysicalMetric g₁ Θ hΘ hΘ_ne := by rfl

/-- Local isometry to `(N, g₀)` implies local conformality to `(N, g₀)` (with `Θ = 1`). -/
theorem IsLocallyIsometricToMetricAt.isLocallyConformalToMetricAt
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g₀ : ContMDiffNondegenerateMetric (I := J) (M := N)} {x : M}
    (h : IsLocallyIsometricToMetricAt g g₀ x) :
    IsLocallyConformalToMetricAt g g₀ x := by
  obtain ⟨U, hxU, f, hf⟩ := h
  exact ⟨U, hxU, g.restrictOpenTangentSpace U, fun _ ↦ 1, contMDiff_const, fun _ ↦ one_ne_zero,
    f, hf, ((g.restrictOpenTangentSpace U).conformalScaleNeZero_one).symm⟩

/-- Any metric locally conformal at `x` to a globally Einstein metric `(N, g₀)` satisfies
`IsLocallyConformalToEinsteinAt g x`. -/
theorem IsLocallyConformalToMetricAt.isLocallyConformalToEinsteinAt_of_isEinstein
    [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [T2Space N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g₀ : ContMDiffNondegenerateMetric (I := J) (M := N)} {x : M}
    (hconf : IsLocallyConformalToMetricAt g g₀ x) (hEin : g₀.IsEinstein) :
    g.IsLocallyConformalToEinsteinAt x := by
  obtain ⟨U, hxU, g₁, Θ, hΘ, hΘ_ne, f, hf, hgU⟩ := hconf
  obtain ⟨c, hc⟩ := g₀.isEinstein_iff.mp hEin
  have hEin₁ : g₁.IsEinstein := by
    refine g₁.isEinstein_iff.mpr ⟨c, (g₁.isEinsteinWith_iff _ c).mpr fun y ↦ ?_⟩
    ext u v
    rw [Lorentzian.ricciTensor_isLocalIsometry hf y u v, (g₀.isEinsteinWith_iff _ c).mp hc (f y)]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
      hf.apply_mfderiv]
  exact (g.isLocallyConformalToEinsteinAt_iff x).mpr ⟨U, hxU, g₁, Θ, hΘ, hΘ_ne, hEin₁, hgU⟩

end LocalMetricEquivalence

end PaperRecalls

end

end Papers.arxiv_2308_04783
