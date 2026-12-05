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

public import PaperLib.Geometry.Lorentzian.KerrConformalObstruction
public import Papers.arxiv_2308_04783.Defs

import Mathlib.Analysis.Convex.PathConnected

/-!
# Ideal Characterization of the Physical Kerr Solution (Section 4)

Formalization of Section 4 of A. García-Parrado,
*"An ideal conformally covariant characterization of the Kerr conformal structure"*
(`arXiv:2308.04783v1`), together with the standard-Lean-axioms refutation of the stated sufficiency
directions of Theorem 3 and Remark 1:

1. Physical self-dual Weyl concomitants: $\tilde{\mathcal{W}}_{abcd}$, $\tilde{W}^*_{abcd}$
   (Eq. 24), complex Weyl scalars $\tilde{a}, \tilde{b}, \tilde{w}$ (Eqs. 25--27), bivector metrics
   $\tilde{G}_{abmh}, \tilde{\mathcal{G}}_{abcd}$ (Eq. 28), Petrov type D tensor
   $\tilde{\mathcal{D}}_{abhe}$ (Eq. 30), and Kerr gradient concomitants $\tilde{\Xi}_{ac}$,
   $\tilde{Z}$ (Eqs. 34--35).
2. Theorem 2 (`theo:type-D`, Eqs. 29--30): ideal characterization of genuine Petrov type D
   spacetimes via $\tilde{a} \neq 0$ and $\tilde{\mathcal{D}}_{abcd} = 0$, with positive
   (Schwarzschild) and negative (Minkowski) witnesses.
3. Necessity of Eqs. (31)--(33) for the physical Kerr family (`ingoingKerrNUTMetric M₀ a₀ 0`,
   `M₀ ≠ 0`) and of Eq. (31) for physical Kerr--NUT (`ingoingKerrNUTMetric M₀ a₀ n₀`,
   `M₀ ≠ 0 ∨ n₀ ≠ 0`), together with non-annihilation of the principal timelike 2-plane
   $\mathcal{V}_-$.
4. Unconditional standard-Lean-axioms refutations of the sufficiency statements in Theorem 3
   (`theo:kerr-local`) and Remark 1 (`rem:kerr-nut`): for every $m > 0$, the smooth connected
   oriented 4-dimensional Ricci-flat Petrov type D Ehlers--Kundt B1 spacetime
   (`ehlersKundtB1Metric m hm`) satisfies all hypotheses (Eqs. 29, 31, 32, 33, in the generic
   nonzero-denominator branch $18\,\mathrm{Re}(\tilde{w}^3 \tilde{Z}^*) - |\tilde{Z}|^2 < 0$),
   yet is nowhere locally isometric to any Kerr or Kerr--NUT spacetime
   `ingoingKerrNUTMetric M₀ a₀ n₀` (for any $M_0, a_0, n_0 \in \mathbb{R}$), because its Weyl
   gradient annihilates the principal timelike 2-plane $\mathcal{V}_-$ while Kerr--NUT does not.
   Explicit standing-hypothesis non-vacuity witnesses are also proved.
-/

public section

namespace Papers.arxiv_2308_04783

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Physical Self-Dual Weyl Concomitants (Eqs. 24--28, 30, 34--35) -/

section Section4Concomitants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Eq. (24) (`eq:define-weyl-self-dual`): physical self-dual Weyl tensor
$\tilde{\mathcal{W}}_{abcd} = \frac{1}{2}(\tilde{W}_{abcd} - i \tilde{W}^*_{abcd})$ and right
Hodge dual $\tilde{W}^*_{abcd} = \frac{1}{2} \tilde{\eta}_{cdpq} \tilde{g}^{pr} \tilde{g}^{qs}
\tilde{W}_{abrs}$. -/
theorem eq_24_selfDualWeyl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (a u c d : TangentSpace I x) :
    selfDualWeyl g o x a u c d =
      (1 / 2 : ℂ) * ((Lorentzian.penroseWeylTensor g x a u c d : ℂ) -
        Complex.I * (weylRightDual g o x a u c d : ℂ)) ∧
    weylRightDual g o x a u c d =
      (1 / 2 : ℝ) * ∑ p, ∑ q,
        Lorentzian.lorentzianVolumeForm g o x ![c, d, b p, b q] *
          Lorentzian.penroseWeylTensor g x a u
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) :=
  ⟨Lorentzian.selfDualWeyl_apply g o x a u c d,
    Lorentzian.weylRightDual_eq_sum_dualBasis g o x b a u c d⟩

/-- Eqs. (25)--(27): physical complex Weyl scalars $\tilde{a}$, $\tilde{b}$, and
$\tilde{w} = -\tilde{b} / (2 \tilde{a})$. -/
theorem eq_25_27_weylScalars {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    weylScalarA g o x =
      ∑ i, ∑ j, ∑ k, ∑ l,
        selfDualWeyl g o x (d i) (d j) (d k) (d l) *
          selfDualWeyl g o x (b i) (b j) (b k) (b l) ∧
    weylScalarB g o x =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        selfDualWeyl g o x (d i) (d j) (b k) (b l) *
          selfDualWeyl g o x (d k) (d l) (b m) (b n) *
          selfDualWeyl g o x (d m) (d n) (b i) (b j) ∧
    weylScalarW g o x = -weylScalarB g o x / (2 * weylScalarA g o x) :=
  ⟨Lorentzian.weylScalarA_eq_sum_dualBasis g o x b,
    Lorentzian.weylScalarB_eq_sum_dualBasis g o x b,
    Lorentzian.weylScalarW_def g o x⟩

omit [T2Space M] in
/-- Eq. (28): bivector metric $\tilde{G}_{abmh} = \tilde{g}_{am}\tilde{g}_{bh} -
\tilde{g}_{ah}\tilde{g}_{bm}$ and self-dual bivector metric
$\tilde{\mathcal{G}}_{abcd} = \frac{1}{2}(-i \tilde{\eta}_{abcd} + \tilde{G}_{abcd})$. -/
theorem eq_28_bivectorMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (a b c d : TangentSpace I x) :
    bivectorMetricG g x a b c d = g x a c * g x b d - g x a d * g x b c ∧
    selfDualMetricG g o x a b c d =
      (1 / 2 : ℂ) * (-Complex.I * (Lorentzian.lorentzianVolumeForm g o x ![a, b, c, d] : ℂ) +
        (bivectorMetricG g x a b c d : ℂ)) :=
  ⟨Lorentzian.bivectorMetricG_apply g x a b c d,
    Lorentzian.selfDualMetricG_apply g o x a b c d⟩

/-- Eq. (30): Petrov type D concomitant
$\tilde{\mathcal{D}}_{abhe} = \tilde{\mathcal{W}}_{abcd}\tilde{g}^{cp}\tilde{g}^{dq}
\tilde{\mathcal{W}}_{pqhe} - \frac{\tilde{a}}{6} \tilde{\mathcal{G}}_{abhe} -
\frac{\tilde{b}}{\tilde{a}} \tilde{\mathcal{W}}_{abhe}$. -/
theorem eq_30_petrovTensorD {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (a u h e : TangentSpace I x) :
    petrovTensorD g o x a u h e =
      (∑ p, ∑ q,
        selfDualWeyl g o x a u ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) *
          selfDualWeyl g o x (b p) (b q) h e) -
      (weylScalarA g o x / 6) * selfDualMetricG g o x a u h e -
      (weylScalarB g o x / weylScalarA g o x) * selfDualWeyl g o x a u h e := by
  rw [Lorentzian.petrovTensorD_apply, Lorentzian.selfDualWeylCompose_eq_sum_dualBasis g o x b]

/-- Eqs. (34)--(35) (`eq:define-tildexi`, `eq:define-tildez`): dual-basis expressions of the
physical Kerr Weyl-gradient bilinear form $\tilde{\Xi}_{ac}$ and gradient-square scalar
$\tilde{Z} = \tilde{g}^{ab} (\tilde{\nabla}_a \tilde{w})(\tilde{\nabla}_b \tilde{w})$. -/
theorem eq_34_35_kerrWeylGradBilin_and_Z {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (a c : TangentSpace I x) :
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    kerrWeylGradBilin g o x a c =
      ∑ p, ∑ q,
        (selfDualWeyl g o x a (d p) c (d q) -
          weylScalarW g o x * selfDualMetricG g o x a (d p) c (d q)) *
          gradWeylScalarW g o x (b p) * gradWeylScalarW g o x (b q) ∧
    weylGradSqScalar g o x =
      ∑ p, gradWeylScalarW g o x (d p) * gradWeylScalarW g o x (b p) := by
  refine ⟨?_, ?_⟩
  · change Lorentzian.kerrWeylGradBilin g o x a c = _
    rw [Lorentzian.kerrWeylGradBilin_def,
      Lorentzian.weylContractionBilin_eq_sum_dualBasis g o x b]
  · change Lorentzian.weylGradSqScalar g o x = _
    rw [Lorentzian.weylGradSqScalar_def,
      Lorentzian.covectorContraction_eq_sum_dualBasis g x b]

end Section4Concomitants

/-! ### 2. Theorem 2: Ideal Characterization of Genuine Petrov Type D (Eqs. 29--30) -/

section Theorem2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Theorem 2 (`theo:type-D`, pointwise form, Eqs. 29--30)**: a 4-dimensional oriented Lorentzian
spacetime `(M, g)` is of genuine Petrov type D at `x` if and only if
$\tilde{a}(x) \neq 0$ and $\tilde{\mathcal{D}}(x) = 0$. -/
theorem theorem_2_petrov_type_D_at
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (hg : IsLorentzianMetric 3 g) (x : M) :
    IsPetrovTypeDAt g o x ↔ weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 :=
  Lorentzian.isPetrovTypeDAt_iff_of_isLorentzianMetric g o hg x

/-- **Theorem 2 (`theo:type-D`, global form, Eqs. 29--30)**: a 4-dimensional oriented Lorentzian
spacetime `(M, g)` is globally of genuine Petrov type D if and only if
$\tilde{a} \neq 0$ and $\tilde{\mathcal{D}} = 0$ everywhere on `M`. -/
theorem theorem_2_petrov_type_D
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (hg : IsLorentzianMetric 3 g) :
    IsPetrovTypeD g o ↔ ∀ x : M, weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 :=
  Lorentzian.isPetrovTypeD_iff g o hg

/-- **Positive witness for Theorem 2**: the unit-mass Schwarzschild spacetime
`ingoingKerrNUTMetric 1 0 0` is globally of genuine Petrov type D, with
$\tilde{a}(x_0) = 24 \neq 0$ and $\tilde{\mathcal{D}}(x_0) = 0$ at $x_0 = (0, 1, 0, 0)$. -/
theorem witness_theorem_2_positive :
    let x₀ : Lorentzian.kerrNUTDomain 0 0 :=
      ⟨WithLp.toLp 2 ![0, 1, 0, 0], Lorentzian.witness_mem_kerrNUTDomain 0 0⟩
    let g := Lorentzian.ingoingKerrNUTMetric 1 0 0
    let o := Lorentzian.kerrNUTOrientation 0 0
    IsLorentzianMetric 3 g ∧
      weylScalarA g o x₀ = 24 ∧
      weylScalarA g o x₀ ≠ 0 ∧
      petrovTensorD g o x₀ = 0 ∧
      IsPetrovTypeDAt g o x₀ ∧
      IsPetrovTypeD g o := by
  intro x₀ g o
  have hA : weylScalarA g o x₀ = 24 := by
    change Lorentzian.weylScalarA (Lorentzian.ingoingKerrNUTMetric 1 0 0)
      (Lorentzian.kerrNUTOrientation 0 0) x₀ = 24
    rw [Lorentzian.weylScalarA_ingoingKerrNUTMetric, Lorentzian.kerrNUTWeylW_def]
    simp [x₀, Lorentzian.kerrNUTRho_def]
  have hA_ne : weylScalarA g o x₀ ≠ 0 := by rw [hA]; norm_num
  have hD : petrovTensorD g o x₀ = 0 :=
    Lorentzian.petrovTensorD_ingoingKerrNUTMetric_eq_zero 1 0 0 x₀
  have hPTD : IsPetrovTypeD g o :=
    Lorentzian.isPetrovTypeD_ingoingKerrNUTMetric (Or.inl one_ne_zero)
  exact ⟨Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric 1 0 0,
    hA, hA_ne, hD, (Lorentzian.isPetrovTypeD_def g o).mp hPTD x₀, hPTD⟩

/-- **Negative witness for Theorem 2**: flat Minkowski spacetime `ads2H2Metric 0 0` has
$\tilde{\mathcal{D}} = 0$ everywhere yet $\tilde{a} = 0$, so it fails genuine Petrov type D at
every point. -/
theorem witness_theorem_2_negative :
    let g := Lorentzian.ads2H2Metric 0 0
    let o := Lorentzian.euclideanOrientation4
    IsLorentzianMetric 3 g ∧
      (∀ x, weylScalarA g o x = 0) ∧
      (∀ x, petrovTensorD g o x = 0) ∧
      (∀ x, ¬ IsPetrovTypeDAt g o x) ∧
      ¬ IsPetrovTypeD g o := by
  intro g o
  have hA : ∀ x, weylScalarA g o x = 0 := fun x ↦ by
    change Lorentzian.weylScalarA (Lorentzian.ads2H2Metric 0 0)
      Lorentzian.euclideanOrientation4 x = 0
    rw [Lorentzian.weylScalarA_ads2H2Metric]; norm_num
  have hD : ∀ x, petrovTensorD g o x = 0 := Lorentzian.petrovTensorD_ads2H2Metric_eq_zero 0 0
  have hnotAt : ∀ x, ¬ IsPetrovTypeDAt g o x :=
    Lorentzian.not_isPetrovTypeDAt_ads2H2Metric_zero_zero
  exact ⟨Lorentzian.isLorentzianMetric_ads2H2Metric 0 0, hA, hD, hnotAt,
    fun h ↦ hnotAt 0 ((Lorentzian.isPetrovTypeD_def g o).mp h 0)⟩

end Theorem2

/-! ### 3. Necessity of Conditions (31)--(33) for Physical Kerr and Kerr--NUT -/

section KerrNecessity

private lemma not_annihilating_gradW_kerrNUT {M₀ a₀ n₀ : ℝ} (hMn : M₀ ≠ 0 ∨ n₀ ≠ 0)
    (x : Lorentzian.kerrNUTDomain a₀ n₀) :
    ¬ Lorentzian.IsAnnihilatingPrincipalVMinus (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀)
        (Lorentzian.kerrNUTOrientation a₀ n₀) x
        (gradWeylScalarW (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀)
          (Lorentzian.kerrNUTOrientation a₀ n₀) x) := by
  change ¬ Lorentzian.IsAnnihilatingPrincipalVMinus (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀)
    (Lorentzian.kerrNUTOrientation a₀ n₀) x
    (Lorentzian.gradWeylScalarW (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀)
      (Lorentzian.kerrNUTOrientation a₀ n₀) x)
  rw [← Lorentzian.conformalWeylOneForm_ingoingKerrNUTMetric M₀ a₀ n₀ x]
  exact Lorentzian.not_isAnnihilatingPrincipalVMinus_ingoingKerrNUTMetric hMn x

/-- **Necessity of Theorem 3 conditions for physical Kerr**: for any $M_0 \neq 0$ and
$a_0 \in \mathbb{R}$, the physical Kerr metric `ingoingKerrNUTMetric M₀ a₀ 0` on
`kerrNUTDomain a₀ 0` is 4D Lorentzian, Ricci-flat, of genuine Petrov type D, satisfies Eqs. (31),
(32), and (33) everywhere, and its Weyl gradient never annihilates the principal timelike 2-plane
$\mathcal{V}_-$. -/
theorem kerr_satisfies_theorem_3_conditions (M₀ a₀ : ℝ) (hM : M₀ ≠ 0) :
    let g := Lorentzian.ingoingKerrNUTMetric M₀ a₀ 0
    let o := Lorentzian.kerrNUTOrientation a₀ 0
    IsLorentzianMetric 3 g ∧ g.IsEinsteinWith g.leviCivitaConnection 0 ∧
      (∀ x, g.leviCivitaConnection.ricciTensor x = 0) ∧ IsPetrovTypeD g o ∧
      (∀ x, IsComplexSymmetricRankOne (kerrWeylGradBilin g o x)) ∧
      (∀ x, (kerrNutScalar (weylScalarW g o x) (weylGradSqScalar g o x)).im = 0) ∧
      (∀ x, kerrSignCondition (weylScalarW g o x) (weylGradSqScalar g o x)) ∧
      (∀ x, ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (gradWeylScalarW g o x)) :=
  ⟨Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric M₀ a₀ 0,
    Lorentzian.isEinsteinWith_zero_ingoingKerrNUTMetric M₀ a₀ 0,
    Lorentzian.ricciTensor_ingoingKerrNUTMetric_eq_zero M₀ a₀ 0,
    Lorentzian.isPetrovTypeD_ingoingKerrNUTMetric (Or.inl hM),
    Lorentzian.isComplexSymmetricRankOne_kerrWeylGradBilin_ingoingKerrNUTMetric M₀ a₀ 0,
    Lorentzian.kerrNutScalar_ingoingKerrMetric_im_eq_zero M₀ a₀,
    Lorentzian.kerrSignCondition_ingoingKerrMetric hM a₀,
    not_annihilating_gradW_kerrNUT (Or.inl hM)⟩

/-- **Necessity of Remark 1 conditions for physical Kerr--NUT**: for any $(M_0, a_0, n_0)$ with
$M_0 \neq 0 \vee n_0 \neq 0$, the physical Kerr--NUT metric `ingoingKerrNUTMetric M₀ a₀ n₀` on
`kerrNUTDomain a₀ n₀` is 4D Lorentzian, Ricci-flat, of genuine Petrov type D, satisfies Eq. (31)
everywhere, and its Weyl gradient never annihilates the principal timelike 2-plane
$\mathcal{V}_-$. -/
theorem kerrNUT_satisfies_remark_1_conditions (M₀ a₀ n₀ : ℝ) (hMn : M₀ ≠ 0 ∨ n₀ ≠ 0) :
    let g := Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀
    let o := Lorentzian.kerrNUTOrientation a₀ n₀
    IsLorentzianMetric 3 g ∧ g.IsEinsteinWith g.leviCivitaConnection 0 ∧
      (∀ x, g.leviCivitaConnection.ricciTensor x = 0) ∧ IsPetrovTypeD g o ∧
      (∀ x, IsComplexSymmetricRankOne (kerrWeylGradBilin g o x)) ∧
      (∀ x, ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (gradWeylScalarW g o x)) :=
  ⟨Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric M₀ a₀ n₀,
    Lorentzian.isEinsteinWith_zero_ingoingKerrNUTMetric M₀ a₀ n₀,
    Lorentzian.ricciTensor_ingoingKerrNUTMetric_eq_zero M₀ a₀ n₀,
    Lorentzian.isPetrovTypeD_ingoingKerrNUTMetric hMn,
    Lorentzian.isComplexSymmetricRankOne_kerrWeylGradBilin_ingoingKerrNUTMetric M₀ a₀ n₀,
    not_annihilating_gradW_kerrNUT hMn⟩

end KerrNecessity

/-! ### 4. Refutations of Theorem 3 and Remark 1 & Non-Vacuity Witnesses -/

section RefutationsAndNonVacuity

private lemma convex_comb_gt {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : c < u) (hv : c < v) : c < a * u + b * v := by
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · linarith [mul_lt_mul_of_pos_left hu ha', mul_le_mul_of_nonneg_left hv.le hb]

private lemma convex_comb_lt {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < c) (hv : v < c) : a * u + b * v < c := by
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · linarith [mul_lt_mul_of_pos_left hu ha', mul_le_mul_of_nonneg_left hv.le hb]

private lemma convex_ehlersKundtB1Domain (m : ℝ) :
    Convex ℝ (Lorentzian.ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, Lorentzian.mem_ehlersKundtB1Domain_iff] at hx hy ⊢
  change 2 * m < a * x 1 + b * y 1
  exact convex_comb_gt ha hb hab hx hy

/-- Connectedness of the Ehlers--Kundt B1 domain `ehlersKundtB1Domain m`. -/
theorem connectedSpace_ehlersKundtB1Domain (m : ℝ) :
    ConnectedSpace (Lorentzian.ehlersKundtB1Domain m) := by
  change ConnectedSpace ↑(Lorentzian.ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4)))
  rw [← isConnected_iff_connectedSpace]
  refine (convex_ehlersKundtB1Domain m).isConnected ⟨WithLp.toLp 2 ![0, 2 * m + 1, 0, 0], ?_⟩
  rw [SetLike.mem_coe, Lorentzian.mem_ehlersKundtB1Domain_iff]
  change 2 * m < 2 * m + 1; linarith

private lemma joinedIn_segment_kerrNUTDomain {a₀ n₀ : ℝ} {x y : EuclideanSpace ℝ (Fin 4)}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((1 - t) • x + t • y) ∈
        (Lorentzian.kerrNUTDomain a₀ n₀ : Set (EuclideanSpace ℝ (Fin 4)))) :
    JoinedIn (Lorentzian.kerrNUTDomain a₀ n₀ : Set (EuclideanSpace ℝ (Fin 4))) x y := by
  let γ : Path x y :=
    { toFun := fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact ⟨γ, fun t ↦ hseg t t.2.1 t.2.2⟩

private lemma joinedIn_kerrNUTDomain_one_zero (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ (Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4)))) :
    JoinedIn (Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4))) x
      (WithLp.toLp 2 ![0, 1, 0, 0]) := by
  rw [SetLike.mem_coe, Lorentzian.mem_kerrNUTDomain_iff] at hx
  obtain ⟨h2l, h2u, hpos⟩ := hx
  let p₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, x 1, x 2, 0]
  let q : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 0]
  have h1 : JoinedIn (Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4))) x p₁ := by
    refine joinedIn_segment_kerrNUTDomain fun t _ _ ↦ ?_
    rw [SetLike.mem_coe, Lorentzian.mem_kerrNUTDomain_iff]
    have hx1 : ((1 - t) • x + t • p₁) 1 = x 1 := by
      change (1 - t) * x 1 + t * x 1 = x 1; ring
    have hx2 : ((1 - t) • x + t • p₁) 2 = x 2 := by
      change (1 - t) * x 2 + t * x 2 = x 2; ring
    rw [hx1, hx2]; exact ⟨h2l, h2u, hpos⟩
  have hvert (r y : ℝ) (hr : 0 < r) (hyl : -1 < y) (hyu : y < 1) :
      JoinedIn (Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4)))
        (WithLp.toLp 2 ![0, r, y, 0]) q := by
    refine joinedIn_segment_kerrNUTDomain fun t ht0 ht1 ↦ ?_
    rw [SetLike.mem_coe, Lorentzian.mem_kerrNUTDomain_iff]
    have hr' : ((1 - t) • (WithLp.toLp 2 ![0, r, y, 0] : EuclideanSpace ℝ (Fin 4)) + t • q) 1 =
        (1 - t) * r + t := by
      change (1 - t) * r + t * 1 = (1 - t) * r + t; ring
    have hy' : ((1 - t) • (WithLp.toLp 2 ![0, r, y, 0] : EuclideanSpace ℝ (Fin 4)) + t • q) 2 =
        (1 - t) * y := by
      change (1 - t) * y + t * 0 = (1 - t) * y; ring
    rw [hr', hy']
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hpos' : 0 < (1 - t) * r + t := by
      simpa only [mul_one] using convex_comb_gt (sub_nonneg.mpr ht1) ht0 (by ring) hr one_pos
    positivity
  have hhoriz (r y : ℝ) (hyne : y ≠ 0) (hyl : -1 < y) (hyu : y < 1) :
      JoinedIn (Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4)))
        (WithLp.toLp 2 ![0, r, y, 0]) (WithLp.toLp 2 ![0, 1, y, 0]) := by
    refine joinedIn_segment_kerrNUTDomain fun t _ _ ↦ ?_
    rw [SetLike.mem_coe, Lorentzian.mem_kerrNUTDomain_iff]
    have hy' : ((1 - t) • (WithLp.toLp 2 ![0, r, y, 0] : EuclideanSpace ℝ (Fin 4)) +
        t • (WithLp.toLp 2 ![0, 1, y, 0] : EuclideanSpace ℝ (Fin 4))) 2 = y := by
      change (1 - t) * y + t * y = y; ring
    rw [hy']
    refine ⟨hyl, hyu, ?_⟩
    have hy2 : 0 < (0 + 1 * y) ^ 2 := by nlinarith [sq_pos_of_ne_zero hyne]
    nlinarith [sq_nonneg (((1 - t) • (WithLp.toLp 2 ![0, r, y, 0] : EuclideanSpace ℝ (Fin 4)) +
      t • (WithLp.toLp 2 ![0, 1, y, 0] : EuclideanSpace ℝ (Fin 4))) 1)]
  by_cases hy0 : x 2 = 0
  · by_cases hr : 0 < x 1
    · exact h1.trans (hvert (x 1) (x 2) hr h2l h2u)
    · have hrneg : x 1 < 0 := by
        have hx1ne : x 1 ≠ 0 := by intro h0; rw [h0, hy0] at hpos; norm_num at hpos
        exact lt_of_le_of_ne (not_lt.mp hr) hx1ne
      let p₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, x 1, (1 / 2 : ℝ), 0]
      have hup : JoinedIn
          (Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4))) p₁ p₂ := by
        refine joinedIn_segment_kerrNUTDomain fun t ht0 ht1 ↦ ?_
        rw [SetLike.mem_coe, Lorentzian.mem_kerrNUTDomain_iff]
        have hr' : ((1 - t) • p₁ + t • p₂) 1 = x 1 := by
          change (1 - t) * x 1 + t * x 1 = x 1; ring
        have hy' : ((1 - t) • p₁ + t • p₂) 2 = t / 2 := by
          change (1 - t) * x 2 + t * (1 / 2 : ℝ) = t / 2; rw [hy0]; ring
        rw [hr', hy']
        refine ⟨by linarith, by linarith, ?_⟩
        nlinarith [sq_pos_of_neg hrneg, sq_nonneg (0 + 1 * (t / 2))]
      exact h1.trans (hup.trans ((hhoriz (x 1) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num)).trans (hvert 1 (1 / 2) one_pos (by norm_num) (by norm_num))))
  · exact h1.trans ((hhoriz (x 1) (x 2) hy0 h2l h2u).trans (hvert 1 (x 2) one_pos h2l h2u))

private lemma connectedSpace_kerrNUTDomain_one_zero :
    ConnectedSpace (Lorentzian.kerrNUTDomain 1 0) := by
  change ConnectedSpace ↑(Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4)))
  rw [← isConnected_iff_connectedSpace]
  have hpc : IsPathConnected (Lorentzian.kerrNUTDomain 1 0 : Set (EuclideanSpace ℝ (Fin 4))) := by
    refine ⟨WithLp.toLp 2 ![0, 1, 0, 0], Lorentzian.witness_mem_kerrNUTDomain 1 0, fun y hy ↦ ?_⟩
    exact (joinedIn_kerrNUTDomain_one_zero y hy).symm
  exact hpc.isConnected

/-- Connectedness of the exterior `r > 0` Schwarzschild coordinate region. -/
theorem isConnected_exteriorSchwarzschild :
    IsConnected {x : EuclideanSpace ℝ (Fin 4) | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1} := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 4) | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1} := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx2l, hx2u, hx1⟩; rcases hy with ⟨hy2l, hy2u, hy1⟩
    exact ⟨by change -1 < a * x 2 + b * y 2; exact convex_comb_gt ha hb hab hx2l hy2l,
      by change a * x 2 + b * y 2 < 1; exact convex_comb_lt ha hb hab hx2u hy2u,
      by change 0 < a * x 1 + b * y 1; exact convex_comb_gt ha hb hab hx1 hy1⟩
  exact hconv.isConnected ⟨WithLp.toLp 2 ![0, 1, 0, 0], by
    refine ⟨by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num,
      by change (0 : ℝ) < 1; norm_num⟩⟩

/-- **Universal local-isometry obstruction between Ehlers--Kundt B1 and Kerr--NUT**: for every
$m > 0$, every $(M_0, a_0, n_0) \in \mathbb{R}^3$ (including $M_0 = n_0 = 0$), and every point
`x` of `ehlersKundtB1Domain m`, `ehlersKundtB1Metric m hm` is not locally isometric at `x` to
`ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem not_isLocallyIsometricToMetricAt_ehlersKundtB1_ingoingKerrNUT
    (m : ℝ) (hm : 0 < m) (M₀ a₀ n₀ : ℝ) (x : Lorentzian.ehlersKundtB1Domain m) :
    ¬ IsLocallyIsometricToMetricAt (Lorentzian.ehlersKundtB1Metric m hm)
        (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀) x := by
  intro h
  obtain ⟨U, hxU, f, hf⟩ := (isLocallyIsometricToMetricAt_def _ _ _).mp h
  exact Lorentzian.not_isLocalIsometry_ehlersKundtB1_ingoingKerrNUT hm M₀ a₀ n₀ U ⟨x, hxU⟩ f hf

private lemma annihilating_gradW_ehlersKundtB1 (m : ℝ) (hm : 0 < m)
    (x : Lorentzian.ehlersKundtB1Domain m) :
    Lorentzian.IsAnnihilatingPrincipalVMinus (Lorentzian.ehlersKundtB1Metric m hm)
      (Lorentzian.ehlersKundtB1Orientation m) x
      (gradWeylScalarW (Lorentzian.ehlersKundtB1Metric m hm)
        (Lorentzian.ehlersKundtB1Orientation m) x) := by
  change Lorentzian.IsAnnihilatingPrincipalVMinus (Lorentzian.ehlersKundtB1Metric m hm)
    (Lorentzian.ehlersKundtB1Orientation m) x
    (Lorentzian.gradWeylScalarW (Lorentzian.ehlersKundtB1Metric m hm)
      (Lorentzian.ehlersKundtB1Orientation m) x)
  rw [← Lorentzian.conformalWeylOneForm_ehlersKundtB1Metric m hm x]
  exact Lorentzian.isAnnihilatingPrincipalVMinus_ehlersKundtB1Metric m hm x

/-- **Refutation of Theorem 3 (`theo:kerr-local`, sufficiency direction)**: for every $m > 0$, the
smooth nonempty connected oriented 4-dimensional Lorentzian Ehlers--Kundt B1 spacetime
`(ehlersKundtB1Domain m, ehlersKundtB1Metric m hm)` satisfies **every** standing and local
hypothesis of Theorem 3 — Ricci-flatness (`IsEinsteinWith ... 0`), genuine Petrov type D
(Theorem 2 / Eq. 29), the Kerr Killing condition Eq. (31), the zero-NUT condition Eq. (32), and
the Ferrando--Sáez algebraic sign condition Eq. (33) in its generic nonzero-denominator branch
($18\,\mathrm{Re}(\tilde{w}^3 \tilde{Z}^*) - |\tilde{Z}|^2 < 0$) — yet its Weyl gradient
annihilates the principal timelike 2-plane $\mathcal{V}_-$ and it is nowhere locally isometric to
any Kerr metric `ingoingKerrNUTMetric M₀ a₀ 0` (for any $M_0, a_0 \in \mathbb{R}$). -/
theorem refute_theorem_3_kerr_local (m : ℝ) (hm : 0 < m) :
    let g := Lorentzian.ehlersKundtB1Metric m hm
    let o := Lorentzian.ehlersKundtB1Orientation m
    (Lorentzian.ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))).Nonempty ∧
      ConnectedSpace (Lorentzian.ehlersKundtB1Domain m) ∧
      IsLorentzianMetric 3 g ∧ g.IsEinsteinWith g.leviCivitaConnection 0 ∧
      (∀ x, g.leviCivitaConnection.ricciTensor x = 0) ∧ IsPetrovTypeD g o ∧
      (∀ x, IsComplexSymmetricRankOne (kerrWeylGradBilin g o x)) ∧
      (∀ x, (kerrNutScalar (weylScalarW g o x) (weylGradSqScalar g o x)).im = 0) ∧
      (∀ x, kerrSignCondition (weylScalarW g o x) (weylGradSqScalar g o x)) ∧
      (∀ x, kerrDenomScalar (weylScalarW g o x) (weylGradSqScalar g o x) < 0) ∧
      (∀ x, Lorentzian.IsAnnihilatingPrincipalVMinus g o x (gradWeylScalarW g o x)) ∧
      (∀ (x : Lorentzian.ehlersKundtB1Domain m) (M₀ a₀ : ℝ),
        ¬ IsLocallyIsometricToMetricAt g (Lorentzian.ingoingKerrNUTMetric M₀ a₀ 0) x) :=
  ⟨Lorentzian.nonempty_ehlersKundtB1Domain hm,
    connectedSpace_ehlersKundtB1Domain m,
    Lorentzian.isLorentzianMetric_ehlersKundtB1Metric m hm,
    Lorentzian.isEinsteinWith_zero_ehlersKundtB1Metric m hm,
    Lorentzian.ricciTensor_ehlersKundtB1Metric_eq_zero m hm,
    Lorentzian.isPetrovTypeD_ehlersKundtB1Metric m hm,
    Lorentzian.isComplexSymmetricRankOne_kerrWeylGradBilin_ehlersKundtB1Metric m hm,
    Lorentzian.kerrNutScalar_ehlersKundtB1Metric_im_eq_zero m hm,
    Lorentzian.kerrSignCondition_ehlersKundtB1Metric m hm,
    Lorentzian.kerrDenomScalar_ehlersKundtB1Metric_neg m hm,
    annihilating_gradW_ehlersKundtB1 m hm,
    fun x M₀ a₀ ↦ not_isLocallyIsometricToMetricAt_ehlersKundtB1_ingoingKerrNUT m hm M₀ a₀ 0 x⟩

/-- **Refutation of Remark 1 (`rem:kerr-nut`, sufficiency direction)**: for every $m > 0$, the
smooth nonempty connected oriented 4-dimensional Lorentzian Ehlers--Kundt B1 spacetime
`(ehlersKundtB1Domain m, ehlersKundtB1Metric m hm)` satisfies every standing and local hypothesis
of Remark 1 — Ricci-flatness, genuine Petrov type D, and Eq. (31) — yet its Weyl gradient
annihilates $\mathcal{V}_-$ and it is nowhere locally isometric to any Kerr--NUT metric
`ingoingKerrNUTMetric M₀ a₀ n₀` (for any $M_0, a_0, n_0 \in \mathbb{R}$). -/
theorem refute_remark_1_kerr_nut (m : ℝ) (hm : 0 < m) :
    let g := Lorentzian.ehlersKundtB1Metric m hm
    let o := Lorentzian.ehlersKundtB1Orientation m
    (Lorentzian.ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))).Nonempty ∧
      ConnectedSpace (Lorentzian.ehlersKundtB1Domain m) ∧
      IsLorentzianMetric 3 g ∧ g.IsEinsteinWith g.leviCivitaConnection 0 ∧
      (∀ x, g.leviCivitaConnection.ricciTensor x = 0) ∧ IsPetrovTypeD g o ∧
      (∀ x, IsComplexSymmetricRankOne (kerrWeylGradBilin g o x)) ∧
      (∀ x, Lorentzian.IsAnnihilatingPrincipalVMinus g o x (gradWeylScalarW g o x)) ∧
      (∀ (x : Lorentzian.ehlersKundtB1Domain m) (M₀ a₀ n₀ : ℝ),
        ¬ IsLocallyIsometricToMetricAt g (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀) x) :=
  ⟨Lorentzian.nonempty_ehlersKundtB1Domain hm,
    connectedSpace_ehlersKundtB1Domain m,
    Lorentzian.isLorentzianMetric_ehlersKundtB1Metric m hm,
    Lorentzian.isEinsteinWith_zero_ehlersKundtB1Metric m hm,
    Lorentzian.ricciTensor_ehlersKundtB1Metric_eq_zero m hm,
    Lorentzian.isPetrovTypeD_ehlersKundtB1Metric m hm,
    Lorentzian.isComplexSymmetricRankOne_kerrWeylGradBilin_ehlersKundtB1Metric m hm,
    annihilating_gradW_ehlersKundtB1 m hm,
    fun x M₀ a₀ n₀ ↦ not_isLocallyIsometricToMetricAt_ehlersKundtB1_ingoingKerrNUT m hm M₀ a₀ n₀ x⟩

/-- **Standing-hypothesis non-vacuity witness for Theorem 3 and Remark 1**:
1. `ehlersKundtB1Domain 1` is a nonempty connected open subset of `ℝ^4` containing `(0, 3, 0, 0)`,
   equipped with the 4D Lorentzian Ricci-flat Petrov type D metric `ehlersKundtB1Metric 1`.
2. `kerrNUTDomain 0 0` is a nonempty open subset of `ℝ^4` containing `(0, 1, 0, 0)` inside its
   connected exterior open submanifold `{x | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1}`, equipped with the 4D
   Lorentzian Ricci-flat Petrov type D Schwarzschild metric `ingoingKerrNUTMetric 1 0 0`.
3. `kerrNUTDomain 1 0` is a nonempty connected open subset of `ℝ^4` containing `(0, 1, 0, 0)`,
   equipped with the 4D Lorentzian Ricci-flat Petrov type D spinning Kerr metric
   `ingoingKerrNUTMetric 1 1 0`. -/
theorem nonvacuity_theorem_3_standing :
    (WithLp.toLp 2 ![0, 3, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ Lorentzian.ehlersKundtB1Domain 1 ∧
      ConnectedSpace (Lorentzian.ehlersKundtB1Domain 1) ∧
      IsLorentzianMetric 3 (Lorentzian.ehlersKundtB1Metric 1 zero_lt_one) ∧
      (Lorentzian.ehlersKundtB1Metric 1 zero_lt_one).IsEinsteinWith
        (Lorentzian.ehlersKundtB1Metric 1 zero_lt_one).leviCivitaConnection 0 ∧
      IsPetrovTypeD (Lorentzian.ehlersKundtB1Metric 1 zero_lt_one)
        (Lorentzian.ehlersKundtB1Orientation 1) ∧
    (WithLp.toLp 2 ![0, 1, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ Lorentzian.kerrNUTDomain 0 0 ∧
      IsConnected {x : EuclideanSpace ℝ (Fin 4) | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1} ∧
      ({x : EuclideanSpace ℝ (Fin 4) | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1} ⊆
        (Lorentzian.kerrNUTDomain 0 0 : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      IsLorentzianMetric 3 (Lorentzian.ingoingKerrNUTMetric 1 0 0) ∧
      (Lorentzian.ingoingKerrNUTMetric 1 0 0).IsEinsteinWith
        (Lorentzian.ingoingKerrNUTMetric 1 0 0).leviCivitaConnection 0 ∧
      IsPetrovTypeD (Lorentzian.ingoingKerrNUTMetric 1 0 0) (Lorentzian.kerrNUTOrientation 0 0) ∧
    (WithLp.toLp 2 ![0, 1, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ Lorentzian.kerrNUTDomain 1 0 ∧
      ConnectedSpace (Lorentzian.kerrNUTDomain 1 0) ∧
      IsLorentzianMetric 3 (Lorentzian.ingoingKerrNUTMetric 1 1 0) ∧
      (Lorentzian.ingoingKerrNUTMetric 1 1 0).IsEinsteinWith
        (Lorentzian.ingoingKerrNUTMetric 1 1 0).leviCivitaConnection 0 ∧
      IsPetrovTypeD (Lorentzian.ingoingKerrNUTMetric 1 1 0)
        (Lorentzian.kerrNUTOrientation 1 0) := by
  refine ⟨?_, connectedSpace_ehlersKundtB1Domain 1,
    Lorentzian.isLorentzianMetric_ehlersKundtB1Metric 1 zero_lt_one,
    Lorentzian.isEinsteinWith_zero_ehlersKundtB1Metric 1 zero_lt_one,
    Lorentzian.isPetrovTypeD_ehlersKundtB1Metric 1 zero_lt_one,
    Lorentzian.witness_mem_kerrNUTDomain 0 0,
    isConnected_exteriorSchwarzschild, ?_,
    Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric 1 0 0,
    Lorentzian.isEinsteinWith_zero_ingoingKerrNUTMetric 1 0 0,
    Lorentzian.isPetrovTypeD_ingoingKerrNUTMetric (Or.inl one_ne_zero),
    Lorentzian.witness_mem_kerrNUTDomain 1 0,
    connectedSpace_kerrNUTDomain_one_zero,
    Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric 1 1 0,
    Lorentzian.isEinsteinWith_zero_ingoingKerrNUTMetric 1 1 0,
    Lorentzian.isPetrovTypeD_ingoingKerrNUTMetric (Or.inl one_ne_zero)⟩
  · simpa only [mul_one] using Lorentzian.witness_mem_ehlersKundtB1Domain (m := 1) zero_lt_one
  · intro x ⟨h2l, h2u, h1⟩
    rw [SetLike.mem_coe, Lorentzian.mem_kerrNUTDomain_iff]
    exact ⟨h2l, h2u, by positivity⟩

end RefutationsAndNonVacuity

end

end Papers.arxiv_2308_04783
