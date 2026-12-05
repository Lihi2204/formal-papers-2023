module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2303_11605.Defs
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure

/-!
# Divergence Theorems, Audit of 2-Radical Green Identities, and Nonlinear Integral Bounds

Sections 4–7 of `arXiv:2303.11605v1` (`main.tex:352–387`) state the classical divergence theorems
without and with boundary alongside four proposed "2-radical Green's formulas" obtained by
substituting the refuted identity $\mathrm{div}(h\,\mathrm{grad}\,f) = h(\mathfrak{D}f)
+ \langle\mathrm{grad}\,h, \mathrm{grad}\,f\rangle$ (`main.tex:265`) into the divergence theorem:

1. **Divergence Theorem I (`main.tex:358–362`, valid)**: for any compactly supported $C^1$ vector
   field $P$ on a boundaryless Riemannian manifold $(M, g)$, $\int_M \mathrm{div}\,P\,dV = 0$.
2. **2-Radical Green Formulas without Boundary (`main.tex:366, 370`, refuted)**:
   - $\int_M \{h\,\mathfrak{D}f + \langle\nabla h, \nabla f\rangle\}\,dV = 0$ (`main.tex:366`).
   - $\int_M \{h\,\mathfrak{D}f - f\,\mathfrak{D}h\}\,dV = 0$ (`main.tex:370`).
3. **Divergence Theorem with Boundary (`main.tex:373–378`, valid)** and classical Green identities
   on compact intervals $[a, b]$.
4. **2-Radical Green Formulas with Boundary (`main.tex:382, 386`, refuted)**:
   - $\int_a^b \{h\,\mathfrak{D}f + h' f'\}\,dx = h(b)f'(b) - h(a)f'(a)$ (`main.tex:382`).
   - $\int_a^b \{h\,\mathfrak{D}f - f\,\mathfrak{D}h\}\,dx = (h(b)f'(b) - f(b)h'(b))
     - (h(a)f'(a) - f(a)h'(a))$ (`main.tex:386`).

This module proves the valid divergence and classical Green identities, proves that
`TauCeti.riemannianVolume` is an `IsOpenPosMeasure` on every Riemannian manifold, proves
unconditional `¬ ...` refutations of all four 2-radical Green formulas (both on compact
Riemannian manifolds, on $\mathbb{R}^{n+1}$ with compactly supported smooth functions, and on
every compact interval $[a, b]$ with $a < b$), and proves the genuine nonlinear integral laws:
* $\int_M (\mathfrak{D}f)^2\,dV = \int_M |\Delta_g f|\,dV$,
* $|\int_M \langle\nabla h, \nabla f\rangle\,dV| \le \int_M |h|\,(\mathfrak{D}f)^2\,dV$,
* $(\int_M |h|\,\mathfrak{D}f\,dV)^2 \le (\int_M h^2\,dV)(\int_M |\Delta_g f|\,dV)$,
* Harmonic gradient vanishing for compactly supported solutions of $\mathfrak{D}f = 0$.

## Main declarations

* `Papers.arxiv_2303_11605.isOpenPosMeasure_riemannianVolume`
* `Papers.arxiv_2303_11605.manifold_divergence_theorem`
* `Papers.arxiv_2303_11605.interval_divergence_theorem`,
  `Papers.arxiv_2303_11605.interval_green_first_identity`,
  `Papers.arxiv_2303_11605.interval_green_second_identity`
* `Papers.arxiv_2303_11605.ClaimedRadicalGreenFirstCompact`,
  `Papers.arxiv_2303_11605.not_claimedRadicalGreenFirstCompact_of_compact`,
  `Papers.arxiv_2303_11605.not_claimedRadicalGreenFirstCompact_euclidean`
* `Papers.arxiv_2303_11605.ClaimedRadicalGreenSecondCompact`,
  `Papers.arxiv_2303_11605.not_claimedRadicalGreenSecondCompact_of_compact`,
  `Papers.arxiv_2303_11605.not_claimedRadicalGreenSecondCompact_euclidean`
* `Papers.arxiv_2303_11605.ClaimedRadicalGreenFirstBoundary1D`,
  `Papers.arxiv_2303_11605.not_claimedRadicalGreenFirstBoundary1D`
* `Papers.arxiv_2303_11605.ClaimedRadicalGreenSecondBoundary1D`,
  `Papers.arxiv_2303_11605.not_claimedRadicalGreenSecondBoundary1D`
* `Papers.arxiv_2303_11605.integral_radicalLaplaceBeltrami_sq_eq`,
  `Papers.arxiv_2303_11605.abs_integral_inner_mgradient_le_integral_mul_radical_sq`,
  `Papers.arxiv_2303_11605.sq_integral_abs_mul_radicalLaplaceBeltrami_le`,
  `Papers.arxiv_2303_11605.mgradient_eq_zero_of_compactSupport_radicalLaplaceBeltrami_eq_zero`

## Source correspondence

* `main.tex:358–362` — `manifold_divergence_theorem`
* `main.tex:364–372` — `ClaimedRadicalGreenFirstCompact`, `ClaimedRadicalGreenSecondCompact`
* `main.tex:373–378` — `interval_divergence_theorem`
* `main.tex:379–387` — `ClaimedRadicalGreenFirstBoundary1D`, `ClaimedRadicalGreenSecondBoundary1D`

## Formalization Notes

All four 2-radical Green identities (`main.tex:366, 370, 382, 386`) replace the signed linear
Laplacian $\Delta_g f$ in classical integration by parts by the nonnegative nonlinear operator
$\mathfrak{D}f = \sqrt{|\Delta_g f|}$, and fail on smooth witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open Bundle FiberBundle InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Laplacian Manifold Topology

local instance instModelSpaceContinuousRiemannianBundle
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := 1)

/-! ### 1. Positivity of Riemannian volume on nonempty open sets and Cauchy–Schwarz -/

section MeasureFoundations

/-- On any $C^1$ manifold equipped with a continuous Riemannian bundle,
`TauCeti.riemannianVolume I M` assigns strictly positive measure to every nonempty open set
(`IsOpenPosMeasure`). -/
theorem isOpenPosMeasure_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    (TauCeti.riemannianVolume I M).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  rcases hne with ⟨α, hαU⟩
  let V : Set M := U ∩ (chartAt H α).source
  have hV_open : IsOpen V := hU.inter (chartAt H α).open_source
  have hV_ne : V.Nonempty := ⟨α, hαU, mem_chart_source H α⟩
  have hV_sub : V ⊆ (chartAt H α).source := inter_subset_right
  have hpos : 0 < TauCeti.chartRiemannianVolume (I := I) α V :=
    TauCeti.chartRiemannianVolume_pos_of_isOpen_subset_source α hV_open hV_sub hV_ne
  rw [← TauCeti.riemannianVolume_apply_of_subset hV_sub] at hpos
  exact ne_of_gt (hpos.trans_le (measure_mono inter_subset_left))

/-- A continuous nonnegative integrable function whose integral against an `IsOpenPosMeasure`
vanishes is identically zero everywhere. -/
theorem eq_zero_of_integral_eq_zero_of_nonneg
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {g : X → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) (hint0 : ∫ x, g x ∂μ = 0) :
    ∀ x : X, g x = 0 := by
  intro x
  by_contra hne
  have hsupp_open : IsOpen (Function.support g) := hg_cont.isOpen_support
  have hsupp_ne : (Function.support g).Nonempty := ⟨x, hne⟩
  have hmeas_pos : 0 < μ (Function.support g) :=
    pos_iff_ne_zero.mpr (hsupp_open.measure_ne_zero μ hsupp_ne)
  have hint_pos : 0 < ∫ y, g y ∂μ :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nonneg) hg_int).mpr hmeas_pos
  linarith

/-- Elementary real integral Cauchy–Schwarz inequality $(\int fg\,d\mu)^2 \le (\int f^2\,d\mu)
(\int g^2\,d\mu)$ proved via nonnegativity of quadratic forms. -/
theorem sq_l2Inner_le_mul_l2EnergySq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    l2Inner μ f g ^ 2 ≤ l2EnergySq μ f * l2EnergySq μ g := by
  rw [l2Inner_def, l2EnergySq_def, l2EnergySq_def]
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hC0 : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (g x)
  by_cases hC_eq : C = 0
  · have hquad (t : ℝ) : 0 ≤ A + 2 * t * B + t ^ 2 * C := by
      have h0 : 0 ≤ ∫ x, (f x + t * g x) ^ 2 ∂μ :=
        integral_nonneg fun x ↦ sq_nonneg _
      have hexp : ∫ x, (f x + t * g x) ^ 2 ∂μ = A + 2 * t * B + t ^ 2 * C := by
        have hpt (x : α) : (f x + t * g x) ^ 2 =
            f x ^ 2 + ((2 * t) * (f x * g x) + t ^ 2 * g x ^ 2) := by ring
        have h23 : Integrable (fun x ↦ (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2) μ :=
          (hfg.const_mul (2 * t)).add (hg2.const_mul (t ^ 2))
        simp_rw [hpt]
        rw [integral_add hf2 h23,
          integral_add (hfg.const_mul (2 * t)) (hg2.const_mul (t ^ 2)),
          integral_const_mul, integral_const_mul]
        ring
      linarith
    have hB0 : B = 0 := by
      by_contra hBne
      have hspec := hquad (-(A + 1) / (2 * B))
      rw [hC_eq, mul_zero, add_zero] at hspec
      have hsimp : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp [hBne]
      linarith
    rw [hB0, hC_eq]
    norm_num
  · have hC_pos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_eq)
    have h0 : 0 ≤ ∫ x, (C * f x - B * g x) ^ 2 ∂μ :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexp : ∫ x, (C * f x - B * g x) ^ 2 ∂μ = C * (A * C - B ^ 2) := by
      have hpt (x : α) : (C * f x - B * g x) ^ 2 =
          C ^ 2 * f x ^ 2 + ((-2 * B * C) * (f x * g x) + B ^ 2 * g x ^ 2) := by ring
      have h23 : Integrable (fun x ↦ (-2 * B * C) * (f x * g x) + B ^ 2 * g x ^ 2) μ :=
        (hfg.const_mul (-2 * B * C)).add (hg2.const_mul (B ^ 2))
      simp_rw [hpt]
      rw [integral_add (hf2.const_mul (C ^ 2)) h23,
        integral_add (hfg.const_mul (-2 * B * C)) (hg2.const_mul (B ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [hexp] at h0
    have hsub : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right h0 hC_pos
    linarith

end MeasureFoundations

/-! ### 2. Valid Divergence Theorems and Classical Green Identities (`main.tex:358–378`) -/

section ValidDivergenceAndGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Divergence Theorem (I)** (`main.tex:358–362`): for a compactly supported $C^1$ vector field
$P$ on a smooth boundaryless Riemannian manifold $(M, g)$,
$\int_M (\mathrm{div}\,P)\,dV = 0$. -/
theorem manifold_divergence_theorem {P : (x : M) → TangentSpace I x}
    (hP : ContMDiff I I.tangent 1 (T% P)) (hc : HasCompactSupport (β := E) P) :
    ∫ x, TauCeti.Manifold.divergence I P x ∂TauCeti.riemannianVolume I M = 0 :=
  TauCeti.Manifold.integral_divergence_eq_zero hP hc

/-- Classical Green's first identity on $(M, g)$ (using the linear Laplace–Beltrami operator
$\Delta_g f$ rather than $\mathfrak{D}f$): for compactly supported $h \in C^1(M)$ and
$f \in C^2(M)$, $\int_M \{h\,\Delta_g f + \langle\nabla h, \nabla f\rangle\}\,dV = 0$. -/
theorem manifold_green_first_identity {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 1 h) (hhc : HasCompactSupport h) :
    ∫ x, h x * TauCeti.Manifold.laplaceBeltrami I f x ∂TauCeti.riemannianVolume I M =
      -∫ x, inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x)
        ∂TauCeti.riemannianVolume I M :=
  TauCeti.Manifold.integral_mul_laplaceBeltrami hh hhc hf

/-- Classical Green's second identity on $(M, g)$ (using $\Delta_g$ rather than $\mathfrak{D}$):
for compactly supported $h \in C^2(M)$ and $f \in C^2(M)$,
$\int_M h\,\Delta_g f\,dV = \int_M f\,\Delta_g h\,dV$. -/
theorem manifold_green_second_identity {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) (hhc : HasCompactSupport h) :
    ∫ x, h x * TauCeti.Manifold.laplaceBeltrami I f x ∂TauCeti.riemannianVolume I M =
      ∫ x, f x * TauCeti.Manifold.laplaceBeltrami I h x ∂TauCeti.riemannianVolume I M := by
  simpa only [mul_comm (f _)] using
    TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hh hhc hf

end ValidDivergenceAndGreen

section IntervalDivergenceAndGreen

/-- **One-dimensional Divergence Theorem with Boundary** (`main.tex:373–378`): on $[a, b]$ with
outward unit normals $\nu(b) = +1$ and $\nu(a) = -1$, for any $P \in C^1(\mathbb{R})$,
$\int_a^b P'(x)\,dx = P(b)\cdot 1 + P(a)\cdot (-1)$. -/
theorem interval_divergence_theorem {a b : ℝ} {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) :
    ∫ x in a..b, deriv P x = P b * 1 + P a * (-1) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt P (deriv P x) x :=
    fun x _ ↦ (hP.differentiable one_ne_zero x).hasDerivAt
  have hint : IntervalIntegrable (deriv P) volume a b :=
    hP.continuous_deriv_one.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- Classical Green's first identity on $[a, b]$: for $f \in C^2(\mathbb{R})$ and
$h \in C^1(\mathbb{R})$, $\int_a^b (h f'' + h' f')\,dx = h(b)f'(b) - h(a)f'(a)$. -/
theorem interval_green_first_identity {a b : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 1 h) :
    ∫ x in a..b, (h x * iteratedDeriv 2 f x + deriv h x * deriv f x) =
      h b * deriv f b - h a * deriv f a := by
  have hdf_c1 : ContDiff ℝ 1 (deriv f) :=
    (show ContDiff ℝ (1 + 1) f from hf).deriv'
  have hprod_c1 : ContDiff ℝ 1 (h * deriv f) := hh.mul hdf_c1
  have hderiv_eq (x : ℝ) :
      deriv (h * deriv f) x = h x * iteratedDeriv 2 f x + deriv h x * deriv f x := by
    have hd := ((hh.differentiable one_ne_zero x).hasDerivAt.mul
      (hdf_c1.differentiable one_ne_zero x).hasDerivAt).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    linarith [hd]
  have hdiv := interval_divergence_theorem (a := a) (b := b) hprod_c1
  simp_rw [hderiv_eq, Pi.mul_apply] at hdiv
  linarith

/-- Classical Green's second identity on $[a, b]$: for $f, h \in C^2(\mathbb{R})$,
$\int_a^b (h f'' - f h'')\,dx = (h(b)f'(b) - f(b)h'(b)) - (h(a)f'(a) - f(a)h'(a))$. -/
theorem interval_green_second_identity {a b : ℝ} {f h : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) :
    ∫ x in a..b, (h x * iteratedDeriv 2 f x - f x * iteratedDeriv 2 h x) =
      (h b * deriv f b - f b * deriv h b) - (h a * deriv f a - f a * deriv h a) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hg1 := interval_green_first_identity (a := a) (b := b) hf hh1
  have hg2 := interval_green_first_identity (a := a) (b := b) hh hf1
  have hint1 : IntervalIntegrable
      (fun x ↦ h x * iteratedDeriv 2 f x + deriv h x * deriv f x) volume a b := by
    have hc : Continuous (fun x ↦ h x * iteratedDeriv 2 f x + deriv h x * deriv f x) :=
      (hh.continuous.mul (hf.continuous_iteratedDeriv 2 (by norm_num))).add
        (hh1.continuous_deriv_one.mul hf1.continuous_deriv_one)
    exact hc.intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun x ↦ f x * iteratedDeriv 2 h x + deriv f x * deriv h x) volume a b := by
    have hc : Continuous (fun x ↦ f x * iteratedDeriv 2 h x + deriv f x * deriv h x) :=
      (hf.continuous.mul (hh.continuous_iteratedDeriv 2 (by norm_num))).add
        (hf1.continuous_deriv_one.mul hh1.continuous_deriv_one)
    exact hc.intervalIntegrable a b
  have hsub := intervalIntegral.integral_sub hint1 hint2
  have hcongr : (fun x ↦ (h x * iteratedDeriv 2 f x + deriv h x * deriv f x) -
        (f x * iteratedDeriv 2 h x + deriv f x * deriv h x)) =
      fun x ↦ h x * iteratedDeriv 2 f x - f x * iteratedDeriv 2 h x := by
    ext x; ring
  rw [hcongr] at hsub
  linarith [hsub, hg1, hg2]

end IntervalDivergenceAndGreen

/-! ### 3. Unconditional Disproofs of All Four 2-Radical Green Identities (`main.tex:366–386`) -/

section RefutedGreenIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- Literal first 2-radical Green identity without boundary (`main.tex:366`): whenever
$h\,\mathrm{grad}\,f$ has compact support,
$\int_M \{h\,\mathfrak{D}f + \langle\nabla h, \nabla f\rangle\}\,dV = 0$. -/
def ClaimedRadicalGreenFirstCompact (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ f h : M → ℝ, ContMDiff I 𝓘(ℝ) 2 f → ContMDiff I 𝓘(ℝ) 1 h →
    HasCompactSupport (β := E) (fun x ↦ h x • TauCeti.Manifold.mgradient I f x) →
      ∫ x, (h x * radicalLaplaceBeltrami I f x +
        inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x))
          ∂TauCeti.riemannianVolume I M = 0

/-- Literal second 2-radical Green identity without boundary (`main.tex:370`): whenever $f, h$
both have compact support, $\int_M \{h\,\mathfrak{D}f - f\,\mathfrak{D}h\}\,dV = 0$. -/
def ClaimedRadicalGreenSecondCompact (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ f h : M → ℝ, ContMDiff I 𝓘(ℝ) 2 f → ContMDiff I 𝓘(ℝ) 2 h →
    HasCompactSupport f → HasCompactSupport h →
      ∫ x, (h x * radicalLaplaceBeltrami I f x - f x * radicalLaplaceBeltrami I h x)
        ∂TauCeti.riemannianVolume I M = 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On any compact boundaryless Riemannian manifold $(M, g)$ admitting a $C^2$ function with
non-identically-zero Laplace–Beltrami, `ClaimedRadicalGreenFirstCompact` (`main.tex:366`) fails:
setting $h \equiv 1$ reduces the integrand to $\mathfrak{D}f \ge 0$, which is strictly positive on
an open set of positive Riemannian volume. -/
theorem not_claimedRadicalGreenFirstCompact_of_compact [CompactSpace M]
    (hex : ∃ (f : M → ℝ) (x₀ : M),
      ContMDiff I 𝓘(ℝ) 2 f ∧ TauCeti.Manifold.laplaceBeltrami I f x₀ ≠ 0) :
    ¬ ClaimedRadicalGreenFirstCompact I M := by
  have _ : (TauCeti.riemannianVolume I M).IsOpenPosMeasure :=
    isOpenPosMeasure_riemannianVolume I
  intro hgreen
  rcases hex with ⟨f, x₀, hf, hne⟩
  let h : M → ℝ := fun _ ↦ 1
  have hh : ContMDiff I 𝓘(ℝ) 1 h := contMDiff_const
  have hcs : HasCompactSupport (β := E) (fun x ↦ h x • TauCeti.Manifold.mgradient I f x) :=
    HasCompactSupport.of_compactSpace _
  have hspec := hgreen f h hf hh hcs
  have hcongr : (fun x : M ↦ h x * radicalLaplaceBeltrami I f x +
      inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x)) =
      radicalLaplaceBeltrami I f := by
    ext x
    have hgh : TauCeti.Manifold.mgradient I h x = 0 := by
      change (TauCeti.Manifold.mgradient I fun _ : M ↦ (1 : ℝ)) x = 0
      rw [TauCeti.Manifold.mgradient_const]
      rfl
    simp [h, hgh]
  rw [hcongr] at hspec
  have hcont : Continuous (radicalLaplaceBeltrami I f) := continuous_radicalLaplaceBeltrami I hf
  have hint : Integrable (radicalLaplaceBeltrami I f) (TauCeti.riemannianVolume I M) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero := eq_zero_of_integral_eq_zero_of_nonneg hcont
    (radicalLaplaceBeltrami_nonneg I f) hint hspec x₀
  exact hne ((radicalLaplaceBeltrami_eq_zero_iff I).mp hzero)

/-- On any compact boundaryless Riemannian manifold $(M, g)$ admitting a $C^2$ function with
non-identically-zero Laplace–Beltrami, `ClaimedRadicalGreenSecondCompact` (`main.tex:370`) fails:
setting $h \equiv 1$ gives $h\,\mathfrak{D}f - f\,\mathfrak{D}h = \mathfrak{D}f$. -/
theorem not_claimedRadicalGreenSecondCompact_of_compact [CompactSpace M]
    (hex : ∃ (f : M → ℝ) (x₀ : M),
      ContMDiff I 𝓘(ℝ) 2 f ∧ TauCeti.Manifold.laplaceBeltrami I f x₀ ≠ 0) :
    ¬ ClaimedRadicalGreenSecondCompact I M := by
  have _ : (TauCeti.riemannianVolume I M).IsOpenPosMeasure :=
    isOpenPosMeasure_riemannianVolume I
  intro hgreen
  rcases hex with ⟨f, x₀, hf, hne⟩
  let h : M → ℝ := fun _ ↦ 1
  have hh : ContMDiff I 𝓘(ℝ) 2 h := contMDiff_const
  have hspec := hgreen f h hf hh (HasCompactSupport.of_compactSpace _)
    (HasCompactSupport.of_compactSpace _)
  have hcongr : (fun x : M ↦ h x * radicalLaplaceBeltrami I f x -
      f x * radicalLaplaceBeltrami I h x) = radicalLaplaceBeltrami I f := by
    ext x
    simp [h, radicalLaplaceBeltrami_const I 1 x]
  rw [hcongr] at hspec
  have hcont : Continuous (radicalLaplaceBeltrami I f) := continuous_radicalLaplaceBeltrami I hf
  have hint : Integrable (radicalLaplaceBeltrami I f) (TauCeti.riemannianVolume I M) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero := eq_zero_of_integral_eq_zero_of_nonneg hcont
    (radicalLaplaceBeltrami_nonneg I f) hint hspec x₀
  exact hne ((radicalLaplaceBeltrami_eq_zero_iff I).mp hzero)

end RefutedGreenIdentities

section EuclideanAndBoundaryRefutations

/-- Unconditional disproof of `ClaimedRadicalGreenFirstCompact` (`main.tex:366`) on noncompact
`EuclideanSpace ℝ (Fin (n + 1))` for every dimension $n + 1 \ge 1$, using a smooth bump function
$h \in C_c^\infty(\mathbb{R}^{n+1})$ and $f(y) = -\frac{1}{2}\|y\|^2$: classical Green's identity
gives $\int \langle\nabla h, \nabla f\rangle = (n + 1)\int h$, while $\mathfrak{D}f = \sqrt{n+1}$,
so the integral equals $(\sqrt{n+1} + n + 1)\int h > 0$. -/
theorem not_claimedRadicalGreenFirstCompact_euclidean (n : ℕ) :
    ¬ ClaimedRadicalGreenFirstCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) := by
  intro hgreen
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let I := (𝓘(ℝ, F) : ModelWithCorners ℝ F F)
  let μ := TauCeti.riemannianVolume I F
  have _ : μ.IsOpenPosMeasure := isOpenPosMeasure_riemannianVolume (M := F) I
  let b : ContDiffBump (0 : F) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let h : F → ℝ := b
  let f : F → ℝ := (-2⁻¹ : ℝ) • fun y : F ↦ ‖y‖ ^ 2
  have hf_cd : ContDiff ℝ 2 f := (contDiff_const (c := (-2⁻¹ : ℝ))).smul (contDiff_norm_sq ℝ)
  have hh_cd : ContDiff ℝ 1 h := b.contDiff (n := (1 : ℕ))
  have hf_md : ContMDiff I 𝓘(ℝ) 2 f := contMDiff_iff_contDiff.mpr hf_cd
  have hh_md : ContMDiff I 𝓘(ℝ) 1 h := contMDiff_iff_contDiff.mpr hh_cd
  have hhc : HasCompactSupport h := b.hasCompactSupport
  have hgrad_cs : HasCompactSupport (β := F)
      (fun x ↦ h x • TauCeti.Manifold.mgradient I f x) :=
    hhc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
  have hspec := hgreen f h hf_md hh_md hgrad_cs
  have hlap_f (x : F) : TauCeti.Manifold.laplaceBeltrami I f x = -((n + 1 : ℕ) : ℝ) := by
    rw [TauCeti.Manifold.laplaceBeltrami_smul I (-2⁻¹)
      (contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)) x,
      TauCeti.Manifold.laplaceBeltrami_norm_sq x, finrank_euclideanSpace_fin]
    ring
  have hrad_f (x : F) : radicalLaplaceBeltrami I f x = Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [radicalLaplaceBeltrami_def, hlap_f, abs_neg, abs_of_nonneg (by positivity)]
  have hgreen_lin := TauCeti.Manifold.integral_mul_laplaceBeltrami hh_md hhc hf_md
  have hlin_val : ∫ x, inner ℝ (TauCeti.Manifold.mgradient I h x)
      (TauCeti.Manifold.mgradient I f x) ∂μ = ((n + 1 : ℕ) : ℝ) * ∫ x, h x ∂μ := by
    have hfun : (fun x : F ↦ h x * TauCeti.Manifold.laplaceBeltrami I f x) =
        fun x : F ↦ -(((n + 1 : ℕ) : ℝ)) * h x := by
      ext x; rw [hlap_f]; ring
    rw [hfun, integral_const_mul] at hgreen_lin
    linarith
  have hint_h : Integrable h μ := hh_cd.continuous.integrable_of_hasCompactSupport hhc
  have hint_inner : Integrable (fun x : F ↦ inner ℝ (TauCeti.Manifold.mgradient I h x)
      (TauCeti.Manifold.mgradient I f x)) μ :=
    (TauCeti.Manifold.continuous_inner_mgradient hh_md (hf_md.of_le (by norm_num)))
      |>.integrable_of_hasCompactSupport (hhc.inner_mgradient _)
  have hfun1 : (fun x : F ↦ h x * radicalLaplaceBeltrami I f x) =
      fun x : F ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * h x := by
    ext x; rw [hrad_f]; ring
  have hint1 : Integrable (fun x : F ↦ h x * radicalLaplaceBeltrami I f x) μ := by
    rw [hfun1]
    exact hint_h.const_mul _
  rw [integral_add hint1 hint_inner, hfun1, integral_const_mul, hlin_val] at hspec
  have hcoef_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by positivity
  have hint_h_zero : ∫ x, h x ∂μ = 0 := by nlinarith
  have hh0 := eq_zero_of_integral_eq_zero_of_nonneg hh_cd.continuous (fun x ↦ b.nonneg' x)
    hint_h hint_h_zero 0
  have hb0 : h 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  linarith

/-- Unconditional disproof of `ClaimedRadicalGreenSecondCompact` (`main.tex:370`) on noncompact
`EuclideanSpace ℝ (Fin (n + 1))` for every dimension $n + 1 \ge 1$, using two concentric smooth
bump functions $f = b_1$ (`rIn = 1, rOut = 2`) and $h = b_2$ (`rIn = 3, rOut = 4`). -/
theorem not_claimedRadicalGreenSecondCompact_euclidean (n : ℕ) :
    ¬ ClaimedRadicalGreenSecondCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) := by
  intro hgreen
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let I := (𝓘(ℝ, F) : ModelWithCorners ℝ F F)
  let μ := TauCeti.riemannianVolume I F
  have _ : μ.IsOpenPosMeasure := isOpenPosMeasure_riemannianVolume (M := F) I
  let b₁ : ContDiffBump (0 : F) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let b₂ : ContDiffBump (0 : F) := ⟨3, 4, by norm_num, by norm_num⟩
  let f : F → ℝ := b₁
  let h : F → ℝ := b₂
  have hf_cd : ContDiff ℝ 2 f := b₁.contDiff (n := (2 : ℕ))
  have hh_cd : ContDiff ℝ 2 h := b₂.contDiff (n := (2 : ℕ))
  have hf_md : ContMDiff I 𝓘(ℝ) 2 f := contMDiff_iff_contDiff.mpr hf_cd
  have hh_md : ContMDiff I 𝓘(ℝ) 2 h := contMDiff_iff_contDiff.mpr hh_cd
  have hfc : HasCompactSupport f := b₁.hasCompactSupport
  have hhc : HasCompactSupport h := b₂.hasCompactSupport
  have hspec := hgreen f h hf_md hh_md hfc hhc
  have hpoint (x : F) :
      h x * radicalLaplaceBeltrami I f x - f x * radicalLaplaceBeltrami I h x =
        radicalLaplaceBeltrami I f x := by
    by_cases hx : ‖x‖ < 3
    · have hmem3 : x ∈ ball (0 : F) b₂.rIn := by
        change dist x 0 < 3
        rwa [dist_zero_right]
      have hev1 : h =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := b₂.eventuallyEq_one_of_mem_ball hmem3
      have hhx : h x = 1 := hev1.eq_of_nhds
      have hlap_h : Δ h x = 0 := by
        have hcongr := InnerProductSpace.laplacian_congr_nhds hev1
        rw [InnerProductSpace.laplacian_const] at hcongr
        exact hcongr.eq_of_nhds
      have hrad_h : radicalLaplaceBeltrami I h x = 0 := by
        rw [radicalLaplaceBeltrami_modelSpace_eq hh_cd x, radicalLaplacian_def, hlap_h]
        simp
      rw [hhx, hrad_h]
      ring
    · push Not at hx
      have hdist2 : b₁.rOut ≤ dist x 0 := by
        rw [dist_zero_right]
        change (2 : ℝ) ≤ ‖x‖
        linarith
      have hfx : f x = 0 := b₁.zero_of_le_dist hdist2
      have hball_out : ∀ᶠ y in 𝓝 x, 2 < ‖y‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : (2 : ℝ) < ‖x‖)
      have hev0 : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hball_out] with y hy
        apply b₁.zero_of_le_dist
        rw [dist_zero_right]
        exact le_of_lt hy
      have hlap_f : Δ f x = 0 := by
        have hcongr := InnerProductSpace.laplacian_congr_nhds hev0
        rw [InnerProductSpace.laplacian_const] at hcongr
        exact hcongr.eq_of_nhds
      have hrad_f : radicalLaplaceBeltrami I f x = 0 := by
        rw [radicalLaplaceBeltrami_modelSpace_eq hf_cd x, radicalLaplacian_def, hlap_f]
        simp
      rw [hfx, hrad_f]
      ring
  have hfun_eq : (fun x : F ↦ h x * radicalLaplaceBeltrami I f x -
      f x * radicalLaplaceBeltrami I h x) = radicalLaplaceBeltrami I f := funext hpoint
  rw [hfun_eq] at hspec
  have hcont_rad : Continuous (radicalLaplaceBeltrami I f) :=
    continuous_radicalLaplaceBeltrami I hf_md
  have hint_rad : Integrable (radicalLaplaceBeltrami I f) μ := by
    have hcs_rad : HasCompactSupport (radicalLaplaceBeltrami I f) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : F) 2) ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      rw [mem_closedBall, dist_zero_right, not_le] at hnot
      have hball_out : ∀ᶠ y in 𝓝 x, 2 < ‖y‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hnot
      have hev0 : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hball_out] with y hy
        apply b₁.zero_of_le_dist
        rw [dist_zero_right]
        exact le_of_lt hy
      have hlap_f : Δ f x = 0 := by
        have hcongr := InnerProductSpace.laplacian_congr_nhds hev0
        rw [InnerProductSpace.laplacian_const] at hcongr
        exact hcongr.eq_of_nhds
      apply hx
      rw [radicalLaplaceBeltrami_modelSpace_eq hf_cd x, radicalLaplacian_def, hlap_f]
      simp
    exact hcont_rad.integrable_of_hasCompactSupport hcs_rad
  have hrad_zero := eq_zero_of_integral_eq_zero_of_nonneg hcont_rad
    (radicalLaplaceBeltrami_nonneg I f) hint_rad hspec
  have hlap_zero (x : F) : TauCeti.Manifold.laplaceBeltrami I f x = 0 :=
    (radicalLaplaceBeltrami_eq_zero_iff I).mp (hrad_zero x)
  have henergy := TauCeti.Manifold.integral_mul_laplaceBeltrami
    (hf_md.of_le (by norm_num)) hfc hf_md
  simp only [hlap_zero, mul_zero, integral_zero, real_inner_self_eq_norm_sq] at henergy
  have henergy0 : ∫ x, ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 ∂μ = 0 := by linarith
  have hcont_gn : Continuous (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) :=
    TauCeti.Manifold.continuous_norm_sq_mgradient (hf_md.of_le (by norm_num))
  have hint_gn : Integrable (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) μ := by
    have hcs_gn : HasCompactSupport (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) := by
      have heq_in : (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) =
          fun x : F ↦ inner ℝ (TauCeti.Manifold.mgradient I f x)
            (TauCeti.Manifold.mgradient I f x) := by
        ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq_in]
      exact hfc.inner_mgradient _
    exact hcont_gn.integrable_of_hasCompactSupport hcs_gn
  have hgn_zero := eq_zero_of_integral_eq_zero_of_nonneg hcont_gn (fun x ↦ sq_nonneg _)
    hint_gn henergy0
  let e₀ : F := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  let γ : ℝ → F := fun t ↦ t • e₀
  have hderiv_γ (t : ℝ) : HasDerivAt (f ∘ γ) 0 t := by
    have hdγ : HasDerivAt γ e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have hdf : DifferentiableAt ℝ f (γ t) := hf_cd.differentiable (by norm_num) (γ t)
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t hdγ
    have hval : fderiv ℝ f (γ t) e₀ = 0 := by
      have hm : TauCeti.Manifold.mgradient I f (γ t) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hgn_zero (γ t)))
      have hm0 : mvfderiv I f (γ t) = 0 :=
        (TauCeti.Manifold.mgradient_eq_zero_iff (I := I) (f := f) (x := γ t)).mp hm
      let v : TangentSpace I (γ t) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t)).symm e₀
      have hv : mvfderiv I f (γ t) v = 0 := by rw [hm0]; rfl
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hv
      simpa [v] using hv
    rwa [hval] at hcomp
  have hconst : (f ∘ γ) 3 = (f ∘ γ) 0 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 3)
      (fun t _ ↦ hderiv_γ t) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hsub
    linarith
  have hf0 : (f ∘ γ) 0 = 1 := by
    simp only [Function.comp_apply, γ, zero_smul]
    exact b₁.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hf3 : (f ∘ γ) 3 = 0 := by
    simp only [Function.comp_apply, γ]
    apply b₁.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have he0 : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [e₀]
      · intro i _ hi0
        simp [e₀, hi0]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [he0, mul_one]
    exact (by norm_num : (2 : ℝ) ≤ 3)
  linarith

/-- Literal first 2-radical Green identity with boundary (`main.tex:382`) on $[a, b]$ ($a < b$):
$\int_a^b \{h\,\mathfrak{D}f + h' f'\}\,dx = h(b)f'(b) - h(a)f'(a)$. -/
def ClaimedRadicalGreenFirstBoundary1D (a b : ℝ) : Prop :=
  ∀ f h : ℝ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 1 h →
    ∫ x in a..b, (h x * radicalLaplacian1D f x + deriv h x * deriv f x) =
      h b * deriv f b - h a * deriv f a

/-- Literal second 2-radical Green identity with boundary (`main.tex:386`) on $[a, b]$ ($a < b$):
$\int_a^b \{h\,\mathfrak{D}f - f\,\mathfrak{D}h\}\,dx = (h(b)f'(b) - f(b)h'(b))
- (h(a)f'(a) - f(a)h'(a))$. -/
def ClaimedRadicalGreenSecondBoundary1D (a b : ℝ) : Prop :=
  ∀ f h : ℝ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 h →
    ∫ x in a..b, (h x * radicalLaplacian1D f x - f x * radicalLaplacian1D h x) =
      (h b * deriv f b - f b * deriv h b) - (h a * deriv f a - f a * deriv h a)

/-- Unconditional disproof of `ClaimedRadicalGreenFirstBoundary1D a b` (`main.tex:382`) on every
nondegenerate interval $[a, b]$ ($a < b$): for $h \equiv 1$ and $f(x) = -(x - a)^2$, the left-hand
side is $\sqrt{2}(b - a) > 0$ whereas the boundary right-hand side is $-2(b - a) < 0$. -/
theorem not_claimedRadicalGreenFirstBoundary1D {a b : ℝ} (hab : a < b) :
    ¬ ClaimedRadicalGreenFirstBoundary1D a b := by
  intro hgreen
  let f : ℝ → ℝ := fun x ↦ -(x - a) ^ 2
  let h : ℝ → ℝ := fun _ ↦ 1
  have hf : ContDiff ℝ 2 f := ((contDiff_id.sub contDiff_const).pow 2).neg
  have hh : ContDiff ℝ 1 h := contDiff_const
  have hdf (x : ℝ) : deriv f x = -2 * (x - a) := by
    have hd : HasDerivAt f (-2 * (x - a)) x := by
      convert (((hasDerivAt_id x).sub_const a).pow 2).neg using 1
      · ext y; simp [f]
      · simp
    exact hd.deriv
  have hdd (x : ℝ) : iteratedDeriv 2 f x = -2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdf]
    have hd : HasDerivAt (fun y : ℝ ↦ -2 * (y - a)) (-2) x := by
      convert ((hasDerivAt_id x).sub_const a).const_mul (-2) using 1
      · ext y; simp
      · ring
    exact hd.deriv
  have hrad (x : ℝ) : radicalLaplacian1D f x = Real.sqrt 2 := by
    rw [radicalLaplacian1D_def, hdd x, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hspec := hgreen f h hf hh
  have hint_eq : (fun x : ℝ ↦ h x * radicalLaplacian1D f x + deriv h x * deriv f x) =
      fun _ : ℝ ↦ Real.sqrt 2 := by
    ext x
    simp [h, hrad]
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, hdf b, hdf a] at hspec
  dsimp [h] at hspec
  have hpos1 : 0 < (b - a) * Real.sqrt 2 := mul_pos (sub_pos.mpr hab) (by positivity)
  linarith

/-- Unconditional disproof of `ClaimedRadicalGreenSecondBoundary1D a b` (`main.tex:386`) on every
nondegenerate interval $[a, b]$ ($a < b$): for $h \equiv 1$ and $f(x) = -(x - a)^2$, the interior
integral is $\sqrt{2}(b - a) > 0$ whereas the boundary flux difference is $-2(b - a) < 0$. -/
theorem not_claimedRadicalGreenSecondBoundary1D {a b : ℝ} (hab : a < b) :
    ¬ ClaimedRadicalGreenSecondBoundary1D a b := by
  intro hgreen
  let f : ℝ → ℝ := fun x ↦ -(x - a) ^ 2
  let h : ℝ → ℝ := fun _ ↦ 1
  have hf : ContDiff ℝ 2 f := ((contDiff_id.sub contDiff_const).pow 2).neg
  have hh : ContDiff ℝ 2 h := contDiff_const
  have hdf (x : ℝ) : deriv f x = -2 * (x - a) := by
    have hd : HasDerivAt f (-2 * (x - a)) x := by
      convert (((hasDerivAt_id x).sub_const a).pow 2).neg using 1
      · ext y; simp [f]
      · simp
    exact hd.deriv
  have hdd (x : ℝ) : iteratedDeriv 2 f x = -2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdf]
    have hd : HasDerivAt (fun y : ℝ ↦ -2 * (y - a)) (-2) x := by
      convert ((hasDerivAt_id x).sub_const a).const_mul (-2) using 1
      · ext y; simp
      · ring
    exact hd.deriv
  have hrad_f (x : ℝ) : radicalLaplacian1D f x = Real.sqrt 2 := by
    rw [radicalLaplacian1D_def, hdd x, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hrad_h (x : ℝ) : radicalLaplacian1D h x = 0 := by
    rw [radicalLaplacian1D_def, iteratedDeriv_succ, iteratedDeriv_one]
    simp [h]
  have hspec := hgreen f h hf hh
  have hint_eq : (fun x : ℝ ↦ h x * radicalLaplacian1D f x - f x * radicalLaplacian1D h x) =
      fun _ : ℝ ↦ Real.sqrt 2 := by
    ext x
    simp [h, hrad_f, hrad_h]
  have hdh (x : ℝ) : deriv h x = 0 := by simp [h]
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, hdf b, hdf a, hdh b, hdh a] at hspec
  dsimp [h] at hspec
  have hpos1 : 0 < (b - a) * Real.sqrt 2 := mul_pos (sub_pos.mpr hab) (by positivity)
  linarith

end EuclideanAndBoundaryRefutations

/-! ### 4. Genuine Nonlinear Integral Identities, Bounds, and Harmonic Rigidity -/

section GenuineSquareIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Exact nonlinear $L^2$-to-$L^1$ integral identity:
$\int_M (\mathfrak{D}f)^2\,dV = \int_M |\Delta_g f|\,dV$. -/
theorem integral_radicalLaplaceBeltrami_sq_eq (f : M → ℝ) :
    ∫ x, radicalLaplaceBeltrami I f x ^ 2 ∂TauCeti.riemannianVolume I M =
      ∫ x, |TauCeti.Manifold.laplaceBeltrami I f x| ∂TauCeti.riemannianVolume I M := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact radicalLaplaceBeltrami_sq I f x

/-- Cauchy–Schwarz bound for the 2-radical operator: for compactly supported $h \in C^0(M)$ and
$f \in C^2(M)$,
$(\int_M |h|\,\mathfrak{D}f\,dV)^2 \le (\int_M h^2\,dV)(\int_M |\Delta_g f|\,dV)$ when
$|\Delta_g f|$ is integrable. -/
theorem sq_integral_abs_mul_radicalLaplaceBeltrami_le {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hlap_int : Integrable (fun x ↦ |TauCeti.Manifold.laplaceBeltrami I f x|)
      (TauCeti.riemannianVolume I M)) :
    (∫ x, |h x| * radicalLaplaceBeltrami I f x ∂TauCeti.riemannianVolume I M) ^ 2 ≤
      (∫ x, h x ^ 2 ∂TauCeti.riemannianVolume I M) *
        ∫ x, |TauCeti.Manifold.laplaceBeltrami I f x| ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  have hh2 : Integrable (fun x ↦ |h x| ^ 2) μ := by
    have heq : (fun x ↦ |h x| ^ 2) = fun x ↦ h x ^ 2 := by ext x; exact sq_abs (h x)
    rw [heq]
    have hcs_sq : HasCompactSupport (fun x ↦ h x ^ 2) := by
      have hmul_eq : (fun x ↦ h x ^ 2) = h * h := by ext x; exact sq (h x)
      rw [hmul_eq]
      exact hhc.mul_right
    exact (hh.pow 2).integrable_of_hasCompactSupport hcs_sq
  have hf2 : Integrable (fun x ↦ radicalLaplaceBeltrami I f x ^ 2) μ := by
    simpa only [radicalLaplaceBeltrami_sq] using hlap_int
  have hprod : Integrable (fun x ↦ |h x| * radicalLaplaceBeltrami I f x) μ :=
    ((continuous_abs.comp hh).mul (continuous_radicalLaplaceBeltrami I hf))
      |>.integrable_of_hasCompactSupport (hhc.abs.mul_right)
  have hcs := sq_l2Inner_le_mul_l2EnergySq μ hh2 hf2 hprod
  simpa only [l2Inner_def, l2EnergySq_def, sq_abs, radicalLaplaceBeltrami_sq] using hcs

end GenuineSquareIdentity

section GenuineNonlinearBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Genuine nonlinear Green-type gradient bound: for compactly supported $h \in C^1(M)$ and
$f \in C^2(M)$ on a boundaryless Riemannian manifold $(M, g)$,
$|\int_M \langle\nabla h, \nabla f\rangle\,dV| \le \int_M |h|\,(\mathfrak{D}f)^2\,dV$. -/
theorem abs_integral_inner_mgradient_le_integral_mul_radical_sq {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 1 h) (hhc : HasCompactSupport h) :
    |∫ x, inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x)
        ∂TauCeti.riemannianVolume I M| ≤
      ∫ x, |h x| * radicalLaplaceBeltrami I f x ^ 2 ∂TauCeti.riemannianVolume I M := by
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami hh hhc hf
  have heq : ∫ x, inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x)
      ∂TauCeti.riemannianVolume I M =
      -∫ x, h x * TauCeti.Manifold.laplaceBeltrami I f x ∂TauCeti.riemannianVolume I M := by
    linarith
  rw [heq, abs_neg]
  calc
    |∫ x, h x * TauCeti.Manifold.laplaceBeltrami I f x ∂TauCeti.riemannianVolume I M|
        ≤ ∫ x, |h x * TauCeti.Manifold.laplaceBeltrami I f x| ∂TauCeti.riemannianVolume I M :=
      abs_integral_le_integral_abs
    _ = ∫ x, |h x| * radicalLaplaceBeltrami I f x ^ 2 ∂TauCeti.riemannianVolume I M := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [abs_mul, radicalLaplaceBeltrami_sq]

/-- **Harmonic gradient vanishing on boundaryless Riemannian manifolds**: if $f \in C_c^2(M)$
satisfies $\mathfrak{D}f(x) = 0$ everywhere on $(M, g)$, then $\mathrm{grad}\,f = 0$ everywhere. -/
theorem mgradient_eq_zero_of_compactSupport_radicalLaplaceBeltrami_eq_zero {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hfc : HasCompactSupport f)
    (hrad : ∀ x : M, radicalLaplaceBeltrami I f x = 0) :
    ∀ x : M, TauCeti.Manifold.mgradient I f x = 0 := by
  have _ : (TauCeti.riemannianVolume I M).IsOpenPosMeasure :=
    isOpenPosMeasure_riemannianVolume I
  have hlap (x : M) : TauCeti.Manifold.laplaceBeltrami I f x = 0 :=
    (radicalLaplaceBeltrami_eq_zero_iff I).mp (hrad x)
  have henergy := TauCeti.Manifold.integral_mul_laplaceBeltrami
    (hf.of_le (by norm_num)) hfc hf
  simp only [hlap, mul_zero, integral_zero, real_inner_self_eq_norm_sq] at henergy
  have henergy0 : ∫ x, ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 ∂TauCeti.riemannianVolume I M = 0 :=
    by linarith
  have hcont : Continuous (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) :=
    TauCeti.Manifold.continuous_norm_sq_mgradient (hf.of_le (by norm_num))
  have hint : Integrable (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2)
      (TauCeti.riemannianVolume I M) := by
    have hcs_gn : HasCompactSupport (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) := by
      have heq : (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) =
          fun x : M ↦ inner ℝ (TauCeti.Manifold.mgradient I f x)
            (TauCeti.Manifold.mgradient I f x) := by
        ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact hfc.inner_mgradient _
    exact hcont.integrable_of_hasCompactSupport hcs_gn
  have hz := eq_zero_of_integral_eq_zero_of_nonneg hcont (fun x ↦ sq_nonneg _)
    hint henergy0
  exact fun x ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hz x))

/-- Concrete non-vacuity witness for `abs_integral_inner_mgradient_le_integral_mul_radical_sq` on
`EuclideanSpace ℝ (Fin (n + 1))` with strictly positive right-hand side. -/
theorem exists_nonlinear_green_bound_witness (n : ℕ) :
    ∃ f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) 2 f ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) 1 h ∧
      HasCompactSupport h ∧
      0 < ∫ x, |h x| * radicalLaplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f x ^ 2
        ∂TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1))) := by
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let I := (𝓘(ℝ, F) : ModelWithCorners ℝ F F)
  let μ := TauCeti.riemannianVolume I F
  have _ : μ.IsOpenPosMeasure := isOpenPosMeasure_riemannianVolume (M := F) I
  let b : ContDiffBump (0 : F) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : F → ℝ := fun y ↦ ‖y‖ ^ 2
  let h : F → ℝ := b
  have hf_md : ContMDiff I 𝓘(ℝ) 2 f := contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
  have hh_cd : ContDiff ℝ 1 h := b.contDiff (n := (1 : ℕ))
  have hh_md : ContMDiff I 𝓘(ℝ) 1 h := contMDiff_iff_contDiff.mpr hh_cd
  have hhc : HasCompactSupport h := b.hasCompactSupport
  refine ⟨f, h, hf_md, hh_md, hhc, ?_⟩
  let g : F → ℝ := fun x ↦ |h x| * radicalLaplaceBeltrami I f x ^ 2
  have hg_cont : Continuous g :=
    (continuous_abs.comp hh_cd.continuous).mul ((continuous_radicalLaplaceBeltrami I hf_md).pow 2)
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (hhc.abs.mul_right)
  by_contra hnot
  push Not at hnot
  have hg_nonneg (x : F) : 0 ≤ g x := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hint_nonneg : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg_nonneg
  have hint0 : ∫ x, g x ∂μ = 0 := le_antisymm hnot hint_nonneg
  have hz0 := eq_zero_of_integral_eq_zero_of_nonneg hg_cont hg_nonneg hg_int hint0 0
  have hb0 : h 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hrad0 : radicalLaplaceBeltrami I f 0 ^ 2 = 2 * ((n + 1 : ℕ) : ℝ) := by
    rw [radicalLaplaceBeltrami_sq, TauCeti.Manifold.laplaceBeltrami_norm_sq 0,
      finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]
  dsimp [g] at hz0
  rw [hb0, abs_one, one_mul, hrad0] at hz0
  have hpos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

end GenuineNonlinearBounds

end Papers.arxiv_2303_11605
