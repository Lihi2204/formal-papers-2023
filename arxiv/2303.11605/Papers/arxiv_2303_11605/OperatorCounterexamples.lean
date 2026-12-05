module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11605.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Audit of Section 3 Operator Claims and Sharp Regularity Repairs

In Section 3 (`main.tex:261–269`), immediately after defining the 2-radical Laplace operator
$\mathfrak{D} f = \sqrt{|\mathrm{div}(\mathrm{grad}\,f)|}$, `arXiv:2303.11605v1` asserts five
structural properties for $C^k$ functions ($k \ge 2$):

1. **Global $C^{k-2}$ regularity (`main.tex:261`)**: $f \in C^k \implies \mathfrak{D}f \in C^{k-2}$.
2. **Additivity (`main.tex:264`)**: $\mathfrak{D}(f + h) = \mathfrak{D}f + \mathfrak{D}h$.
3. **Divergence–gradient identity (`main.tex:265`)**:
   $\mathrm{div}(h\,\mathrm{grad}\,f) = h(\mathfrak{D}f)
   + \langle \mathrm{grad}\,h, \mathrm{grad}\,f\rangle$.
4. **Second-order product rule (`main.tex:266`)**:
   $\mathfrak{D}(fh) = h(\mathfrak{D}f)
   + 2\langle \mathrm{grad}\,f, \mathrm{grad}\,h\rangle + f(\mathfrak{D}h)$.
5. **Linearity (`main.tex:269`)**: $\mathfrak{D}$ is a linear operator on admissible
   $C^2$ functions.

This module states each literal claim as an explicit `: Prop` predicate on the shared canonical
carriers from `Defs.lean`, proves unconditional `¬ ...` disproofs on $\mathbb{R}$, on
`EuclideanSpace ℝ (Fin (n + 1))` for every dimension $n + 1 \ge 1$, and on general Riemannian
manifolds admitting a point of non-vanishing Laplacian, proves that `radicalLaplacian` is also
not formally self-adjoint in the sense of Definition 1.1 (`main.tex:150–155`) and differs from the
nonlocal spectral square root of Section 2 (`main.tex:204`), and establishes the **sharp valid
counterparts**:

* **Sharp local $C^{k-2}$ regularity away from the harmonic locus**: on a smooth Riemannian
  manifold $(M, g)$, if $f$ is $C^{k+2}$ at $x$ and $\Delta_g f(x) \neq 0$, then
  $\mathfrak{D}f$ is $C^k$ at $x$ (`contMDiffAt_radicalLaplaceBeltrami_of_ne_zero`).
* **Exact divergence–gradient characterization**:
  $\mathrm{div}(h\,\mathrm{grad}\,f)(x) = h(x)\mathfrak{D}f(x)
  + \langle\nabla h(x),\nabla f(x)\rangle$
  holds if and only if $h(x) = 0$, $\Delta_g f(x) = 0$, or $\Delta_g f(x) = 1$
  (`divergence_smul_mgradient_eq_radical_iff`).

## Main declarations

* `Papers.arxiv_2303_11605.ClaimedRadicalCkMinusTwoRegularity1D`,
  `Papers.arxiv_2303_11605.not_claimedRadicalCkMinusTwoRegularity1D_one`
* `Papers.arxiv_2303_11605.ClaimedRadicalCkMinusTwoRegularity`,
  `Papers.arxiv_2303_11605.not_claimedRadicalCkMinusTwoRegularity_euclidean_one`
* `Papers.arxiv_2303_11605.contMDiffAt_radicalLaplaceBeltrami_of_ne_zero`,
  `Papers.arxiv_2303_11605.contDiffAt_radicalLaplacian_of_ne_zero`
* `Papers.arxiv_2303_11605.ClaimedRadicalAdditivity`,
  `Papers.arxiv_2303_11605.not_claimedRadicalAdditivity_of_exists_laplaceBeltrami_ne_zero`
* `Papers.arxiv_2303_11605.ClaimedRadicalDivGradIdentity`,
  `Papers.arxiv_2303_11605.divergence_smul_mgradient_eq_radical_iff`,
  `Papers.arxiv_2303_11605.not_claimedRadicalDivGradIdentity_of_exists_laplaceBeltrami_ne_zero`
* `Papers.arxiv_2303_11605.ClaimedRadicalProductRule`,
  `Papers.arxiv_2303_11605.not_claimedRadicalProductRule_of_exists_laplaceBeltrami_ne_zero`
* `Papers.arxiv_2303_11605.ClaimedRadicalLinearity`,
  `Papers.arxiv_2303_11605.not_claimedRadicalLinearity_of_exists_laplaceBeltrami_ne_zero`
* `Papers.arxiv_2303_11605.not_isFormallySelfAdjointOn_radicalLaplacian_Ioo`

## Source correspondence

* `main.tex:150–155` — `not_isFormallySelfAdjointOn_radicalLaplacian_Ioo`
* `main.tex:204` vs `main.tex:258` — `modalSqrtOp_sin_ne_radicalLaplacian1D_sin`
* `main.tex:261` — `ClaimedRadicalCkMinusTwoRegularity1D`,
  `ClaimedRadicalCkMinusTwoRegularity`, `contMDiffAt_radicalLaplaceBeltrami_of_ne_zero`
* `main.tex:264–269` — `ClaimedRadicalAdditivity`, `ClaimedRadicalDivGradIdentity`,
  `ClaimedRadicalProductRule`, `ClaimedRadicalLinearity`

## Formalization Notes

All five pointwise claims in `main.tex:261–269` fail for general smooth functions because
$t \mapsto \sqrt{|t|}$ is not $C^1$ at $t = 0$, is $\tfrac{1}{2}$-homogeneous rather than
$1$-homogeneous, and is strictly subadditive whenever both summands are nonzero.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open Bundle FiberBundle InnerProductSpace MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Laplacian Manifold Topology

/-! ### 1. Regularity audit (`main.tex:261`): cubic counterexample and sharp local repair -/

/-- The literal one-dimensional $C^{k+2} \to C^k$ regularity claim (`main.tex:261`), stated at
derivative loss $2$ (`f ∈ C^{k+2} ⟹ Df ∈ C^k`). -/
def ClaimedRadicalCkMinusTwoRegularity1D (k : ℕ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ (k + 2 : ℕ) f → ContDiff ℝ (k : ℕ) (radicalLaplacian1D f)

/-- The literal Euclidean $C^{k+2} \to C^k$ regularity claim (`main.tex:261`) on a
finite-dimensional real inner-product space `F`. -/
def ClaimedRadicalCkMinusTwoRegularity (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (k : ℕ) : Prop :=
  ∀ f : F → ℝ, ContDiff ℝ (k + 2 : ℕ) f → ContDiff ℝ (k : ℕ) (radicalLaplacian f)

/-- Smooth cubic witness $f(x) = x^3$ whose Laplacian $6x$ vanishes to first order at $0$. -/
def cubicWitness (x : ℝ) : ℝ :=
  x ^ 3

/-- The cubic witness $f(x) = x^3$ is $C^n$ on $\mathbb{R}$ for every smoothness order $n$. -/
theorem contDiff_cubicWitness {n : ℕ∞ω} : ContDiff ℝ n cubicWitness :=
  contDiff_id.pow 3

/-- Exact second derivative of `cubicWitness`: $f''(x) = 6x$. -/
theorem iteratedDeriv_two_cubicWitness (x : ℝ) :
    iteratedDeriv 2 cubicWitness x = 6 * x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv cubicWitness = fun y : ℝ ↦ 3 * y ^ 2 := by
    ext y
    have h : HasDerivAt cubicWitness (3 * y ^ (3 - 1)) y := hasDerivAt_pow 3 y
    exact h.deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (3 * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul 3
  rw [hd2.deriv]
  ring

/-- Explicit formula $\mathfrak{D}(x^3) = \sqrt{6|x|}$ on $\mathbb{R}$. -/
theorem radicalLaplacian1D_cubicWitness (x : ℝ) :
    radicalLaplacian1D cubicWitness x = Real.sqrt (6 * |x|) := by
  rw [radicalLaplacian1D_def, iteratedDeriv_two_cubicWitness, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]

/-- The function $x \mapsto \mathfrak{D}(x^3)(x) = \sqrt{6|x|}$ is not differentiable at $x = 0$:
squaring a hypothetical derivative at $0$ would force $|x|$ to have derivative $0$ at $0$, whereas
its right-hand derivative on $[0, \infty)$ equals $1$. -/
theorem not_differentiableAt_radicalLaplacian1D_cubicWitness_zero :
    ¬ DifferentiableAt ℝ (radicalLaplacian1D cubicWitness) 0 := by
  intro hd
  let g : ℝ → ℝ := radicalLaplacian1D cubicWitness
  have hg0 : g 0 = 0 := by
    simp [g, radicalLaplacian1D_cubicWitness]
  have hsq_eq : g ^ 2 = fun x : ℝ ↦ 6 * |x| := by
    ext x
    simp only [Pi.pow_apply, g, radicalLaplacian1D_cubicWitness]
    exact Real.sq_sqrt (by positivity)
  have hsq_deriv : HasDerivAt (g ^ 2) (2 * g 0 ^ (2 - 1) * deriv g 0) 0 := hd.hasDerivAt.pow 2
  rw [hsq_eq, hg0] at hsq_deriv
  have hzero : (2 : ℝ) * 0 ^ (2 - 1) * deriv g 0 = 0 := by ring
  rw [hzero] at hsq_deriv
  have habs_deriv : HasDerivAt (fun x : ℝ ↦ |x|) 0 0 := by
    have hmul := hsq_deriv.const_mul (6⁻¹ : ℝ)
    have hfun : (fun x : ℝ ↦ (6⁻¹ : ℝ) * (6 * |x|)) = fun x : ℝ ↦ |x| := by
      ext x
      ring
    simpa [hfun] using hmul
  have hw0 : HasDerivWithinAt (fun x : ℝ ↦ |x|) 0 (Ici (0 : ℝ)) 0 :=
    habs_deriv.hasDerivWithinAt
  have hw1 : HasDerivWithinAt (fun x : ℝ ↦ |x|) 1 (Ici (0 : ℝ)) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici (0 : ℝ))).congr
      (fun x (hx : x ∈ Ici (0 : ℝ)) ↦ abs_of_nonneg hx) (by simp)
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
    uniqueDiffOn_Ici 0 0 (by simp : (0 : ℝ) ∈ Ici 0)
  have heq0 := hw0.derivWithin hu
  have heq1 := hw1.derivWithin hu
  linarith

/-- Unconditional disproof of `ClaimedRadicalCkMinusTwoRegularity1D 1` (`main.tex:261` for $k = 3$
on $\mathbb{R}$): $f(x) = x^3$ is $C^3$, yet $\mathfrak{D}f$ is not $C^1$. -/
theorem not_claimedRadicalCkMinusTwoRegularity1D_one :
    ¬ ClaimedRadicalCkMinusTwoRegularity1D 1 := by
  intro hclaim
  have hc1 : ContDiff ℝ (1 : ℕ) (radicalLaplacian1D cubicWitness) :=
    hclaim cubicWitness contDiff_cubicWitness
  exact not_differentiableAt_radicalLaplacian1D_cubicWitness_zero
    (hc1.differentiable (by norm_num) 0)

/-- Coordinate-cubic witness $f(y) = (y_0)^3$ on `EuclideanSpace ℝ (Fin (n + 1))`. -/
def euclideanCubicWitness (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (y 0) ^ 3

/-- Along the first coordinate axis $t \mapsto t e_0$ in `EuclideanSpace ℝ (Fin (n + 1))`, the
Euclidean 2-radical Laplacian of `euclideanCubicWitness n` equals $\sqrt{6|t|}$. -/
theorem radicalLaplacian_euclideanCubicWitness_axis (n : ℕ) (t : ℝ) :
    radicalLaplacian (euclideanCubicWitness n)
        (t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      radicalLaplacian1D cubicWitness t := by
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let x : F := t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let proj0 : F →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  have hcomp : euclideanCubicWitness n = cubicWitness ∘ proj0 := by
    ext y
    rfl
  have hiter : iteratedFDeriv ℝ 2 (euclideanCubicWitness n) x =
      (iteratedFDeriv ℝ 2 cubicWitness (proj0 x)).compContinuousLinearMap fun _ ↦ proj0 := by
    rw [hcomp]
    exact proj0.iteratedFDeriv_comp_right (contDiff_cubicWitness (n := ∞)) x (by simp)
  have hlap : Δ (euclideanCubicWitness n) x = 6 * t := by
    have hbasis := congr_fun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (euclideanCubicWitness n) b) x
    rw [hbasis, Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [hiter]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hproj (v : F) : proj0 v = v 0 := rfl
      have hp0 : proj0 x = t := by
        rw [hproj]
        simp [x]
      have hb0 : proj0 (b 0) = 1 := by
        rw [EuclideanSpace.basisFun_apply, hproj]
        simp
      have hvec : (fun i : Fin 2 ↦ proj0 (![b 0, b 0] i)) = ![1, 1] := by
        ext i
        fin_cases i <;> simp [hb0]
      rw [hp0, hvec, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
      have hprod : (∏ i : Fin 2, (![ (1 : ℝ), 1 ] i)) = 1 := by simp [Fin.prod_univ_two]
      rw [hprod, one_smul, iteratedDeriv_two_cubicWitness]
    · intro i _ hi0
      rw [hiter]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hproj (v : F) : proj0 v = v 0 := rfl
      have hbi : proj0 (b i) = 0 := by
        rw [EuclideanSpace.basisFun_apply, hproj]
        simp [hi0]
      have hvec : (fun j : Fin 2 ↦ proj0 (![b i, b i] j)) = ![0, 0] := by
        ext j
        fin_cases j <;> simp [hbi]
      rw [hvec, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
      simp [Fin.prod_univ_two]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  rw [radicalLaplacian_def, hlap, radicalLaplacian1D_cubicWitness, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]

/-- Unconditional disproof of `ClaimedRadicalCkMinusTwoRegularity` on
`EuclideanSpace ℝ (Fin (n + 1))` for every dimension $n + 1 \ge 1$ (`main.tex:261`). -/
theorem not_claimedRadicalCkMinusTwoRegularity_euclidean_one (n : ℕ) :
    ¬ ClaimedRadicalCkMinusTwoRegularity (EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  intro hclaim
  let proj0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin (n + 1))
  have hf_smooth : ContDiff ℝ (1 + 2 : ℕ) (euclideanCubicWitness n) :=
    contDiff_cubicWitness.comp proj0.contDiff
  have hc1 : ContDiff ℝ (1 : ℕ) (radicalLaplacian (euclideanCubicWitness n)) :=
    hclaim (euclideanCubicWitness n) hf_smooth
  let axis : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun t ↦ t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have haxis : ContDiff ℝ (1 : ℕ) axis := contDiff_id.smul contDiff_const
  have hcomp : ContDiff ℝ (1 : ℕ) (radicalLaplacian (euclideanCubicWitness n) ∘ axis) :=
    hc1.comp haxis
  have heq : (radicalLaplacian (euclideanCubicWitness n) ∘ axis) =
      radicalLaplacian1D cubicWitness := by
    ext t
    exact radicalLaplacian_euclideanCubicWitness_axis n t
  rw [heq] at hcomp
  exact not_differentiableAt_radicalLaplacian1D_cubicWitness_zero
    (hcomp.differentiable (by norm_num) 0)

/-- **Sharp local regularity repair on smooth Riemannian manifolds**: if $f$ is $C^{k+2}$ on a
smooth Riemannian manifold $(M, g)$ and $\Delta_g f(x) \neq 0$, then $\mathfrak{D}f$ is $C^k$ in a
neighborhood of $x$ (`ContMDiffAt I 𝓘(ℝ) k (radicalLaplaceBeltrami I f) x`). -/
theorem contMDiffAt_radicalLaplaceBeltrami_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {f : M → ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ) (k + 2 : ℕ∞ω) f)
    (hne : TauCeti.Manifold.laplaceBeltrami I f x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω) (radicalLaplaceBeltrami I f) x := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hlap_ck : ContMDiff I 𝓘(ℝ) (k : ℕ∞ω) (TauCeti.Manifold.laplaceBeltrami I f) :=
    TauCeti.Manifold.contMDiff_laplaceBeltrami (m := ∞) (k := ∞) (by simp) (by simp) hf
  have hlap_cont : Continuous (TauCeti.Manifold.laplaceBeltrami I f) := hlap_ck.continuous
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hnhds : ∀ᶠ y in 𝓝 x, TauCeti.Manifold.laplaceBeltrami I f y < 0 :=
      (isOpen_lt hlap_cont continuous_const).mem_nhds hneg
    have hev : radicalLaplaceBeltrami I f =ᶠ[𝓝 x]
        fun y ↦ Real.sqrt (-TauCeti.Manifold.laplaceBeltrami I f y) := by
      filter_upwards [hnhds] with y hy
      rw [radicalLaplaceBeltrami_def, abs_of_neg hy]
    have hneg_ne : -TauCeti.Manifold.laplaceBeltrami I f x ≠ 0 := by linarith
    have hsqrt : ContDiffAt ℝ (k : ℕ) Real.sqrt (-TauCeti.Manifold.laplaceBeltrami I f x) :=
      Real.contDiffAt_sqrt hneg_ne
    have hcomp : ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω)
        (fun y ↦ Real.sqrt (-TauCeti.Manifold.laplaceBeltrami I f y)) x :=
      hsqrt.contMDiffAt.comp x (hlap_ck.neg.contMDiffAt (x := x))
    exact hcomp.congr_of_eventuallyEq hev
  · have hnhds : ∀ᶠ y in 𝓝 x, 0 < TauCeti.Manifold.laplaceBeltrami I f y :=
      (isOpen_lt continuous_const hlap_cont).mem_nhds hpos
    have hev : radicalLaplaceBeltrami I f =ᶠ[𝓝 x]
        fun y ↦ Real.sqrt (TauCeti.Manifold.laplaceBeltrami I f y) := by
      filter_upwards [hnhds] with y hy
      rw [radicalLaplaceBeltrami_def, abs_of_pos hy]
    have hpos_ne : TauCeti.Manifold.laplaceBeltrami I f x ≠ 0 := ne_of_gt hpos
    have hsqrt : ContDiffAt ℝ (k : ℕ) Real.sqrt (TauCeti.Manifold.laplaceBeltrami I f x) :=
      Real.contDiffAt_sqrt hpos_ne
    have hcomp : ContMDiffAt I 𝓘(ℝ) (k : ℕ∞ω)
        (fun y ↦ Real.sqrt (TauCeti.Manifold.laplaceBeltrami I f y)) x :=
      hsqrt.contMDiffAt.comp x (hlap_ck.contMDiffAt (x := x))
    exact hcomp.congr_of_eventuallyEq hev

/-- Euclidean specialization of the sharp local $C^{k-2}$ regularity repair: if
`ContDiff ℝ (k + 2) f` and `Δ f x ≠ 0`, then `ContDiffAt ℝ k (radicalLaplacian f) x`. -/
theorem contDiffAt_radicalLaplacian_of_ne_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {f : F → ℝ} {x : F}
    (hf : ContDiff ℝ (k + 2 : ℕ) f) (hne : Δ f x ≠ 0) :
    ContDiffAt ℝ (k : ℕ) (radicalLaplacian f) x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast Nat.le_add_left 2 k)
  have hlap_eq : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, F) f x = Δ f x :=
    TauCeti.Manifold.laplaceBeltrami_eq_laplacian hf2 x
  have hmd : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) (k + 2 : ℕ∞ω) f := contMDiff_iff_contDiff.mpr hf
  have hrad_md := contMDiffAt_radicalLaplaceBeltrami_of_ne_zero 𝓘(ℝ, F) hmd
    (hlap_eq.symm ▸ hne)
  have hrad_cd : ContDiffAt ℝ (k : ℕ) (radicalLaplaceBeltrami 𝓘(ℝ, F) f) x :=
    contMDiffAt_iff_contDiffAt.mp hrad_md
  exact hrad_cd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (radicalLaplaceBeltrami_modelSpace_eq hf2 y).symm)

/-- Concrete non-vacuity witness for `contDiffAt_radicalLaplacian_of_ne_zero` on
`EuclideanSpace ℝ (Fin (n + 1))` using $y \mapsto \|y\|^2$ at $y = 0$. -/
theorem exists_nonharmonic_local_regularity_witness (n k : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ (k + 2 : ℕ) f ∧
      Δ f 0 ≠ 0 ∧
      ContDiffAt ℝ (k : ℕ) (radicalLaplacian f) 0 := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hf : ContDiff ℝ (k + 2 : ℕ) f := contDiff_norm_sq ℝ
  have hne : Δ f 0 ≠ 0 := by
    have h2 : ContDiff ℝ 2 f := contDiff_norm_sq ℝ
    rw [← TauCeti.Manifold.laplaceBeltrami_eq_laplacian h2 0,
      TauCeti.Manifold.laplaceBeltrami_norm_sq 0, finrank_euclideanSpace_fin]
    positivity
  exact ⟨f, hf, hne, contDiffAt_radicalLaplacian_of_ne_zero hf hne⟩

/-! ### 2. Additivity, divergence–gradient, product rule, and linearity (`main.tex:264–269`) -/

section ManifoldClaims

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- The literal additivity claim $\mathfrak{D}(f + h) = \mathfrak{D}f + \mathfrak{D}h$
(`main.tex:264`). -/
def ClaimedRadicalAdditivity (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ f h : M → ℝ, ContMDiff I 𝓘(ℝ) 2 f → ContMDiff I 𝓘(ℝ) 2 h →
    ∀ x : M, radicalLaplaceBeltrami I (f + h) x =
      radicalLaplaceBeltrami I f x + radicalLaplaceBeltrami I h x

/-- The literal divergence–gradient identity
$\mathrm{div}(h\,\mathrm{grad}\,f) = h(\mathfrak{D}f)
+ \langle\mathrm{grad}\,h, \mathrm{grad}\,f\rangle$ (`main.tex:265`). -/
def ClaimedRadicalDivGradIdentity (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ f h : M → ℝ, ContMDiff I 𝓘(ℝ) 2 f → ContMDiff I 𝓘(ℝ) 1 h →
    ∀ x : M, TauCeti.Manifold.divergence I
        (fun y ↦ h y • TauCeti.Manifold.mgradient I f y) x =
      h x * radicalLaplaceBeltrami I f x +
        inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x)

/-- The literal second-order product rule
$\mathfrak{D}(fh) = h(\mathfrak{D}f) + 2\langle\mathrm{grad}\,f, \mathrm{grad}\,h\rangle
+ f(\mathfrak{D}h)$ (`main.tex:266`). -/
def ClaimedRadicalProductRule (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ f h : M → ℝ, ContMDiff I 𝓘(ℝ) 2 f → ContMDiff I 𝓘(ℝ) 2 h →
    ∀ x : M, radicalLaplaceBeltrami I (f * h) x =
      h x * radicalLaplaceBeltrami I f x +
        2 * inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x) +
        f x * radicalLaplaceBeltrami I h x

/-- The literal linearity claim $\mathfrak{D}(cf + h) = c\,\mathfrak{D}f + \mathfrak{D}h$ on $C^2$
functions (`main.tex:269`). -/
def ClaimedRadicalLinearity (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ (c : ℝ) (f h : M → ℝ), ContMDiff I 𝓘(ℝ) 2 f → ContMDiff I 𝓘(ℝ) 2 h →
    ∀ x : M, radicalLaplaceBeltrami I (c • f + h) x =
      c * radicalLaplaceBeltrami I f x + radicalLaplaceBeltrami I h x

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Genuine divergence–gradient identity** on a Riemannian manifold $(M, g)$: for $f \in C^2(M)$
and $h \in C^1(M)$,
$\mathrm{div}(h\,\mathrm{grad}\,f) = h\,\Delta_g f + \langle\nabla h, \nabla f\rangle$
(with $\Delta_g f$, not $\mathfrak{D}f$). -/
theorem divergence_smul_mgradient_eq {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 1 h) (x : M) :
    TauCeti.Manifold.divergence I (fun y ↦ h y • TauCeti.Manifold.mgradient I f y) x =
      h x * TauCeti.Manifold.laplaceBeltrami I f x +
        inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x) := by
  have hgrad_diff : MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, TauCeti.Manifold.mgradient I f y⟩ : TangentBundle I M)) x :=
    TauCeti.Manifold.mdifferentiable_mgradient hf x
  have hh_diff : MDifferentiableAt I 𝓘(ℝ) h x := (hh x).mdifferentiableAt one_ne_zero
  change TauCeti.Manifold.divergence I (h • TauCeti.Manifold.mgradient I f) x = _
  rw [TauCeti.Manifold.divergence_smul_function I h (TauCeti.Manifold.mgradient I f) x
    hh_diff hgrad_diff, ← TauCeti.Manifold.laplaceBeltrami_def,
    ← TauCeti.Manifold.inner_mgradient]

/-- **Sharp characterization of `main.tex:265`**: for $f \in C^2(M)$ and $h \in C^1(M)$, the
claimed radical divergence–gradient identity holds at $x \in M$ if and only if
$h(x) = 0 \vee \Delta_g f(x) = 0 \vee \Delta_g f(x) = 1$. -/
theorem divergence_smul_mgradient_eq_radical_iff {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 1 h) (x : M) :
    TauCeti.Manifold.divergence I (fun y ↦ h y • TauCeti.Manifold.mgradient I f y) x =
        h x * radicalLaplaceBeltrami I f x +
          inner ℝ (TauCeti.Manifold.mgradient I h x) (TauCeti.Manifold.mgradient I f x) ↔
      h x = 0 ∨ TauCeti.Manifold.laplaceBeltrami I f x = 0 ∨
        TauCeti.Manifold.laplaceBeltrami I f x = 1 := by
  rw [divergence_smul_mgradient_eq I hf hh x, radicalLaplaceBeltrami_def]
  constructor
  · intro heq
    have hmul : h x * (TauCeti.Manifold.laplaceBeltrami I f x -
        Real.sqrt |TauCeti.Manifold.laplaceBeltrami I f x|) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hh0 | hdiff
    · exact Or.inl hh0
    · exact Or.inr ((eq_sqrt_abs_iff _).mp (sub_eq_zero.mp hdiff))
  · rintro (hh0 | h0 | h1)
    · simp [hh0]
    · simp [h0]
    · simp [h1]

/-- On any Riemannian manifold $(M, g)$ admitting a $C^2$ function $f$ and point $x_0$ with
$\Delta_g f(x_0) \neq 0$, `ClaimedRadicalAdditivity` (`main.tex:264`) fails unconditionally. -/
theorem not_claimedRadicalAdditivity_of_exists_laplaceBeltrami_ne_zero
    (hex : ∃ (f : M → ℝ) (x₀ : M),
      ContMDiff I 𝓘(ℝ) 2 f ∧ TauCeti.Manifold.laplaceBeltrami I f x₀ ≠ 0) :
    ¬ ClaimedRadicalAdditivity I M := by
  intro hadd
  rcases hex with ⟨f, x₀, hf, hne⟩
  have heq := (radicalLaplaceBeltrami_add_eq_add_iff I hf hf x₀).mp (hadd f f hf hf x₀)
  rcases heq with h0 | h0 <;> exact hne h0

/-- On any Riemannian manifold $(M, g)$ admitting a $C^2$ function $f$ and point $x_0$ with
$\Delta_g f(x_0) \neq 0$, `ClaimedRadicalDivGradIdentity` (`main.tex:265`) fails unconditionally. -/
theorem not_claimedRadicalDivGradIdentity_of_exists_laplaceBeltrami_ne_zero
    (hex : ∃ (f : M → ℝ) (x₀ : M),
      ContMDiff I 𝓘(ℝ) 2 f ∧ TauCeti.Manifold.laplaceBeltrami I f x₀ ≠ 0) :
    ¬ ClaimedRadicalDivGradIdentity I M := by
  intro hdiv
  rcases hex with ⟨f, x₀, hf, hne⟩
  let c : ℝ := 2 * (TauCeti.Manifold.laplaceBeltrami I f x₀)⁻¹
  have hcf : ContMDiff I 𝓘(ℝ) 2 (c • f) :=
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hf
  have h1 : ContMDiff I 𝓘(ℝ) 1 (fun _ : M ↦ (1 : ℝ)) := contMDiff_const
  have hlap2 : TauCeti.Manifold.laplaceBeltrami I (c • f) x₀ = 2 := by
    rw [TauCeti.Manifold.laplaceBeltrami_smul I c hf x₀]
    dsimp [c]
    field_simp [hne]
  have hiff := (divergence_smul_mgradient_eq_radical_iff I hcf h1 x₀).mp
    (hdiv (c • f) (fun _ ↦ 1) hcf h1 x₀)
  rw [hlap2] at hiff
  rcases hiff with h | h | h <;> norm_num at h

/-- On any Riemannian manifold $(M, g)$ admitting a $C^2$ function $f$ and point $x_0$ with
$\Delta_g f(x_0) \neq 0$, `ClaimedRadicalProductRule` (`main.tex:266`) fails unconditionally:
testing with the constant function $h \equiv 4$ gives $\mathfrak{D}(4f)(x_0) = 2\mathfrak{D}f(x_0)$
on the left-hand side versus $4\mathfrak{D}f(x_0)$ on the right-hand side. -/
theorem not_claimedRadicalProductRule_of_exists_laplaceBeltrami_ne_zero
    (hex : ∃ (f : M → ℝ) (x₀ : M),
      ContMDiff I 𝓘(ℝ) 2 f ∧ TauCeti.Manifold.laplaceBeltrami I f x₀ ≠ 0) :
    ¬ ClaimedRadicalProductRule I M := by
  intro hprod
  rcases hex with ⟨f, x₀, hf, hne⟩
  let h : M → ℝ := fun _ ↦ 4
  have hh : ContMDiff I 𝓘(ℝ) 2 h := contMDiff_const
  have hspec := hprod f h hf hh x₀
  have hmul : f * h = (4 : ℝ) • f := by
    ext y
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h]
    ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hmul, radicalLaplaceBeltrami_smul I 4 hf x₀,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at hspec
  have hgrad_h : TauCeti.Manifold.mgradient I h x₀ = 0 := by
    change (TauCeti.Manifold.mgradient I fun _ : M ↦ (4 : ℝ)) x₀ = 0
    rw [TauCeti.Manifold.mgradient_const]
    rfl
  have hrad_h : radicalLaplaceBeltrami I h x₀ = 0 := radicalLaplaceBeltrami_const I 4 x₀
  rw [hgrad_h, hrad_h, inner_zero_right, mul_zero, mul_zero, add_zero, add_zero] at hspec
  have hrad_zero : radicalLaplaceBeltrami I f x₀ = 0 := by
    dsimp [h] at hspec
    linarith
  exact hne ((radicalLaplaceBeltrami_eq_zero_iff I).mp hrad_zero)

/-- On any Riemannian manifold $(M, g)$ admitting a $C^2$ function $f$ and point $x_0$ with
$\Delta_g f(x_0) \neq 0$, `ClaimedRadicalLinearity` (`main.tex:269`) fails unconditionally. -/
theorem not_claimedRadicalLinearity_of_exists_laplaceBeltrami_ne_zero
    (hex : ∃ (f : M → ℝ) (x₀ : M),
      ContMDiff I 𝓘(ℝ) 2 f ∧ TauCeti.Manifold.laplaceBeltrami I f x₀ ≠ 0) :
    ¬ ClaimedRadicalLinearity I M := by
  intro hlin
  rcases hex with ⟨f, x₀, hf, hne⟩
  have h0 : ContMDiff I 𝓘(ℝ) 2 (0 : M → ℝ) := contMDiff_const
  have hspec := hlin (-1) f 0 hf h0 x₀
  have hadd : (-1 : ℝ) • f + 0 = -f := by
    ext y
    simp
  rw [hadd, radicalLaplaceBeltrami_neg I hf x₀, radicalLaplaceBeltrami_zero I x₀, add_zero]
    at hspec
  have hrad_zero : radicalLaplaceBeltrami I f x₀ = 0 := by linarith
  exact hne ((radicalLaplaceBeltrami_eq_zero_iff I).mp hrad_zero)

end ManifoldClaims

/-! ### 3. Unconditional Euclidean disproofs in every positive dimension `n + 1` -/

section EuclideanDisproofs

/-- Every positive-dimensional Euclidean space `EuclideanSpace ℝ (Fin (n + 1))` admits a smooth
function ($y \mapsto \|y\|^2$) with non-vanishing Laplace–Beltrami everywhere. -/
theorem exists_laplaceBeltrami_ne_zero_euclidean (n : ℕ) :
    ∃ (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x₀ : EuclideanSpace ℝ (Fin (n + 1))),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) 2 f ∧
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f x₀ ≠ 0 := by
  refine ⟨fun y ↦ ‖y‖ ^ 2, 0, contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ), ?_⟩
  rw [TauCeti.Manifold.laplaceBeltrami_norm_sq 0, finrank_euclideanSpace_fin]
  positivity

/-- Unconditional disproof of `ClaimedRadicalAdditivity` (`main.tex:264`) on
`EuclideanSpace ℝ (Fin (n + 1))` for all $n$. -/
theorem not_claimedRadicalAdditivity_euclidean (n : ℕ) :
    ¬ ClaimedRadicalAdditivity 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) :=
  not_claimedRadicalAdditivity_of_exists_laplaceBeltrami_ne_zero _
    (exists_laplaceBeltrami_ne_zero_euclidean n)

/-- Unconditional disproof of `ClaimedRadicalDivGradIdentity` (`main.tex:265`) on
`EuclideanSpace ℝ (Fin (n + 1))` for all $n$. -/
theorem not_claimedRadicalDivGradIdentity_euclidean (n : ℕ) :
    ¬ ClaimedRadicalDivGradIdentity 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) :=
  not_claimedRadicalDivGradIdentity_of_exists_laplaceBeltrami_ne_zero _
    (exists_laplaceBeltrami_ne_zero_euclidean n)

/-- Unconditional disproof of `ClaimedRadicalProductRule` (`main.tex:266`) on
`EuclideanSpace ℝ (Fin (n + 1))` for all $n$. -/
theorem not_claimedRadicalProductRule_euclidean (n : ℕ) :
    ¬ ClaimedRadicalProductRule 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) :=
  not_claimedRadicalProductRule_of_exists_laplaceBeltrami_ne_zero _
    (exists_laplaceBeltrami_ne_zero_euclidean n)

/-- Unconditional disproof of `ClaimedRadicalLinearity` (`main.tex:269`) on
`EuclideanSpace ℝ (Fin (n + 1))` for all $n$. -/
theorem not_claimedRadicalLinearity_euclidean (n : ℕ) :
    ¬ ClaimedRadicalLinearity 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) :=
  not_claimedRadicalLinearity_of_exists_laplaceBeltrami_ne_zero _
    (exists_laplaceBeltrami_ne_zero_euclidean n)

/-! ### 4. Failure of formal self-adjointness (`main.tex:150–155`) and spectral comparison -/

/-- The 2-radical Laplacian on $\mathbb{R}$ is **not** formally self-adjoint on $D = (0, \pi)$ in
the sense of Definition 1.1 (`main.tex:150–155`): the smooth functions $u(x) = \sin x$ and
$v(x) = 4 \sin x$ both vanish on $\partial(0, \pi) = \{0, \pi\}$, yet
$\int_0^\pi (\mathfrak{D}u) v - \int_0^\pi u (\mathfrak{D}v)
= 2 \int_0^\pi (\sin x)^{3/2}\,dx > 0$. -/
theorem not_isFormallySelfAdjointOn_radicalLaplacian_Ioo :
    ¬ IsFormallySelfAdjointOn volume (Ioo (0 : ℝ) Real.pi) radicalLaplacian := by
  intro hsa
  rw [isFormallySelfAdjointOn_iff] at hsa
  let u : ℝ → ℝ := Real.sin
  let v : ℝ → ℝ := (4 : ℝ) • Real.sin
  have hu : ContDiff ℝ 2 u := Real.contDiff_sin
  have hv : ContDiff ℝ 2 v := (contDiff_const (c := (4 : ℝ))).smul Real.contDiff_sin
  have hfront : frontier (Ioo (0 : ℝ) Real.pi) = {0, Real.pi} := frontier_Ioo Real.pi_pos
  have hu_bd : EqOn u 0 (frontier (Ioo (0 : ℝ) Real.pi)) := by
    rw [hfront]
    rintro x (rfl | rfl) <;> simp [u]
  have hv_bd : EqOn v 0 (frontier (Ioo (0 : ℝ) Real.pi)) := by
    rw [hfront]
    rintro x (rfl | rfl) <;> simp [v]
  have heq := hsa u v hu hv hu_bd hv_bd
  have hrad_sin (x : ℝ) : radicalLaplacian u x = Real.sqrt |Real.sin x| := by
    rw [radicalLaplacian_real_eq_1D, radicalLaplacian1D_def, iteratedDeriv_succ, iteratedDeriv_one,
      Real.deriv_sin, Real.deriv_cos, abs_neg]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hrad_v (x : ℝ) : radicalLaplacian v x = 2 * Real.sqrt |Real.sin x| := by
    rw [radicalLaplacian_real_eq_1D, radicalLaplacian1D_smul, abs_of_nonneg (by norm_num),
      hsqrt4, ← radicalLaplacian_real_eq_1D, hrad_sin]
  have h1 : (fun x : ℝ ↦ radicalLaplacian u x * v x) =
      fun x : ℝ ↦ 4 * (Real.sin x * Real.sqrt |Real.sin x|) := by
    ext x
    simp only [v, Pi.smul_apply, smul_eq_mul, hrad_sin]
    ring
  have h2 : (fun x : ℝ ↦ u x * radicalLaplacian v x) =
      fun x : ℝ ↦ 2 * (Real.sin x * Real.sqrt |Real.sin x|) := by
    ext x
    simp only [u, hrad_v]
    ring
  rw [h1, h2, integral_const_mul, integral_const_mul] at heq
  let g : ℝ → ℝ := fun x ↦ Real.sin x * Real.sqrt |Real.sin x|
  have hint_zero : ∫ x in Ioo (0 : ℝ) Real.pi, g x = 0 := by
    change ∫ x in Ioo (0 : ℝ) Real.pi, Real.sin x * Real.sqrt |Real.sin x| = 0
    linarith
  have hg_cont : Continuous g :=
    Real.continuous_sin.mul (Real.continuous_sqrt.comp (continuous_abs.comp Real.continuous_sin))
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) Real.pi) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] g := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ g x
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦
      mul_nonneg (le_of_lt (Real.sin_pos_of_mem_Ioo hx)) (Real.sqrt_nonneg _)
  have hpos : 0 < ∫ x in Ioo (0 : ℝ) Real.pi, g x := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
    have hsub : Ioo (0 : ℝ) Real.pi ⊆ Function.support g ∩ Ioo (0 : ℝ) Real.pi := by
      intro x hx
      refine ⟨?_, hx⟩
      have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo hx
      have hsqrt_pos : 0 < Real.sqrt |Real.sin x| :=
        Real.sqrt_pos.mpr (abs_pos.mpr (ne_of_gt hsin_pos))
      exact ne_of_gt (mul_pos hsin_pos hsqrt_pos)
    have hvol : (0 : ENNReal) < volume (Ioo (0 : ℝ) Real.pi) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
    exact hvol.trans_le (measure_mono hsub)
  linarith

/-- Explicit discrepancy between the nonlocal spectral square root of Section 2 (`modalSqrtOp`,
`main.tex:204`) and the pointwise 2-radical operator of Section 3 (`radicalLaplacian1D`,
`main.tex:258`) on the $2\pi$-periodic, unit-$L^2((0, 2\pi])$-norm eigenfunction
$\phi(x) = \pi^{-1/2} \sin x$ of $-\Delta$ with eigenvalue $\lambda = 1$: at the interior point
$x = 3\pi/2 \in (0, 2\pi)$, the modal operator acts as the identity on $\phi$ and is strictly
negative ($\phi(3\pi/2) = -\pi^{-1/2} < 0$), whereas the pointwise 2-radical operator is strictly
positive ($\pi^{-1/4} > 0$). -/
theorem modalSqrtOp_sin_ne_radicalLaplacian1D_sin :
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    ∃ (φ : ℝ → ℝ) (x : ℝ),
      ContDiff ℝ ∞ φ ∧
      Function.Periodic φ (2 * Real.pi) ∧
      x ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧
      l2EnergySq μ φ = 1 ∧
      (∀ y : ℝ, -iteratedDeriv 2 φ y = 1 * φ y) ∧
      modalSqrtOp ({0} : Finset ℕ) μ (fun _ ↦ 1) (fun _ ↦ φ) φ x = φ x ∧
      modalSqrtOp ({0} : Finset ℕ) μ (fun _ ↦ 1) (fun _ ↦ φ) φ x < 0 ∧
      0 < radicalLaplacian1D φ x ∧
      modalSqrtOp ({0} : Finset ℕ) μ (fun _ ↦ 1) (fun _ ↦ φ) φ x ≠
        radicalLaplacian1D φ x := by
  intro μ
  let c : ℝ := (Real.sqrt Real.pi)⁻¹
  let φ : ℝ → ℝ := c • Real.sin
  let x₀ : ℝ := 3 * Real.pi / 2
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hc_sq : c ^ 2 * Real.pi = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt Real.pi_pos.le, inv_mul_cancel₀ Real.pi_pos.ne']
  have hsin_x0 : Real.sin x₀ = -1 := by
    have hx : x₀ = Real.pi / 2 + Real.pi := by
      dsimp [x₀]
      ring
    rw [hx, Real.sin_add_pi, Real.sin_pi_div_two]
  have hsin_energy : l2EnergySq μ Real.sin = Real.pi := by
    rw [← l2Inner_self_eq_l2EnergySq, l2Inner_def]
    change ∫ x in Ioc 0 (2 * Real.pi), Real.sin x * Real.sin x = Real.pi
    rw [← intervalIntegral.integral_of_le (by positivity)]
    have hcont : Continuous (fun x : ℝ ↦ Real.sin x * Real.sin x) := by continuity
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * t) / 4) (Real.sin x * Real.sin x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x := by
        have hc := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
        simpa using hc.div_const 4
      have hd := hd1.sub hd2
      convert hd using 1
      have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
        rw [show 2 * x = x + x by ring, Real.cos_add]
        have hcs := Real.cos_sq_add_sin_sq x
        linarith [sq (Real.cos x), sq (Real.sin x)]
      rw [hcos2]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (2 * Real.pi))]
    have hsin4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_two_pi]
    simp [hsin4pi]
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_const.smul Real.contDiff_sin
  have hφ_per : Function.Periodic φ (2 * Real.pi) := by
    intro y
    simp [φ, Real.sin_add_two_pi]
  have hx₀_mem : x₀ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    dsimp [x₀]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hφ_energy : l2EnergySq μ φ = 1 := by
    dsimp [φ]
    rw [l2EnergySq_smul, hsin_energy, hc_sq]
  have hφ_inner : l2Inner μ φ φ = 1 := by
    rw [l2Inner_self_eq_l2EnergySq, hφ_energy]
  have hφ_eig : ∀ y : ℝ, -iteratedDeriv 2 φ y = 1 * φ y := by
    intro y
    dsimp [φ]
    rw [iteratedDeriv_const_smul_field c Real.sin, iteratedDeriv_succ, iteratedDeriv_one,
      Real.deriv_sin, Real.deriv_cos]
    simp [smul_eq_mul]
  have hmod_eq : modalSqrtOp ({0} : Finset ℕ) μ (fun _ ↦ 1) (fun _ ↦ φ) φ x₀ = φ x₀ := by
    rw [modalSqrtOp_def]
    simp [hφ_inner]
  have hφ_x0 : φ x₀ = -c := by
    simp [φ, hsin_x0]
  have hmod_neg : modalSqrtOp ({0} : Finset ℕ) μ (fun _ ↦ 1) (fun _ ↦ φ) φ x₀ < 0 := by
    rw [hmod_eq, hφ_x0]
    linarith
  have hrad : radicalLaplacian1D φ x₀ = Real.sqrt c := by
    dsimp [φ]
    rw [radicalLaplacian1D_smul, abs_of_pos hc_pos, radicalLaplacian1D_def, iteratedDeriv_succ,
      iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos, abs_neg, hsin_x0]
    norm_num
  have hrad_pos : 0 < radicalLaplacian1D φ x₀ := by
    rw [hrad]
    exact Real.sqrt_pos.mpr hc_pos
  exact ⟨φ, x₀, hφ_smooth, hφ_per, hx₀_mem, hφ_energy, hφ_eig, hmod_eq, hmod_neg, hrad_pos,
    by linarith⟩

end EuclideanDisproofs

end Papers.arxiv_2303_11605
