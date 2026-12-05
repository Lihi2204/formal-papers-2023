module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.HelmholtzLaplacian
public import Papers.arxiv_2311_05095.RieszPotentialL2
public import Papers.arxiv_2311_05095.BesselKernelProps
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import PaperLib.Analysis.UnboundedOperator.ClosedRange
import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Operator Domains & Cores for $H_0^{-\alpha}$: Proposition 3.2, Lemma 3.3, Corollaries 3.4–3.5

This module formalizes the test-function and Schwartz submodules in $L^2(\mathbb{R}^n)$ and their
domain characterizations for $H_0^{-\alpha}$ (Proposition 3.2, including the repaired
complex-$\alpha$ criterion and counterexamples at $\alpha = 0, -1$), the counterexample and
repaired core criteria for maximal $L^2$ multiplication operators (Lemma 3.3), and the operator
cores $C_0^\infty(\mathbb{R}^n \setminus \{0\})$ and $C_0^\infty(\mathbb{R}^n)$ for $H_0^{-\alpha}$
(Corollaries 3.4 and 3.5) from Section 3 of Christoph Fischbacher, Fritz Gesztesy, and Roger
Nichols, *"A Bessel Analog of the Riesz Composition Formula"* (`arXiv:2311.05095v1`,
`main.tex`, lines 940–1019), under standard Lean axioms.

## Main declarations

* **Test-function and Schwartz submodules & Proposition 3.2**:
  `testFunctionSubmodule`, `schwartzSubmodule`, `testFunctionSubmodule_le_schwartzSubmodule`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff`,
  `schwartzSubmodule_le_freeLaplacianNegPow_domain_iff`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos`,
  `schwartzSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_zero`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_neg_one`.
* **Lemma 3.3 discrepancy and repaired criteria**: `l2MultOp_hasCore_iff_graph_subset`,
  `l2MultOp_hasCore_of_annular_approx`, and the counterexample
  `exists_dense_l2MultOpDomain_not_hasCore` refuting the printed statement of Lemma 3.3.
* **Corollaries 3.4 and 3.5**: `testFunctionComplZeroSubmodule`,
  `hasCore_l2MultOp_laplacianNegPowSymbol_testFunctionComplZero`,
  `hasCore_freeLaplacianNegPow_testFunctionSubmodule`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 3, Proposition 3.2 (lines 940–952):
  `testFunctionSubmodule`, `schwartzSubmodule`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff`,
  `schwartzSubmodule_le_freeLaplacianNegPow_domain_iff`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_zero`,
  `testFunctionSubmodule_le_freeLaplacianNegPow_domain_neg_one`.
* Section 3, Lemma 3.3 (lines 970–989): `exists_dense_l2MultOpDomain_not_hasCore`,
  `l2MultOp_hasCore_iff_graph_subset`, `l2MultOp_hasCore_of_annular_approx`.
* Section 3, Corollary 3.4 (lines 995–1001):
  `testFunctionComplZeroSubmodule`,
  `hasCore_l2MultOp_laplacianNegPowSymbol_testFunctionComplZero`.
* Section 3, Corollary 3.5 (lines 1005–1019):
  `hasCore_freeLaplacianNegPow_testFunctionSubmodule`.

## Formalization notes

* Section 3, Proposition 3.2 (`arXiv:2311.05095v1`,
  `main.tex`, lines 940–952): states
  $C_0^\infty(\mathbb{R}^n) \subset \mathrm{dom}(H_0^{-\alpha})$ if and only if
  $\alpha \in (0, n/4)$ (and analogously for $\mathcal{S}(\mathbb{R}^n)$), without restricting to
  $\alpha > 0$ (or $\mathrm{Re}(\alpha) > 0$). For every $\alpha \in \mathbb{C}$ with
  $\mathrm{Re}(\alpha) \le 0$ — in particular $\alpha = 0$ ($\mathrm{dom}(H_0^0) = L^2$) and
  $\alpha = -1$ ($\mathrm{dom}(H_0) = W^{2,2}$) — $|\xi|^{-2\alpha}$ has at most polynomial
  growth, so both $C_0^\infty(\mathbb{R}^n)$ and $\mathcal{S}(\mathbb{R}^n)$ lie in
  $\mathrm{dom}(H_0^{-\alpha})$. The exact condition for general $\alpha \in \mathbb{C}$ is
  $\mathrm{Re}(\alpha) < n / 4$ (`testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff`,
  `schwartzSubmodule_le_freeLaplacianNegPow_domain_iff`), while $\alpha \in (0, n/4)$ is
  equivalent when $\mathrm{Re}(\alpha) > 0$
  (`testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos`).
* Section 3, Lemma 3.3 (`arXiv:2311.05095v1`,
  `main.tex`, lines 970–989): claims that any subset $\mathcal{C}$
  of $\mathrm{dom}(M_\eta)$ that is dense (in $L^2(\mathbb{R}^n)$) is a core for $M_\eta$. When
  $\eta$ is unbounded, $L^2$-density does not imply graph-norm density: on $\mathbb{R}^1$ with
  $\eta(\xi) = 1 + |\xi|^2$ and $v(\xi) = (1 + |\xi|^2)^{-1} \in L^2(\mathbb{R}^1) \setminus
  \mathrm{dom}(M_\eta)$, the codimension-$1$ subspace $\mathcal{C} = \{g \in \mathrm{dom}(M_\eta)
  \mid \langle v, M_\eta g \rangle_{L^2} = 0\}$ is dense in $L^2(\mathbb{R}^1)$, yet
  $v \in \mathrm{dom}((M_\eta|_{\mathcal{C}})^*) \setminus \mathrm{dom}(M_\eta^*)$, so
  $\mathcal{C}$ is not a core for $M_\eta$ (`exists_dense_l2MultOpDomain_not_hasCore`). Repaired
  criteria using graph-norm density and annular approximation are formalized in
  `l2MultOp_hasCore_iff_graph_subset` and `l2MultOp_hasCore_of_annular_approx`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ContDiff Distributions ENNReal FourierTransform LinearPMap
open scoped NNReal Real SchwartzMap

namespace Papers.arxiv_2311_05095

private lemma nontrivial_euclideanSpace_of_pos' {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩⟩

/-! ### 1. Test-Function and Schwartz Submodules & Proposition 3.2 -/

section Proposition32

/-- The `ℂ`-submodule of `L²(ℝⁿ)` spanned by smooth compactly supported functions `𝓓(⊤, ℂ)`. -/
def testFunctionSubmodule (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  carrier := Set.range
    (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
      (F := ℂ) 2 volume)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ + ψ, map_add _ φ ψ⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    refine ⟨c • φ, Lp.ext ?_⟩
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) (c • φ),
      Lp.coeFn_smul c (TestFunction.ambientToLp (p := 2) (ν := volume) φ),
      TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl

/-- Definitional characterization of membership in `testFunctionSubmodule n`. -/
@[simp, grind =]
theorem mem_testFunctionSubmodule_iff (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    f ∈ testFunctionSubmodule n ↔
      ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ),
        TestFunction.ambientToLp (p := 2) (ν := volume) φ = f :=
  Iff.rfl

/-- Every `φ ∈ 𝓓(⊤, ℂ)` has its `L²(ℝⁿ)` class in `testFunctionSubmodule n`. -/
theorem ambientToLp_mem_testFunctionSubmodule (n : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    TestFunction.ambientToLp (p := 2) (ν := volume) φ ∈ testFunctionSubmodule n :=
  ⟨φ, rfl⟩

/-- The `ℂ`-submodule of `L²(ℝⁿ)` consisting of Schwartz functions `𝓢(ℝⁿ, ℂ)`. -/
def schwartzSubmodule (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.range (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin n)) ℂ 2 volume).toLinearMap

/-- Definitional characterization of membership in `schwartzSubmodule n`. -/
@[simp, grind =]
theorem mem_schwartzSubmodule_iff (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    f ∈ schwartzSubmodule n ↔
      ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ψ.toLp 2 volume = f :=
  Iff.rfl

/-- Every Schwartz function `ψ ∈ 𝓢(ℝⁿ, ℂ)` has its `L²(ℝⁿ)` class in `schwartzSubmodule n`. -/
theorem schwartz_toLp_mem_schwartzSubmodule (n : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ψ.toLp 2 volume ∈ schwartzSubmodule n :=
  ⟨ψ, rfl⟩

/-- `testFunctionSubmodule n` is contained in `schwartzSubmodule n`. -/
theorem testFunctionSubmodule_le_schwartzSubmodule (n : ℕ) :
    testFunctionSubmodule n ≤ schwartzSubmodule n := by
  rintro _ ⟨φ, rfl⟩
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  refine ⟨ψ, Lp.ext ?_⟩
  change (ψ.toLp 2 volume : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
  filter_upwards [ψ.coeFn_toLp 2 volume,
    TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with x h1 h2
  rw [h1, h2]
  exact HasCompactSupport.toSchwartzMap_toFun φ.hasCompactSupport φ.contDiff x

/-- Uniform Schwartz seminorm bound for `‖laplacianNegPowSymbol n α · * F ·‖²` in `L¹(ℝⁿ)`
when `0 < n` and `α.re < n / 4`. -/
theorem integrable_and_integral_sq_laplacianNegPowSymbol_mul_schwartz_le
    {n : ℕ} (hn : 0 < n) {α : ℂ} (hα : α.re < (n : ℝ) / 4) :
    ∃ (k_hi : ℕ) (C_tot : ℝ), 0 ≤ C_tot ∧
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) volume ∧
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 ≤
          C_tot ^ 2 * ((Finset.Iic (k_hi, 0)).sup
            (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) F) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos' hn
  let k_hi : ℕ := Nat.ceil (max 0 (-2 * α.re)) + n + 1
  let s : Finset (ℕ × ℕ) := Finset.Iic (k_hi, 0)
  let I_ball : ℝ := ∫ ξ in Metric.ball (0 : E) 1, ‖ξ‖ ^ (-4 * α.re)
  have hI_ball0 : 0 ≤ I_ball := setIntegral_nonneg measurableSet_ball fun ξ _ ↦
    Real.rpow_nonneg (norm_nonneg ξ) _
  let mid : Set E := Metric.closedBall (0 : E) 1 \ Metric.ball (0 : E) 1
  let I_tail : ℝ := ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ‖ξ‖ ^ (-2 * ((n : ℝ) + 1))
  have hI_tail0 : 0 ≤ I_tail := setIntegral_nonneg isClosed_closedBall.measurableSet.compl
    fun ξ _ ↦ Real.rpow_nonneg (norm_nonneg ξ) _
  let C_tot : ℝ := Real.sqrt (I_ball + I_tail)
  have hC_tot0 : 0 ≤ C_tot := Real.sqrt_nonneg _
  have hball_int : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-4 * α.re)) (Metric.ball 0 1) volume := by
    refine TauCeti.integrableOn_norm_rpow_ball (mu := volume) ?_
    rw [finrank_euclideanSpace_fin]; linarith
  have htail_int : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-2 * ((n : ℝ) + 1)))
      (Metric.closedBall (0 : E) 1)ᶜ volume := by
    refine (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := E) (mu := volume) zero_lt_one).mpr ?_
    rw [finrank_euclideanSpace_fin]; linarith
  have hmid_meas : MeasurableSet mid :=
    isClosed_closedBall.measurableSet.diff measurableSet_ball
  have hmid_fin : volume mid < ⊤ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) measure_closedBall_lt_top
  refine ⟨k_hi, C_tot, hC_tot0, fun F ↦ ?_⟩
  let S_F : ℝ := s.sup (schwartzSeminormFamily ℂ E ℂ) F
  have hSF0 : 0 ≤ S_F := apply_nonneg _ _
  have hM0_le : SchwartzMap.seminorm ℂ 0 0 F ≤ S_F :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ)
      (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩))) F
  have hMk_le : SchwartzMap.seminorm ℂ k_hi 0 F ≤ S_F :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ)
      (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, le_rfl⟩))) F
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) volume :=
    ((measurable_laplacianNegPowSymbol n α).mul
      F.continuous.measurable).aestronglyMeasurable.norm.pow 2
  have hbd_ball : ∀ᵐ ξ ∂volume.restrict (Metric.ball (0 : E) 1),
      ‖‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2‖ ≤ S_F ^ 2 * ‖ξ‖ ^ (-4 * α.re) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    by_cases hξ0_eq : ξ = 0
    · subst hξ0_eq
      by_cases hα0' : α = 0
      · subst hα0'
        simp only [laplacianNegPowSymbol_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Complex.ofReal_zero, neg_zero, Complex.cpow_zero,
          norm_one, one_pow, one_mul, Complex.zero_re, mul_zero, Real.rpow_zero, mul_one]
        exact (pow_le_pow_left₀ (norm_nonneg _) (F.norm_le_seminorm ℂ 0) 2).trans
          (pow_le_pow_left₀ (apply_nonneg _ _) hM0_le 2)
      · have hne : -α ≠ 0 := neg_ne_zero.mpr hα0'
        simp only [laplacianNegPowSymbol_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Complex.ofReal_zero, Complex.zero_cpow hne, zero_mul]
        positivity
    · have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0_eq
      have hnsym : ‖laplacianNegPowSymbol n α ξ‖ ^ 2 = ‖ξ‖ ^ (-4 * α.re) := by
        rw [norm_laplacianNegPowSymbol n α hξ0_eq, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hξ0.le]
        congr 1; push_cast; ring
      rw [hnsym, mul_comm (S_F ^ 2)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) (F.norm_le_seminorm ℂ ξ) 2).trans
          (pow_le_pow_left₀ (apply_nonneg _ _) hM0_le 2))
        (Real.rpow_nonneg hξ0.le _)
  have hmid_zero : volume mid = 0 := by
    have heq : mid = Metric.sphere (0 : E) 1 := by
      ext ξ
      simp only [mid, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        Metric.mem_sphere, dist_zero_right, not_lt]
      exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [heq]
    exact Measure.addHaar_sphere volume (0 : E) 1
  have hbd_tail : ∀ᵐ ξ ∂volume.restrict (Metric.closedBall (0 : E) 1)ᶜ,
      ‖‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2‖ ≤ S_F ^ 2 * ‖ξ‖ ^ (-2 * ((n : ℝ) + 1)) := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
    have hξ1 : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    have hξ0 : 0 < ‖ξ‖ := zero_lt_one.trans hξ1
    have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ0
    have hk_ge : -2 * α.re + (n : ℝ) + 1 ≤ (k_hi : ℝ) := by
      have hc : -2 * α.re ≤ (Nat.ceil (max 0 (-2 * α.re)) : ℝ) :=
        (le_max_right 0 (-2 * α.re)).trans (Nat.le_ceil _)
      dsimp only [k_hi]; push_cast; linarith
    have hnsym : ‖laplacianNegPowSymbol n α ξ‖ ^ 2 = ‖ξ‖ ^ (-4 * α.re) := by
      rw [norm_laplacianNegPowSymbol n α hξ_ne, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ0.le]
      congr 1; push_cast; ring
    have hsem : ‖ξ‖ ^ (2 * (k_hi : ℝ)) * ‖F ξ‖ ^ 2 ≤ S_F ^ 2 := by
      have h1 : ‖ξ‖ ^ k_hi * ‖F ξ‖ ≤ S_F := by
        have hle := SchwartzMap.le_seminorm ℂ k_hi 0 F ξ
        rw [norm_iteratedFDeriv_zero] at hle
        exact hle.trans hMk_le
      calc ‖ξ‖ ^ (2 * (k_hi : ℝ)) * ‖F ξ‖ ^ 2
          = (‖ξ‖ ^ k_hi * ‖F ξ‖) ^ 2 := by
              rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ‖ξ‖ (k_hi * 2)]
              congr 2; push_cast; ring
        _ ≤ S_F ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, hnsym]
    calc ‖ξ‖ ^ (-4 * α.re) * ‖F ξ‖ ^ 2
        ≤ (‖ξ‖ ^ (2 * (k_hi : ℝ)) * ‖ξ‖ ^ (-2 * ((n : ℝ) + 1))) * ‖F ξ‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← Real.rpow_add hξ0]
            exact Real.rpow_le_rpow_of_exponent_le hξ1.le (by linarith)
      _ = (‖ξ‖ ^ (2 * (k_hi : ℝ)) * ‖F ξ‖ ^ 2) * ‖ξ‖ ^ (-2 * ((n : ℝ) + 1)) := by ring
      _ ≤ S_F ^ 2 * ‖ξ‖ ^ (-2 * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hsem (Real.rpow_nonneg hξ0.le _)
  have hint_ball : IntegrableOn (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2)
      (Metric.ball 0 1) volume :=
    (hball_int.const_mul (S_F ^ 2)).mono' hmeas.restrict hbd_ball
  have hint_mid : IntegrableOn (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2)
      mid volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hmid_zero]
    exact integrable_zero_measure
  have hint_closed : IntegrableOn (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2)
      (Metric.closedBall 0 1) volume := by
    have hcb : Metric.closedBall (0 : E) 1 = Metric.ball (0 : E) 1 ∪ mid := by
      ext ξ
      simp only [mid, Set.mem_union, Metric.mem_ball, Set.mem_sdiff, Metric.mem_closedBall,
        dist_zero_right, not_lt]
      exact ⟨fun h ↦ (lt_or_ge ‖ξ‖ 1).imp id (fun hge ↦ ⟨h, hge⟩),
        fun h ↦ h.elim le_of_lt And.left⟩
    rw [hcb]
    exact hint_ball.union hint_mid
  have hint_tail : IntegrableOn (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2)
      (Metric.closedBall (0 : E) 1)ᶜ volume :=
    (htail_int.const_mul (S_F ^ 2)).mono' hmeas.restrict hbd_tail
  have huniv : Metric.closedBall (0 : E) 1 ∪ (Metric.closedBall (0 : E) 1)ᶜ = Set.univ :=
    Set.union_compl_self _
  have hsq_int : Integrable (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) volume := by
    rw [← integrableOn_univ, ← huniv]
    exact hint_closed.union hint_tail
  refine ⟨hsq_int, ?_⟩
  have h1_ball : ∫ ξ in Metric.ball (0 : E) 1, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 ≤
      I_ball * S_F ^ 2 := by
    calc ∫ ξ in Metric.ball (0 : E) 1, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2
        ≤ ∫ ξ in Metric.ball (0 : E) 1, S_F ^ 2 * ‖ξ‖ ^ (-4 * α.re) :=
          setIntegral_mono_ae_restrict hint_ball (hball_int.const_mul _)
            (hbd_ball.mono fun ξ hξ ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)] at hξ)
      _ = I_ball * S_F ^ 2 := by rw [integral_const_mul, mul_comm]
  have h1_closed : ∫ ξ in Metric.closedBall (0 : E) 1, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 =
      ∫ ξ in Metric.ball (0 : E) 1, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 := by
    have hcb : Metric.closedBall (0 : E) 1 = Metric.ball (0 : E) 1 ∪ mid := by
      ext ξ
      simp only [mid, Set.mem_union, Metric.mem_ball, Set.mem_sdiff, Metric.mem_closedBall,
        dist_zero_right, not_lt]
      exact ⟨fun h ↦ (lt_or_ge ‖ξ‖ 1).imp id (fun hge ↦ ⟨h, hge⟩),
        fun h ↦ h.elim le_of_lt And.left⟩
    rw [hcb, setIntegral_union disjoint_sdiff_self_right hmid_meas hint_ball hint_mid]
    have h0_int : ∫ ξ in mid, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 = 0 := by
      rw [Measure.restrict_eq_zero.mpr hmid_zero, integral_zero_measure]
    rw [h0_int, add_zero]
  have h3_tail : ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ,
      ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 ≤ I_tail * S_F ^ 2 := by
    calc ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2
        ≤ ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, S_F ^ 2 * ‖ξ‖ ^ (-2 * ((n : ℝ) + 1)) :=
          setIntegral_mono_ae_restrict hint_tail (htail_int.const_mul _)
            (hbd_tail.mono fun ξ hξ ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)] at hξ)
      _ = I_tail * S_F ^ 2 := by rw [integral_const_mul, mul_comm]
  calc ∫ ξ : E, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2
      = ∫ ξ in Metric.closedBall (0 : E) 1 ∪ (Metric.closedBall (0 : E) 1)ᶜ,
          ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 := by rw [huniv, Measure.restrict_univ]
    _ = (∫ ξ in Metric.closedBall (0 : E) 1, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) +
        (∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) :=
        setIntegral_union disjoint_compl_right isClosed_closedBall.measurableSet.compl
          hint_closed hint_tail
    _ = (∫ ξ in Metric.ball (0 : E) 1, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) +
        (∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) := by
        congr 1
    _ ≤ I_ball * S_F ^ 2 + I_tail * S_F ^ 2 := add_le_add h1_ball h3_tail
    _ = C_tot ^ 2 * S_F ^ 2 := by dsimp only [C_tot]; rw [Real.sq_sqrt (by linarith)]; ring

/-- Square-integrability of `|·|^{-2α} F` for any Schwartz function `F` when `α.re < n / 4`. -/
theorem memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα : α.re < (n : ℝ) / 4) (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ laplacianNegPowSymbol n α ξ * F ξ) 2 volume := by
  obtain ⟨_, _, _, hbd⟩ := integrable_and_integral_sq_laplacianNegPowSymbol_mul_schwartz_le hn hα
  exact (memLp_two_iff_integrable_sq_norm (μ := volume)
    ((measurable_laplacianNegPowSymbol n α).mul F.continuous.measurable).aestronglyMeasurable).mpr
    (hbd F).1

/-- If `0 < n` and `α.re < n / 4`, then `𝓢(ℝⁿ, ℂ) ⊆ dom(H₀^{-α})`. -/
theorem schwartzSubmodule_le_freeLaplacianNegPow_domain {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα : α.re < (n : ℝ) / 4) :
    schwartzSubmodule n ≤ (freeLaplacianNegPow n α).domain := by
  rintro _ ⟨ψ, rfl⟩
  change ψ.toLp 2 volume ∈ (freeLaplacianNegPow n α).domain
  rw [mem_freeLaplacianNegPow_domain_iff]
  have hF_ae :
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (ψ.toLp 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      (bochnerFourierSchwartzCLM n ψ : EuclideanSpace ℝ (Fin n) → ℂ) := by
    refine (bochnerFourierLp_two_eq n (ψ.toLp 2 volume)).symm.trans ?_
    rw [bochnerFourierLp_toLp_schwartz]
    exact (bochnerFourierSchwartzCLM n ψ).coeFn_toLp 2 volume
  refine (memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hα
    (bochnerFourierSchwartzCLM n ψ)).ae_eq ?_
  filter_upwards [hF_ae] with ξ hξ
  rw [hξ]

/-- If `0 < n` and `α.re < n / 4`, then `C₀^∞(ℝⁿ) ⊆ dom(H₀^{-α})`. -/
theorem testFunctionSubmodule_le_freeLaplacianNegPow_domain {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα : α.re < (n : ℝ) / 4) :
    testFunctionSubmodule n ≤ (freeLaplacianNegPow n α).domain :=
  (testFunctionSubmodule_le_schwartzSubmodule n).trans
    (schwartzSubmodule_le_freeLaplacianNegPow_domain hn hα)

private lemma not_testFunctionSubmodule_le_freeLaplacianNegPow_domain_of_ge {n : ℕ} (hn : 0 < n)
    {α : ℂ} (hα : (n : ℝ) / 4 ≤ α.re) :
    ¬ (testFunctionSubmodule n ≤ (freeLaplacianNegPow n α).domain) := by
  intro hsub
  let E := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos' hn
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens E), ℂ) :=
    ⟨fun x : E ↦ (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left Complex.ofReal_zero, fun _ _ ↦ Set.mem_univ _⟩
  have hmem :
      TestFunction.ambientToLp (p := 2) (ν := volume) φ ∈ (freeLaplacianNegPow n α).domain :=
    hsub (ambientToLp_mem_testFunctionSubmodule n φ)
  rw [mem_freeLaplacianNegPow_domain_iff] at hmem
  let ψ : 𝓢(E, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hψ_coe : (ψ : E → ℂ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hψ_lp : ψ.toLp 2 volume = TestFunction.ambientToLp (p := 2) (ν := volume) φ := by
    apply Lp.ext
    filter_upwards [ψ.coeFn_toLp 2 volume,
      TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with x h1 h2
    rw [h1, h2, hψ_coe]
  let F := bochnerFourierSchwartzCLM n ψ
  have hF_ae :
      (MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ
        (TestFunction.ambientToLp (p := 2) (ν := volume) φ) : E → ℂ) =ᵐ[volume] (F : E → ℂ) := by
    rw [← hψ_lp]
    refine (bochnerFourierLp_two_eq n (ψ.toLp 2 volume)).symm.trans ?_
    rw [bochnerFourierLp_toLp_schwartz]
    exact F.coeFn_toLp 2 volume
  have hmemF : MemLp (fun ξ : E ↦ laplacianNegPowSymbol n α ξ * F ξ) 2 volume :=
    hmem.ae_eq (hF_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hint_sq : Integrable (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (μ := volume)
      (f := fun ξ : E ↦ laplacianNegPowSymbol n α ξ * F ξ)
      ((measurable_laplacianNegPowSymbol n α).mul F.continuous.measurable).aestronglyMeasurable).mp
      hmemF
  have hF0_ne : F 0 ≠ 0 := by
    rw [bochnerFourierSchwartzCLM_apply, MeasureTheory.bochnerFourier_def, hψ_coe]
    have h_int_eq : ∫ x : E, Complex.exp (-(⟪x, (0 : E)⟫_ℝ : ℂ) * Complex.I) • φ x =
        ((∫ x : E, b x : ℝ) : ℂ) := by
      have hfn : (fun x : E ↦ Complex.exp (-(⟪x, (0 : E)⟫_ℝ : ℂ) * Complex.I) • φ x) =
          fun x : E ↦ (b x : ℂ) := by
        ext x
        have hφx : φ x = (b x : ℂ) := rfl
        rw [hφx]; simp
      rw [hfn, integral_complex_ofReal]
    have hb_int_pos : 0 < ∫ x : E, b x :=
      (integral_pos_iff_support_of_nonneg (fun x ↦ b.nonneg)
        (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)).mpr
        (by
          have hsub_supp : Metric.ball (0 : E) 2 ⊆ Function.support (fun x ↦ b x) := fun x hx ↦
            ne_of_gt (b.pos_of_mem_ball hx)
          exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_two)
            (measure_mono hsub_supp))
    rw [h_int_eq, Complex.real_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr hb_int_pos.ne')
  have hc_pos : 0 < ‖F 0‖ / 2 := half_pos (norm_pos_iff.mpr hF0_ne)
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (F.continuous.continuousAt (x := (0 : E))) (‖F 0‖ / 2) hc_pos
  have hball_int : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-4 * α.re)) (Metric.ball 0 r) volume := by
    have hm_rpow : AEStronglyMeasurable (fun ξ : E ↦ ‖ξ‖ ^ (-4 * α.re))
        (volume.restrict (Metric.ball 0 r)) :=
      ((continuous_norm.measurable.pow_const (-4 * α.re)).aestronglyMeasurable).restrict
    refine ((hint_sq.integrableOn (s := Metric.ball 0 r)).const_mul
      (((‖F 0‖ / 2) ^ 2)⁻¹)).mono' hm_rpow ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hξ0 : ξ = 0
    · subst hξ0
      have hneg : -4 * α.re ≠ 0 := by
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        linarith
      simp only [norm_zero, Real.zero_rpow hneg]
      positivity
    · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have hdist : dist ξ 0 < r := by simpa [Metric.mem_ball] using hξ
      have hF_low : ‖F 0‖ / 2 ≤ ‖F ξ‖ := by
        have hd := hr hdist
        rw [dist_eq_norm, norm_sub_rev] at hd
        have htri := norm_sub_norm_le (F 0) (F ξ)
        linarith
      have hnsym : ‖laplacianNegPowSymbol n α ξ‖ ^ 2 = ‖ξ‖ ^ (-4 * α.re) := by
        rw [norm_laplacianNegPowSymbol n α hξ0, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hξpos.le]
        congr 1; push_cast; ring
      rw [norm_mul, mul_pow, hnsym]
      have h1 : (‖F 0‖ / 2) ^ 2 * ‖ξ‖ ^ (-4 * α.re) ≤
          ‖ξ‖ ^ (-4 * α.re) * ‖F ξ‖ ^ 2 := by
        rw [mul_comm ((‖F 0‖ / 2) ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le hF_low 2)
          (Real.rpow_nonneg hξpos.le _)
      have hpos_c : 0 < (‖F 0‖ / 2) ^ 2 := sq_pos_of_pos hc_pos
      calc ‖ξ‖ ^ (-4 * α.re)
          = ((‖F 0‖ / 2) ^ 2)⁻¹ * ((‖F 0‖ / 2) ^ 2 * ‖ξ‖ ^ (-4 * α.re)) := by
            field_simp [hpos_c.ne']
        _ ≤ ((‖F 0‖ / 2) ^ 2)⁻¹ * (‖ξ‖ ^ (-4 * α.re) * ‖F ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos_c.le)
  have hiff :=
    (TauCeti.integrableOn_norm_rpow_ball_iff (E := E) (mu := volume) hr_pos).mp hball_int
  rw [finrank_euclideanSpace_fin] at hiff
  linarith

/-- **Proposition 3.2 (repaired complex-`α` criterion on `C₀^∞(ℝⁿ)`)**:
for `0 < n` and `α : ℂ`, `C₀^∞(ℝⁿ) ⊆ dom(H₀^{-α})` if and only if `α.re < n / 4`. -/
theorem testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff {n : ℕ} (hn : 0 < n) (α : ℂ) :
    testFunctionSubmodule n ≤ (freeLaplacianNegPow n α).domain ↔ α.re < (n : ℝ) / 4 :=
  ⟨fun h ↦ by
    by_contra! hge
    exact not_testFunctionSubmodule_le_freeLaplacianNegPow_domain_of_ge hn hge h,
   testFunctionSubmodule_le_freeLaplacianNegPow_domain hn⟩

/-- **Proposition 3.2 (repaired complex-`α` criterion on `𝓢(ℝⁿ)`)**:
for `0 < n` and `α : ℂ`, `𝓢(ℝⁿ, ℂ) ⊆ dom(H₀^{-α})` if and only if `α.re < n / 4`. -/
theorem schwartzSubmodule_le_freeLaplacianNegPow_domain_iff {n : ℕ} (hn : 0 < n) (α : ℂ) :
    schwartzSubmodule n ≤ (freeLaplacianNegPow n α).domain ↔ α.re < (n : ℝ) / 4 :=
  ⟨fun h ↦ (testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff hn α).mp
    ((testFunctionSubmodule_le_schwartzSubmodule n).trans h),
   schwartzSubmodule_le_freeLaplacianNegPow_domain hn⟩

/-- **Proposition 3.2 (positive-`α` equivalence)**: when `0 < n` and `0 < α.re`,
`C₀^∞(ℝⁿ) ⊆ dom(H₀^{-α})` if and only if `α.re ∈ (0, n / 4)`. -/
theorem testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos {n : ℕ} (hn : 0 < n)
    {α : ℂ} (hα : 0 < α.re) :
    testFunctionSubmodule n ≤ (freeLaplacianNegPow n α).domain ↔
      0 < α.re ∧ α.re < (n : ℝ) / 4 :=
  (testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff hn α).trans
    ⟨fun h ↦ ⟨hα, h⟩, fun h ↦ h.2⟩

/-- **Proposition 3.2 (positive-`α` equivalence on `𝓢(ℝⁿ)`)**: when `0 < n` and `0 < α.re`,
`𝓢(ℝⁿ, ℂ) ⊆ dom(H₀^{-α})` if and only if `α.re ∈ (0, n / 4)`. -/
theorem schwartzSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos {n : ℕ} (hn : 0 < n)
    {α : ℂ} (hα : 0 < α.re) :
    schwartzSubmodule n ≤ (freeLaplacianNegPow n α).domain ↔
      0 < α.re ∧ α.re < (n : ℝ) / 4 :=
  (schwartzSubmodule_le_freeLaplacianNegPow_domain_iff hn α).trans
    ⟨fun h ↦ ⟨hα, h⟩, fun h ↦ h.2⟩

/-- **Discrepancy counterexample for printed Proposition 3.2 at `α = 0`**:
for every `0 < n`, `C₀^∞(ℝⁿ) ⊆ dom(H₀^0) = L²(ℝⁿ)` even though `0 ∉ (0, n / 4)`. -/
theorem testFunctionSubmodule_le_freeLaplacianNegPow_domain_zero {n : ℕ} (hn : 0 < n) :
    testFunctionSubmodule n ≤ (freeLaplacianNegPow n 0).domain ∧
      ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < n / 4) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨testFunctionSubmodule_le_freeLaplacianNegPow_domain hn (by simp; linarith), by simp⟩

/-- **Discrepancy counterexample for printed Proposition 3.2 at `α = -1`**:
for every `0 < n`, `C₀^∞(ℝⁿ) ⊆ dom(H₀^1) = W^{2,2}(ℝⁿ)` even though `-1 ∉ (0, n / 4)`. -/
theorem testFunctionSubmodule_le_freeLaplacianNegPow_domain_neg_one {n : ℕ} (hn : 0 < n) :
    testFunctionSubmodule n ≤ (freeLaplacianNegPow n (-1)).domain ∧
      ¬ ((0 : ℝ) < -1 ∧ (-1 : ℝ) < n / 4) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨testFunctionSubmodule_le_freeLaplacianNegPow_domain hn (by simp; linarith), by norm_num⟩

end Proposition32

/-! ### 2. Lemma 3.3: Discrepancy Counterexample and Repaired Core Criteria for `M_η` -/

section Lemma33

private lemma exists_dense_ker_not_hasCore {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {η : E → ℂ} (hη_meas : AEMeasurable η μ)
    {v_Lp : Lp ℂ 2 μ} (hv_notMem : v_Lp ∉ (l2MultOp μ η).domain)
    {g₀ : Lp ℂ 2 μ} (hg₀D : g₀ ∈ (l2MultOp μ η).domain)
    (hc₀ : ⟪v_Lp, l2MultOp μ η ⟨g₀, hg₀D⟩⟫_ℂ ≠ 0) :
    ∃ C : Submodule ℂ (Lp ℂ 2 μ),
      C ≤ (l2MultOp μ η).domain ∧
      Dense (C : Set (Lp ℂ 2 μ)) ∧
      ¬ (l2MultOp μ η).HasCore C := by
  let M_η := l2MultOp μ η
  let l : M_η.domain →ₗ[ℂ] ℂ :=
    { toFun g := ⟪v_Lp, M_η g⟫_ℂ
      map_add' g₁ g₂ := by
        change ⟪v_Lp, M_η.toFun (g₁ + g₂)⟫_ℂ = _
        rw [M_η.toFun.map_add, inner_add_right]; rfl
      map_smul' c g := by
        change ⟪v_Lp, M_η.toFun (c • g)⟫_ℂ = _
        rw [M_η.toFun.map_smul, inner_smul_right, RingHom.id_apply]; rfl }
  let C : Submodule ℂ (Lp ℂ 2 μ) := Submodule.map M_η.domain.subtype (LinearMap.ker l)
  have hC_le : C ≤ M_η.domain := Submodule.map_subtype_le M_η.domain (LinearMap.ker l)
  refine ⟨C, hC_le, ?_, ?_⟩
  · rw [dense_iff_closure_eq]
    by_contra hne_top
    have horth_ne : C.topologicalClosureᗮ ≠ ⊥ := by
      intro hbot
      have h1 := Submodule.orthogonal_orthogonal_eq_closure C.topologicalClosure
      rw [hbot, Submodule.bot_orthogonal_eq_top] at h1
      have hcl_univ : (C.topologicalClosure.topologicalClosure : Set (Lp ℂ 2 μ)) =
          ((⊤ : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := congrArg SetLike.coe h1.symm
      rw [Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe,
        closure_closure, Submodule.top_coe] at hcl_univ
      exact hne_top hcl_univ
    obtain ⟨w, hw_orth, hw_ne⟩ := (Submodule.ne_bot_iff _).mp horth_ne
    have hwC : ∀ g ∈ C, ⟪w, g⟫_ℂ = 0 := fun g hg ↦
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal C.topologicalClosure w).mp hw_orth g
        (C.le_topologicalClosure hg))
    have hwf : ∀ f : M_η.domain, ⟪w, (f : Lp ℂ 2 μ)⟫_ℂ = (l f / l ⟨g₀, hg₀D⟩) * ⟪w, g₀⟫_ℂ := by
      intro f
      let c : ℂ := l f / l ⟨g₀, hg₀D⟩
      have hker : f - c • ⟨g₀, hg₀D⟩ ∈ LinearMap.ker l := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        dsimp only [c, l, LinearMap.coe_mk, AddHom.coe_mk, M_η]
        rw [div_mul_cancel₀ _ hc₀, sub_self]
      have h0 : ⟪w, (f : Lp ℂ 2 μ) - c • g₀⟫_ℂ = 0 :=
        hwC _ (Submodule.mem_map_of_mem hker)
      rw [inner_sub_right, inner_smul_right] at h0
      exact sub_eq_zero.mp h0
    have hwg₀ : ⟪w, g₀⟫_ℂ = 0 := by
      by_contra hwg₀_ne
      let k : ℂ := star (⟪w, g₀⟫_ℂ / l ⟨g₀, hg₀D⟩)
      have hk_ne : k ≠ 0 := star_ne_zero.mpr (div_ne_zero hwg₀_ne hc₀)
      have hadj_ex : ∀ f : M_η.domain, ⟪w, (f : Lp ℂ 2 μ)⟫_ℂ = ⟪k • v_Lp, M_η f⟫_ℂ := by
        intro f
        rw [hwf f, inner_smul_left]; dsimp only [k, l, LinearMap.coe_mk, AddHom.coe_mk]
        rw [starRingEnd_apply, star_star]; ring
      have hkv_adj : k • v_Lp ∈ M_η†.domain :=
        LinearPMap.mem_adjoint_domain_of_exists (k • v_Lp) ⟨w, hadj_ex⟩
      have hkv_dom : k • v_Lp ∈ (l2MultOp μ (star ∘ η)).domain := by
        have h := hkv_adj; dsimp only [M_η] at h; rwa [l2MultOp_adjoint hη_meas] at h
      rw [l2MultOp_domain, l2MultOpDomain_star_comp hη_meas, ← l2MultOp_domain] at hkv_dom
      have hv_dom : v_Lp ∈ (l2MultOp μ η).domain := by
        simpa [smul_smul, inv_mul_cancel₀ hk_ne] using
          (l2MultOp μ η).domain.smul_mem k⁻¹ hkv_dom
      exact hv_notMem hv_dom
    have hw_orth_dom : ∀ u ∈ (M_η.domain : Set (Lp ℂ 2 μ)), ⟪w, u⟫_ℂ = 0 := by
      intro u hu
      have h0 : ⟪w, (u : Lp ℂ 2 μ)⟫_ℂ = (l ⟨u, hu⟩ / l ⟨g₀, hg₀D⟩) * ⟪w, g₀⟫_ℂ := hwf ⟨u, hu⟩
      rw [hwg₀, mul_zero] at h0; exact h0
    have hw0 : w ∈ closure {x : Lp ℂ 2 μ | ⟪w, x⟫_ℂ = 0} := by
      have huniv : w ∈ (Set.univ : Set (Lp ℂ 2 μ)) := Set.mem_univ w
      rw [← (l2MultOp_denseDomain hη_meas).closure_eq] at huniv
      exact closure_mono (fun u hu ↦ hw_orth_dom u hu) huniv
    have hww : ⟪w, w⟫_ℂ = 0 :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
        (fun _ hx ↦ hx) hw0
    exact hw_ne (inner_self_eq_zero.mp hww)
  · intro hcore
    have hadj_rest : (M_η.domRestrict C)† = M_η† :=
      hcore.adjoint_domRestrict (l2MultOp_isClosed hη_meas) (l2MultOp_denseDomain hη_meas)
    have hv_in_rest : v_Lp ∈ (M_η.domRestrict C)†.domain := by
      refine LinearPMap.mem_adjoint_domain_of_exists v_Lp ⟨0, fun g ↦ ?_⟩
      rw [inner_zero_left]
      rcases (Submodule.mem_inf.mp g.2).1 with ⟨f, hfl, hfg⟩
      have hfl0 : l f = 0 := LinearMap.mem_ker.mp hfl
      have hdom_eq : (M_η.domRestrict C g : Lp ℂ 2 μ) = M_η f :=
        congrArg (fun x : M_η.domain ↦ (M_η x : Lp ℂ 2 μ)) (Subtype.ext hfg.symm)
      rw [hdom_eq, ← hfl0]; rfl
    dsimp only [M_η] at hadj_rest
    rw [hadj_rest, l2MultOp_adjoint hη_meas, l2MultOp_domain,
      l2MultOpDomain_star_comp hη_meas, ← l2MultOp_domain] at hv_in_rest
    exact hv_notMem hv_in_rest

/-- **Discrepancy counterexample for printed Lemma 3.3 (`main.tex:970–989`)**:
there exist a measurable symbol `η : ℝ¹ → ℂ` and a dense `ℂ`-subspace `C ≤ dom(M_η)` in `L²(ℝ¹)`
that is **not** a core of `M_η = l2MultOp volume η` (namely `η(ξ) = 1 + ‖ξ‖²` and
`C = {g ∈ dom(M_η) | ⟪(1 + ‖·‖²)⁻¹, M_η g⟫ = 0}`). -/
theorem exists_dense_l2MultOpDomain_not_hasCore :
    ∃ (η : EuclideanSpace ℝ (Fin 1) → ℂ)
      (C : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))),
      AEMeasurable η volume ∧
      C ≤ (l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 1))) η).domain ∧
      Dense (C : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))) ∧
      ¬ (l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 1))) η).HasCore C := by
  let E := EuclideanSpace ℝ (Fin 1)
  let η : E → ℂ := fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)
  let v : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)
  have hη_cont : Continuous η := by dsimp [η]; fun_prop
  have hη_meas : AEMeasurable η volume := hη_cont.aemeasurable
  have hv_cont : Continuous v := by
    dsimp [v]
    refine Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ ↦ ?_)
    positivity
  have hv2 : MemLp v 2 (volume : Measure E) := by
    rw [memLp_two_iff_integrable_sq_norm (μ := volume) hv_cont.aestronglyMeasurable]
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖v ξ‖ ^ 2) volume :=
      (hv_cont.norm.pow 2).aestronglyMeasurable
    have hball : IntegrableOn (fun ξ : E ↦ ‖v ξ‖ ^ 2) (Metric.ball 0 2) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
        hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
      dsimp only [v]
      rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have h1 : (1 + ‖ξ‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖ξ‖])
      exact pow_le_one₀ (inv_nonneg.mpr (by positivity)) h1
    have hcompl : IntegrableOn (fun ξ : E ↦ ‖v ξ‖ ^ 2) (Metric.closedBall (0 : E) 1)ᶜ volume := by
      have hpow : (-4 : ℝ) < -(Module.finrank ℝ E : ℝ) := by
        rw [finrank_euclideanSpace_fin]; norm_num
      have hint := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := E) (mu := volume) zero_lt_one).mpr hpow
      refine hint.mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
      have hξ1 : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      have hξ0 : 0 < ‖ξ‖ := zero_lt_one.trans hξ1
      dsimp only [v]
      rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have hinv : (1 + ‖ξ‖ ^ 2)⁻¹ ≤ (‖ξ‖ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hξ0) (by linarith)
      calc ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2
          ≤ ((‖ξ‖ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hinv 2
        _ = ‖ξ‖ ^ (-4 : ℝ) := by
            rw [inv_pow, ← pow_mul, ← Real.rpow_natCast ‖ξ‖ (2 * 2), ← Real.rpow_neg hξ0.le]
            congr 1
    have huniv : (Metric.ball (0 : E) 2 ∪ (Metric.closedBall (0 : E) 1)ᶜ) = Set.univ := by
      ext ξ
      simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, not_le, Set.mem_univ, iff_true]
      exact (lt_or_ge ‖ξ‖ 2).elim Or.inl (fun h ↦ Or.inr (by linarith))
    rw [← integrableOn_univ, ← huniv]
    exact hball.union hcompl
  let v_Lp : Lp ℂ 2 (volume : Measure E) := hv2.toLp v
  have hv_notMem : v_Lp ∉ (l2MultOp (volume : Measure E) η).domain := by
    intro hvD
    rw [l2MultOp_domain, mem_l2MultOpDomain_iff] at hvD
    have hae1 : (fun ξ : E ↦ η ξ * (v_Lp : E → ℂ) ξ) =ᵐ[volume] fun _ : E ↦ (1 : ℂ) := by
      filter_upwards [hv2.coeFn_toLp] with ξ hξ
      rw [hξ]; dsimp only [η, v]
      have hpos : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one]
    have h1_mem : MemLp (fun _ : E ↦ (1 : ℂ)) 2 (volume : Measure E) := hvD.ae_eq hae1
    rw [memLp_two_iff_integrable_sq_norm (μ := volume) aestronglyMeasurable_const] at h1_mem
    have h1_compl : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (0 : ℝ))
        (Metric.closedBall (0 : E) 1)ᶜ volume :=
      (h1_mem.integrableOn (s := (Metric.closedBall (0 : E) 1)ᶜ)).congr_fun
        (fun ξ _ ↦ by simp) isClosed_closedBall.measurableSet.compl
    have hnot := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := E) (mu := volume) zero_lt_one).mp h1_compl
    rw [finrank_euclideanSpace_fin] at hnot
    norm_num at hnot
  let g₀_s : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  let g₀ : Lp ℂ 2 (volume : Measure E) := g₀_s.toLp 2 volume
  have hη_tg : η.HasTemperateGrowth := by dsimp [η]; fun_prop
  have hg₀D : g₀ ∈ (l2MultOp (volume : Measure E) η).domain := by
    rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
    refine ((SchwartzMap.smulLeftCLM ℂ η g₀_s).memLp 2 volume).ae_eq ?_
    filter_upwards [g₀_s.coeFn_toLp 2 volume] with ξ hξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hη_tg, hξ, smul_eq_mul]
  have hc₀ : ⟪v_Lp, l2MultOp (volume : Measure E) η ⟨g₀, hg₀D⟩⟫_ℂ ≠ 0 := by
    rw [MeasureTheory.L2.inner_def]
    have hae_g :
        (fun ξ : E ↦ ⟪(v_Lp : E → ℂ) ξ, ((l2MultOp (volume : Measure E) η ⟨g₀, hg₀D⟩ :
          Lp ℂ 2 volume) ξ)⟫_ℂ) =ᵐ[volume]
        fun ξ : E ↦ ((Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      filter_upwards [hv2.coeFn_toLp, l2MultOp_apply_ae volume η ⟨g₀, hg₀D⟩,
        g₀_s.coeFn_toLp 2 volume] with ξ hvξ hMξ hgξ
      rw [hvξ, hMξ, hgξ]; dsimp only [η, v, g₀_s]
      rw [SchwartzMap.gaussian_apply]
      have hpos : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
      have hexp : Complex.exp (-(1 : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
          ((Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]
      rw [hexp, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (1 + ‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2)⁻¹
          = Real.exp (-‖ξ‖ ^ 2) * ((1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2)⁻¹) := by ring
        _ = Real.exp (-‖ξ‖ ^ 2) * 1 := by rw [mul_inv_cancel₀ hpos]
        _ = Real.exp (-‖ξ‖ ^ 2) := mul_one _
    have hgauss : ∫ ξ : E, Real.exp (-‖ξ‖ ^ 2) =
        (Real.pi / 1) ^ (Module.finrank ℝ E / 2 : ℝ) := by
      simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) zero_lt_one
    rw [integral_congr_ae hae_g, integral_complex_ofReal, hgauss, finrank_euclideanSpace_fin]
    simp only [div_one, Nat.cast_one, one_div, ne_eq, Complex.ofReal_eq_zero]
    exact (by positivity : (0 : ℝ) < Real.pi ^ (2⁻¹ : ℝ)).ne'
  obtain ⟨C, hC_le, hC_dense, hC_notCore⟩ :=
    exists_dense_ker_not_hasCore (volume : Measure E) hη_meas hv_notMem hg₀D hc₀
  exact ⟨η, C, hη_meas, hC_le, hC_dense, hC_notCore⟩

/-- **Repaired Lemma 3.3 (graph-norm density characterization)**: for a measurable multiplier
`η : α → ℂ` and a subspace `C ≤ dom(M_η)`, `C` is a core of `M_η = l2MultOp μ η` if and only
if `C` is dense in `dom(M_η)` with respect to the graph norm `‖f‖₂ + ‖η f‖₂`. -/
theorem l2MultOp_hasCore_iff_graph_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {η : α → ℂ} (hη : AEMeasurable η μ) {C : Submodule ℂ (Lp ℂ 2 μ)}
    (hC : C ≤ (l2MultOp μ η).domain) :
    (l2MultOp μ η).HasCore C ↔
      ∀ f ∈ (l2MultOp μ η).domain, ∀ ε : ℝ, 0 < ε →
        ∃ g ∈ C, ∀ (hf : f ∈ (l2MultOp μ η).domain) (hg : g ∈ (l2MultOp μ η).domain),
          ‖f - g‖ < ε ∧ ‖l2MultOp μ η ⟨f, hf⟩ - l2MultOp μ η ⟨g, hg⟩‖ < ε := by
  constructor
  · intro hcore f hf ε hε
    have hmem : (f, l2MultOp μ η ⟨f, hf⟩) ∈
        closure (((l2MultOp μ η).domRestrict C).graph : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)) := by
      have hsub := hcore.graph_subset_of_isClosed isClosed_closure subset_closure
      exact hsub ((l2MultOp μ η).mem_graph ⟨f, hf⟩)
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨p, hp_mem, hp_dist⟩ := hmem ε hε
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp_mem
    obtain ⟨⟨g, hg_inf⟩, hgp1, hgp2⟩ := hp_mem
    have hgC : g ∈ C := (Submodule.mem_inf.mp hg_inf).1
    refine ⟨g, hgC, fun hf' hg' ↦ ?_⟩
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hp_dist
    have hmax := max_lt_iff.mp hp_dist
    have h1 : ‖f - g‖ < ε := by
      have hEq : (g : Lp ℂ 2 μ) = p.1 := hgp1
      rw [hEq]; exact hmax.1
    have h2 : ‖l2MultOp μ η ⟨f, hf⟩ - ((l2MultOp μ η).domRestrict C) ⟨g, hg_inf⟩‖ < ε := by
      have hEq : (((l2MultOp μ η).domRestrict C) ⟨g, hg_inf⟩ : Lp ℂ 2 μ) = p.2 := hgp2
      rw [hEq]; exact hmax.2
    exact ⟨h1, h2⟩
  · intro happrox
    refine ((l2MultOp_isClosed hη).hasCore_iff_graph_subset_closure hC).mpr ?_
    rintro ⟨f₀, y⟩ hfy
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hfy
    obtain ⟨⟨f, hf⟩, hfp1, hfp2⟩ := hfy
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hgC, hbound⟩ := happrox f hf ε hε
    have hgD : g ∈ (l2MultOp μ η).domain := hC hgC
    refine ⟨(g, l2MultOp μ η ⟨g, hgD⟩), ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨⟨g, Submodule.mem_inf.mpr ⟨hgC, hgD⟩⟩, rfl, rfl⟩
    · rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      have h1 : ‖f - g‖ < ε := (hbound hf hgD).1
      have h2 : ‖l2MultOp μ η ⟨f, hf⟩ - l2MultOp μ η ⟨g, hgD⟩‖ < ε := (hbound hf hgD).2
      have hfEq : (f : Lp ℂ 2 μ) = (f₀, y).1 := hfp1
      have hyEq : (l2MultOp μ η ⟨f, hf⟩ : Lp ℂ 2 μ) = (f₀, y).2 := hfp2
      rw [← hfEq, ← hyEq]
      exact max_lt h1 h2

/-- **Repaired Lemma 3.3 (exhaustion / localization core criterion)**: if `A_k` exhausts `α`
a.e. and every `f_k ∈ L²(μ)` supported in `A_k` can be `L²`-approximated by elements `g ∈ C`
supported in a set `B_k` on which `η` is a.e. bounded, then `C` is a core of `l2MultOp μ η`. -/
theorem l2MultOp_hasCore_of_annular_approx {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {η : α → ℂ} (hη : AEMeasurable η μ) {C : Submodule ℂ (Lp ℂ 2 μ)}
    (hC : C ≤ (l2MultOp μ η).domain)
    (A B : ℕ → Set α) (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_exhaust : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∈ A k)
    (hB_bdd : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, x ∈ A k ∪ B k → ‖η x‖ ≤ M)
    (h_approx : ∀ k (f : Lp ℂ 2 μ), (∀ᵐ x ∂μ, x ∉ A k → f x = 0) →
      ∀ δ : ℝ, 0 < δ → ∃ g ∈ C, (∀ᵐ x ∂μ, x ∉ B k → g x = 0) ∧ ‖f - g‖ < δ) :
    (l2MultOp μ η).HasCore C := by
  rw [l2MultOp_hasCore_iff_graph_subset hη hC]
  intro f hf ε hε
  let fk : ℕ → Lp ℂ 2 μ := fun k ↦
    ((Lp.memLp f).indicator (hA_meas k).nullMeasurableSet).toLp ((A k).indicator (f : α → ℂ))
  have hfk_dom : ∀ k, fk k ∈ (l2MultOp μ η).domain := by
    intro k
    rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
    have hηf : MemLp (fun x ↦ η x * (f : α → ℂ) x) 2 μ :=
      (mem_l2MultOpDomain_iff μ η f).mp (l2MultOp_domain μ η ▸ hf)
    exact MemLp.mono' (f := fun x ↦ η x * (fk k : α → ℂ) x)
      (g := fun x ↦ (1 : ℝ) • ‖η x * (f : α → ℂ) x‖) (hηf.norm.const_mul (1 : ℝ))
      (hη.mul (Lp.aestronglyMeasurable (fk k)).aemeasurable).aestronglyMeasurable (by
        filter_upwards [((Lp.memLp f).indicator (hA_meas k).nullMeasurableSet).coeFn_toLp]
          with x hx
        rw [hx, smul_eq_mul, one_mul, norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (η x))
        by_cases hxA : x ∈ A k <;> simp [hxA])
  have hlim1 : Tendsto fk atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hlim : Tendsto (fun k ↦ eLpNorm ((A k).indicator (f : α → ℂ) - (f : α → ℂ)) 2 μ)
        atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
        (Eventually.of_forall fun k ↦ (Lp.aestronglyMeasurable f).indicator (hA_meas k))
        (Lp.memLp f) (C := 1) ?_ ?_
      · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_
        simp only [ENNReal.coe_one, one_mul]
        by_cases hx : x ∈ A k <;> simp [hx]
      · filter_upwards [hA_exhaust] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx] with k hk
        exact (Set.indicator_of_mem hk (f : α → ℂ)).symm
    refine hlim.congr fun k ↦ eLpNorm_congr_ae ?_
    exact (((Lp.memLp f).indicator (hA_meas k).nullMeasurableSet).coeFn_toLp.sub
      EventuallyEq.rfl).symm
  have hlim2 : Tendsto (fun k ↦ l2MultOp μ η ⟨fk k, hfk_dom k⟩) atTop
      (𝓝 (l2MultOp μ η ⟨f, hf⟩)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hηf : MemLp (fun x ↦ η x * (f : α → ℂ) x) 2 μ :=
      (mem_l2MultOpDomain_iff μ η f).mp (l2MultOp_domain μ η ▸ hf)
    have hlim : Tendsto (fun k ↦
        eLpNorm ((fun x ↦ η x * (fk k : α → ℂ) x) - (fun x ↦ η x * (f : α → ℂ) x)) 2 μ)
        atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
        (Eventually.of_forall fun k ↦
          (hη.mul (Lp.aestronglyMeasurable (fk k)).aemeasurable).aestronglyMeasurable)
        hηf (C := 1) ?_ ?_
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards
          [((Lp.memLp f).indicator (hA_meas k).nullMeasurableSet).coeFn_toLp] with x hx
        rw [hx]
        simp only [ENNReal.coe_one, one_mul, ← mul_sub, eNorm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hxA : x ∈ A k <;> simp [hxA]
      · filter_upwards [ae_all_iff.mpr fun k ↦
            ((Lp.memLp f).indicator (hA_meas k).nullMeasurableSet).coeFn_toLp,
          hA_exhaust] with x hfkx hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx] with k hk
        rw [hfkx k, Set.indicator_of_mem hk]
    refine hlim.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [l2MultOp_apply_ae μ η ⟨fk k, hfk_dom k⟩, l2MultOp_apply_ae μ η ⟨f, hf⟩]
      with x h1 h2
    simp only [Pi.sub_apply, h1, h2]
  obtain ⟨k, hk1_ball, hk2_ball⟩ :=
    ((hlim1.eventually (Metric.ball_mem_nhds f (half_pos hε))).and
      (hlim2.eventually (Metric.ball_mem_nhds (l2MultOp μ η ⟨f, hf⟩) (half_pos hε)))).exists
  have hk1 : ‖f - fk k‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hk1_ball
  have hk2 : ‖l2MultOp μ η ⟨f, hf⟩ - l2MultOp μ η ⟨fk k, hfk_dom k⟩‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hk2_ball
  obtain ⟨M, hM0, hMB⟩ := hB_bdd k
  let δ : ℝ := (ε / 2) / (M + 1)
  have hδ : 0 < δ := by positivity
  have hfk_supp : ∀ᵐ x ∂μ, x ∉ A k → (fk k : α → ℂ) x = 0 := by
    filter_upwards
      [((Lp.memLp f).indicator (hA_meas k).nullMeasurableSet).coeFn_toLp] with x hx hxA
    rw [hx, Set.indicator_of_notMem hxA]
  obtain ⟨g, hgC, hgB, hfg_norm⟩ := h_approx k (fk k) hfk_supp δ hδ
  refine ⟨g, hgC, fun hf' hg' ↦ ⟨?_, ?_⟩⟩
  · have hδ_le : δ ≤ ε / 2 := div_le_self (half_pos hε).le (by linarith)
    calc ‖f - g‖ ≤ ‖f - fk k‖ + ‖fk k - g‖ := norm_sub_le_norm_sub_add_norm_sub f (fk k) g
      _ < ε / 2 + δ := add_lt_add hk1 hfg_norm
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  · have hdiff_le : ‖l2MultOp μ η ⟨fk k, hfk_dom k⟩ - l2MultOp μ η ⟨g, hg'⟩‖ ≤
        M * ‖fk k - g‖ := by
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hM0, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.eLpNorm_ne_top _)) ?_
      rw [← Real.eNorm_eq_ofReal hM0, ← eLpNorm_const_smul M]
      have hae_le : ∀ᵐ x ∂μ,
          ‖((l2MultOp μ η ⟨fk k, hfk_dom k⟩ - l2MultOp μ η ⟨g, hg'⟩ : Lp ℂ 2 μ) : α → ℂ) x‖ ≤
            ‖(M • ((fk k - g : Lp ℂ 2 μ) : α → ℂ)) x‖ := by
        filter_upwards [l2MultOp_apply_ae μ η ⟨fk k, hfk_dom k⟩, l2MultOp_apply_ae μ η ⟨g, hg'⟩,
          hfk_supp, hgB, hMB, Lp.coeFn_sub (fk k) g,
          Lp.coeFn_sub (l2MultOp μ η ⟨fk k, hfk_dom k⟩) (l2MultOp μ η ⟨g, hg'⟩)]
          with x hM1 hM2 hsuppA hsuppB hMx hsub1 hsub2
        rw [hsub2, Pi.sub_apply, hM1, hM2, ← mul_sub, norm_mul, Pi.smul_apply,
          norm_smul, Real.norm_of_nonneg hM0, hsub1, Pi.sub_apply]
        by_cases hxAB : x ∈ A k ∪ B k
        · exact mul_le_mul_of_nonneg_right (hMx hxAB) (norm_nonneg _)
        · have hxA : x ∉ A k := fun h ↦ hxAB (Or.inl h)
          have hxB : x ∉ B k := fun h ↦ hxAB (Or.inr h)
          simp [hsuppA hxA, hsuppB hxB]
      exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_le
    have hdiff_lt : ‖l2MultOp μ η ⟨fk k, hfk_dom k⟩ - l2MultOp μ η ⟨g, hg'⟩‖ < ε / 2 :=
      hdiff_le.trans_lt <| by
        calc M * ‖fk k - g‖ ≤ M * δ := mul_le_mul_of_nonneg_left hfg_norm.le hM0
          _ < ε / 2 := by
              dsimp only [δ]
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < M + 1)]
              nlinarith
    have hfirst : l2MultOp μ η ⟨f, hf'⟩ = l2MultOp μ η ⟨f, hf⟩ := rfl
    rw [hfirst]
    calc ‖l2MultOp μ η ⟨f, hf⟩ - l2MultOp μ η ⟨g, hg'⟩‖
        ≤ ‖l2MultOp μ η ⟨f, hf⟩ - l2MultOp μ η ⟨fk k, hfk_dom k⟩‖ +
            ‖l2MultOp μ η ⟨fk k, hfk_dom k⟩ - l2MultOp μ η ⟨g, hg'⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hk2 hdiff_lt
      _ = ε := add_halves ε

end Lemma33

/-! ### 3. Corollaries 3.4 and 3.5: Cores `C₀^∞(ℝⁿ \ {0})` and `C₀^∞(ℝⁿ)` -/

section Corollary3435

/-- The image of `C₀^∞(ℝⁿ \ {0})` (`𝓓({0}ᶜ, ℂ)`) in `L²(ℝⁿ)`. -/
def testFunctionComplZeroSubmodule (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  carrier := Set.range
    (TestFunction.ambientToLp (n := (⊤ : ℕ∞))
      (Ω := (⟨({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ, isClosed_singleton.isOpen_compl⟩ :
        Opens (EuclideanSpace ℝ (Fin n))))
      (F := ℂ) 2 volume)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ + ψ, map_add _ φ ψ⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    refine ⟨c • φ, Lp.ext ?_⟩
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) (c • φ),
      Lp.coeFn_smul c (TestFunction.ambientToLp (p := 2) (ν := volume) φ),
      TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl

/-- Membership characterization for `testFunctionComplZeroSubmodule`. -/
@[simp, grind =]
theorem mem_testFunctionComplZeroSubmodule_iff {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    f ∈ testFunctionComplZeroSubmodule n ↔
      ∃ φ : 𝓓((⟨({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ, isClosed_singleton.isOpen_compl⟩ :
        Opens (EuclideanSpace ℝ (Fin n))), ℂ),
        TestFunction.ambientToLp 2 volume φ = f :=
  Iff.rfl

/-- Every `φ ∈ 𝓓(ℝⁿ \ {0}, ℂ)` embeds into `testFunctionComplZeroSubmodule n`. -/
theorem ambientToLp_mem_testFunctionComplZeroSubmodule {n : ℕ}
    (φ : 𝓓((⟨({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ, isClosed_singleton.isOpen_compl⟩ :
      Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    TestFunction.ambientToLp 2 volume φ ∈ testFunctionComplZeroSubmodule n :=
  ⟨φ, rfl⟩

/-- **Corollary 3.4 (`main.tex:995–1001`)**: for every `0 < n` and every `α : ℂ`,
`C₀^∞(ℝⁿ \ {0})` (`testFunctionComplZeroSubmodule n`) is a core of the multiplication operator
`l2MultOp volume (laplacianNegPowSymbol n α)` by `|ξ|^{-2α}` on `L²(ℝⁿ)`. -/
theorem hasCore_l2MultOp_laplacianNegPowSymbol_testFunctionComplZero {n : ℕ} (hn : 0 < n)
    (α : ℂ) :
    (l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin n))) (laplacianNegPowSymbol n α)).HasCore
      (testFunctionComplZeroSubmodule n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ω₀ : Opens E := ⟨({0} : Set E)ᶜ, isClosed_singleton.isOpen_compl⟩
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos' hn
  have hη : AEMeasurable (laplacianNegPowSymbol n α) volume :=
    (measurable_laplacianNegPowSymbol n α).aemeasurable
  have hC : testFunctionComplZeroSubmodule n ≤
      (l2MultOp (volume : Measure E) (laplacianNegPowSymbol n α)).domain := by
    rintro _ ⟨φ, rfl⟩
    rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
    have h0_notMem : (0 : E) ∉ tsupport (φ : E → ℂ) := fun h0 ↦ φ.tsupport_subset h0 rfl
    obtain ⟨r, hr0, hr_ball⟩ :=
      Metric.isOpen_iff.mp (isClosed_tsupport (φ : E → ℂ)).isOpen_compl 0 h0_notMem
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
    let R₁ : ℝ := max r R
    have hR₁ : r ≤ R₁ := le_max_left r R
    let C_bd : ℝ := max (r ^ (-2 * α.re)) (R₁ ^ (-2 * α.re))
    have hφ_lp := Lp.memLp (TestFunction.ambientToLp (p := 2) (ν := volume) φ)
    exact MemLp.mono' (f := fun ξ ↦ laplacianNegPowSymbol n α ξ *
        (TestFunction.ambientToLp (p := 2) (ν := volume) φ : E → ℂ) ξ)
      (g := fun ξ ↦ C_bd • ‖(TestFunction.ambientToLp (p := 2) (ν := volume) φ : E → ℂ) ξ‖)
      (hφ_lp.norm.const_mul C_bd)
      (hη.mul (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable (by
        filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with ξ hξ
        rw [hξ, smul_eq_mul, norm_mul]
        by_cases hφξ : φ ξ = 0
        · simp [hφξ]
        · have hmem_supp : ξ ∈ tsupport (φ : E → ℂ) := subset_tsupport _ hφξ
          have hr_le : r ≤ ‖ξ‖ := by
            by_contra hlt; push Not at hlt
            exact hr_ball (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hmem_supp
          have hR0 : ‖ξ‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_supp
          have hR_le : ‖ξ‖ ≤ R₁ := hR0.trans (le_max_right r R)
          have hξ0 : 0 < ‖ξ‖ := hr0.trans_le hr_le
          have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ0
          have hpow : ‖laplacianNegPowSymbol n α ξ‖ ≤ C_bd := by
            rw [norm_laplacianNegPowSymbol n α hξ_ne]
            by_cases hα_le : α.re ≤ 0
            · exact (Real.rpow_le_rpow hξ0.le hR_le (by linarith)).trans (le_max_right _ _)
            · exact (Real.rpow_le_rpow_of_nonpos hr0 hr_le (by linarith)).trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  let A : ℕ → Set E := fun k ↦
    {ξ : E | 1 / ((k : ℝ) + 2) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (k : ℝ) + 2}
  let B : ℕ → Set E := fun k ↦
    {ξ : E | 1 / (4 * ((k : ℝ) + 2)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (k : ℝ) + 4}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hA_exhaust : ∀ᵐ ξ : E ∂volume, ∀ᶠ k in atTop, ξ ∈ A k := by
    have hae0 : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : E)
    filter_upwards [hae0] with ξ hξ
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hξ0
    obtain ⟨K₂, hK₂⟩ := exists_nat_ge ‖ξ‖
    filter_upwards [eventually_ge_atTop (max K₁ K₂)] with k hk
    have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
    have hk2 : K₂ ≤ k := (le_max_right K₁ K₂).trans hk
    refine ⟨?_, ?_⟩
    · have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / ((K₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : K₁ + 1 ≤ k + 2))
      exact h1.trans hK₁.le
    · exact hK₂.trans (by exact_mod_cast (by omega : K₂ ≤ k + 2))
  have hB_bdd : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ξ : E ∂volume, ξ ∈ A k ∪ B k →
      ‖laplacianNegPowSymbol n α ξ‖ ≤ M := by
    intro k
    let r_low : ℝ := 1 / (4 * ((k : ℝ) + 2))
    let r_high : ℝ := (k : ℝ) + 4
    let M : ℝ := max (r_low ^ (-2 * α.re)) (r_high ^ (-2 * α.re))
    have hr_low : 0 < r_low := by positivity
    refine ⟨M, le_trans (Real.rpow_nonneg hr_low.le _) (le_max_left _ _),
      .of_forall fun ξ hξAB ↦ ?_⟩
    have hbounds : r_low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r_high := by
      rcases hξAB with hA | hB
      · refine ⟨?_, hA.2.trans (by linarith)⟩
        have h1 : r_low ≤ 1 / ((k : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact h1.trans hA.1
      · exact hB
    have hξ0 : 0 < ‖ξ‖ := hr_low.trans_le hbounds.1
    have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ0
    rw [norm_laplacianNegPowSymbol n α hξ_ne]
    by_cases hα_le : α.re ≤ 0
    · exact (Real.rpow_le_rpow hξ0.le hbounds.2 (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr_low hbounds.1 (by linarith)).trans (le_max_left _ _)
  refine l2MultOp_hasCore_of_annular_approx hη hC A B hA_meas hA_exhaust hB_bdd
    fun k f hfA δ hδ ↦ ?_
  have hδ2_pos : 0 < δ / 2 := half_pos hδ
  obtain ⟨g₀, hg₀_cs, hg₀_near, hg₀_cont, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hδ2_pos).ne'
  let b_out : ContDiffBump (0 : E) :=
    ⟨(k : ℝ) + 2, (k : ℝ) + 3, by positivity, by linarith⟩
  let b_in : ContDiffBump (0 : E) :=
    ⟨1 / (2 * ((k : ℝ) + 2)), 1 / ((k : ℝ) + 2), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  let χ : E → ℝ := fun ξ ↦ b_out ξ - b_in ξ
  have hχ_cont : Continuous χ := b_out.continuous.sub b_in.continuous
  have hχ_one : ∀ ξ ∈ A k, χ ξ = 1 := by
    intro ξ hξ
    have h1 : b_out ξ = 1 :=
      b_out.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2)
    have h2 : b_in ξ = 0 := b_in.zero_of_le_dist <| by
      dsimp only [b_in]; simpa [dist_zero_right] using hξ.1
    dsimp only [χ]; linarith
  have hχ_bounds : ∀ ξ : E, 0 ≤ χ ξ ∧ χ ξ ≤ 1 := by
    intro ξ
    by_cases h_in : ‖ξ‖ < 1 / ((k : ℝ) + 2)
    · have hout1 : b_out ξ = 1 := b_out.one_of_mem_closedBall <| by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle1 : 1 / ((k : ℝ) + 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        dsimp only [b_out]; linarith
      dsimp only [χ]; rw [hout1]
      exact ⟨sub_nonneg.mpr b_in.le_one, sub_le_self 1 b_in.nonneg⟩
    · have hin0 : b_in ξ = 0 := b_in.zero_of_le_dist <| by
        dsimp only [b_in]; simpa [dist_zero_right, not_lt] using h_in
      dsimp only [χ]; rw [hin0, sub_zero]
      exact ⟨b_out.nonneg, b_out.le_one⟩
  let K_k : Set E :=
    {ξ : E | 1 / (2 * ((k : ℝ) + 2)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (k : ℝ) + 3}
  have hKk_closed : IsClosed K_k :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKk_compact : IsCompact K_k :=
    (isCompact_closedBall (0 : E) ((k : ℝ) + 3)).of_isClosed_subset hKk_closed fun ξ hξ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2
  let g₁ : E → ℂ := fun ξ ↦ (χ ξ : ℂ) * g₀ ξ
  have hg₁_cont : Continuous g₁ := (Complex.continuous_ofReal.comp hχ_cont).mul hg₀_cont
  have hg₁_supp : tsupport g₁ ⊆ K_k := by
    refine closure_minimal (fun ξ hξ ↦ ?_) hKk_closed
    rw [Function.mem_support] at hξ
    by_contra hnot
    have hχ0 : χ ξ = 0 := by
      rcases not_and_or.mp hnot with hlt | hgt
      · push Not at hlt
        have hout1 : b_out ξ = 1 := b_out.one_of_mem_closedBall <| by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hle1 : 1 / (2 * ((k : ℝ) + 2)) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          dsimp only [b_out]; linarith
        have hin1 : b_in ξ = 1 := b_in.one_of_mem_closedBall <| by
          simpa [Metric.mem_closedBall, dist_zero_right, b_in] using hlt.le
        dsimp only [χ]; linarith
      · push Not at hgt
        have hout0 : b_out ξ = 0 :=
          b_out.zero_of_le_dist (by simpa [dist_zero_right, b_out] using hgt.le)
        have hin0 : b_in ξ = 0 := b_in.zero_of_le_dist <| by
          rw [dist_zero_right]
          have hle1 : 1 / ((k : ℝ) + 2) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          dsimp only [b_in]; linarith
        dsimp only [χ]; linarith
    exact hξ (by simp [g₁, hχ0])
  let r₀ : ℝ := 1 / (8 * ((k : ℝ) + 2))
  have hr₀ : 0 < r₀ := by positivity
  have hKk_ne : K_k.Nonempty := by
    have : Nonempty (Fin n) := Nonempty.intro ⟨0, hn⟩
    have hnorm1 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by
      rw [show EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) =
          PiLp.single 2 (⟨0, hn⟩ : Fin n) (1 : ℝ) from rfl,
        PiLp.norm_single, Real.norm_eq_abs, abs_one]
    refine ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), ?_, ?_⟩
    · rw [hnorm1]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    · rw [hnorm1]; linarith
  have hthick_sub_B : Metric.cthickening r₀ K_k ⊆ B k := by
    intro ξ hξ
    rw [Metric.mem_cthickening_iff] at hξ
    have h_lt : Metric.infEDist ξ K_k < ENNReal.ofReal (r₀ + r₀ / 2) :=
      lt_of_le_of_lt hξ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    obtain ⟨y, hyK, hed⟩ := Metric.infEDist_lt_iff.mp h_lt
    have hdist : ‖ξ - y‖ < r₀ + r₀ / 2 := by
      rw [← dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff (by positivity), ← edist_dist]
      exact hed
    have hy1 : 1 / (2 * ((k : ℝ) + 2)) ≤ ‖y‖ := hyK.1
    have hy2 : ‖y‖ ≤ (k : ℝ) + 3 := hyK.2
    refine ⟨?_, ?_⟩
    · have htri : ‖y‖ - ‖ξ - y‖ ≤ ‖ξ‖ := by
        have h := norm_sub_norm_le y (y - ξ)
        rw [sub_sub_self, norm_sub_rev] at h; exact h
      have h1 : 1 / (2 * ((k : ℝ) + 2)) - (r₀ + r₀ / 2) = 5 / (16 * ((k : ℝ) + 2)) := by
        dsimp only [r₀]; field_simp; ring
      have h1' : 1 / (4 * ((k : ℝ) + 2)) ≤ 5 / (16 * ((k : ℝ) + 2)) := by
        rw [show 1 / (4 * ((k : ℝ) + 2)) = 4 / (16 * ((k : ℝ) + 2)) by field_simp; ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    · have htri : ‖ξ‖ ≤ ‖y‖ + ‖ξ - y‖ := by simpa using norm_add_le y (ξ - y)
      have h2 : r₀ + r₀ / 2 ≤ 1 := by
        dsimp only [r₀]
        rw [show 1 / (8 * ((k : ℝ) + 2)) + 1 / (8 * ((k : ℝ) + 2)) / 2 =
          3 / (16 * ((k : ℝ) + 2)) by field_simp; ring]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
  have hthick_sub_Ω : Metric.cthickening r₀ K_k ⊆ (Ω₀ : Set E) := fun ξ hξ h0 ↦ by
    have hB := hthick_sub_B hξ
    rw [Set.mem_singleton_iff.mp h0] at hB
    have h0norm : (0 : ℝ) < 1 / (4 * ((k : ℝ) + 2)) := by positivity
    have hle := hB.1; simp only [norm_zero] at hle; linarith
  have hBk_fin : volume (B k) < ⊤ :=
    lt_of_le_of_lt (measure_mono (s := B k) (t := Metric.closedBall (0 : E) ((k : ℝ) + 4))
      fun ξ hξ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2)
      measure_closedBall_lt_top
  let M_vol : ℝ := ENNReal.toReal (volume (B k) ^ (1 / 2 : ℝ))
  let ε_unif : ℝ := (δ / 2) / (M_vol + 1)
  have hε_unif : 0 < ε_unif := by positivity
  obtain ⟨φ, hφ_supp, hφ_unif⟩ :=
    hg₁_cont.exists_testFunction_dist_le (Ω := Ω₀) hKk_compact hg₁_supp hr₀ hthick_sub_Ω hε_unif
  refine ⟨TestFunction.ambientToLp 2 volume φ, ambientToLp_mem_testFunctionComplZeroSubmodule φ,
    ?_, ?_⟩
  · filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with ξ hξ hxB
    rw [hξ]
    by_contra hne
    exact hxB (hthick_sub_B (hφ_supp (subset_tsupport _ hne)))
  · have hae_fg₁ : ∀ᵐ ξ : E ∂volume,
        ‖((f : E → ℂ) - g₁) ξ‖ ≤ ‖((f : E → ℂ) - g₀) ξ‖ := by
      filter_upwards [hfA] with ξ hξA
      rw [Pi.sub_apply, Pi.sub_apply]
      by_cases hA : ξ ∈ A k
      · dsimp only [g₁]
        rw [hχ_one ξ hA, Complex.ofReal_one, one_mul]
      · have hf0 : (f : E → ℂ) ξ = 0 := hξA hA
        dsimp only [g₁]
        rw [hf0, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hχ_bounds ξ).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bounds ξ).2
    have h_fg₁ : eLpNorm ((f : E → ℂ) - g₁) 2 volume ≤ ENNReal.ofReal (δ / 2) :=
      (eLpNorm_mono_ae ((Lp.aestronglyMeasurable f).sub hg₁_cont.aestronglyMeasurable)
        hae_fg₁).trans hg₀_near
    have hBk_meas : MeasurableSet (B k) :=
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).measurableSet
    have h_g₁φ : eLpNorm (g₁ - (φ : E → ℂ)) 2 volume < ENNReal.ofReal (δ / 2) := by
      have hdom : ∀ ξ : E, ‖(g₁ - (φ : E → ℂ)) ξ‖ ≤
          ‖((B k).indicator (fun _ ↦ (ε_unif : ℂ))) ξ‖ := by
        intro ξ
        rw [Pi.sub_apply]
        by_cases hxB : ξ ∈ B k
        · rw [Set.indicator_of_mem hxB, Complex.norm_real, Real.norm_of_nonneg hε_unif.le]
          have h := hφ_unif ξ
          rw [dist_eq_norm, norm_sub_rev] at h
          exact h
        · rw [Set.indicator_of_notMem hxB, norm_zero]
          have h1 : g₁ ξ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            hxB (hthick_sub_B (Metric.self_subset_cthickening K_k (hg₁_supp h)))
          have h2 : (φ : E → ℂ) ξ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            hxB (hthick_sub_B (hφ_supp h))
          simp [h1, h2]
      calc eLpNorm (g₁ - (φ : E → ℂ)) 2 volume
          ≤ eLpNorm ((B k).indicator (fun _ ↦ (ε_unif : ℂ))) 2 volume :=
            eLpNorm_mono_ae
              (hg₁_cont.aestronglyMeasurable.sub φ.continuous.aestronglyMeasurable)
              (Eventually.of_forall hdom)
        _ = ENNReal.ofReal ε_unif * volume (B k) ^ (1 / 2 : ℝ) := by
            rw [eLpNorm_indicator_const hBk_meas.nullMeasurableSet (by norm_num) (by norm_num),
              ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hε_unif.le]
            norm_num
        _ < ENNReal.ofReal (δ / 2) := by
            have hvol_ne : volume (B k) ^ (1 / 2 : ℝ) ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBk_fin.ne
            rw [← ENNReal.ofReal_toReal hvol_ne, ← ENNReal.ofReal_mul hε_unif.le,
              ENNReal.ofReal_lt_ofReal_iff (by positivity)]
            dsimp only [ε_unif, M_vol]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [ENNReal.toReal_nonneg (a := volume (B k) ^ (1 / 2 : ℝ))]
    have h_tot : eLpNorm ((f : E → ℂ) - (TestFunction.ambientToLp 2 volume φ : E → ℂ)) 2 volume <
        ENNReal.ofReal δ := by
      have hae : ((f : E → ℂ) - (TestFunction.ambientToLp 2 volume φ : E → ℂ)) =ᵐ[volume]
          ((f : E → ℂ) - g₁) + (g₁ - (φ : E → ℂ)) := by
        filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with ξ hξ
        dsimp only [Pi.sub_apply, Pi.add_apply]; rw [hξ]; ring
      rw [eLpNorm_congr_ae hae]
      calc eLpNorm (((f : E → ℂ) - g₁) + (g₁ - (φ : E → ℂ))) 2 volume
          ≤ eLpNorm ((f : E → ℂ) - g₁) 2 volume + eLpNorm (g₁ - (φ : E → ℂ)) 2 volume :=
            eLpNorm_add_le (by norm_num)
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
            ENNReal.add_lt_add_of_le_of_lt (lt_of_le_of_lt h_fg₁ ENNReal.ofReal_lt_top).ne
              h_fg₁ h_g₁φ
        _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hδ2_pos.le hδ2_pos.le, add_halves]
    have ha_ne : eLpNorm ((f : E → ℂ) - (TestFunction.ambientToLp 2 volume φ : E → ℂ)) 2 volume ≠
        ⊤ := by
      rw [← eLpNorm_congr_ae (Lp.coeFn_sub f _)]
      exact (Lp.memLp (f - TestFunction.ambientToLp 2 volume φ)).eLpNorm_ne_top
    rw [Lp.norm_def]
    calc (eLpNorm ((f - TestFunction.ambientToLp 2 volume φ : Lp ℂ 2 volume) : E → ℂ) 2
          volume).toReal
        = (eLpNorm ((f : E → ℂ) - (TestFunction.ambientToLp 2 volume φ : E → ℂ)) 2
            volume).toReal := congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub f _))
      _ < (ENNReal.ofReal δ).toReal :=
          (ENNReal.toReal_lt_toReal ha_ne ENNReal.ofReal_ne_top).mpr h_tot
      _ = δ := ENNReal.toReal_ofReal hδ.le

private lemma hasCore_unitaryConj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (V : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →ₗ.[ℂ] H₁} (hT : T.IsClosed) {S : Submodule ℂ H₁}
    (hcore : T.HasCore S) :
    (LinearPMap.unitaryConj V T).HasCore (S.map V.toLinearEquiv.toLinearMap) := by
  have hdom : S.map V.toLinearEquiv.toLinearMap ≤ (LinearPMap.unitaryConj V T).domain := by
    rintro _ ⟨x, hxS, rfl⟩
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    simpa using hcore.le_domain hxS
  refine (((LinearPMap.isClosed_unitaryConj_iff V T).mpr hT).hasCore_iff_graph_subset_closure
    hdom).mpr ?_
  rintro ⟨y₀, z⟩ hyz
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hyz
  obtain ⟨⟨y, hyD⟩, hyp1, hyp2⟩ := hyz
  have hyT : V.symm y ∈ T.domain := by
    rw [← LinearPMap.mem_unitaryConj_domain_iff]
    exact hyD
  have hmem1 : (V.symm y, T ⟨V.symm y, hyT⟩) ∈
      closure ((T.domRestrict S).graph : Set (H₁ × H₁)) :=
    (hcore.graph_subset_of_isClosed isClosed_closure subset_closure) (T.mem_graph ⟨V.symm y, hyT⟩)
  have hcont : Continuous (Prod.map (V : H₁ → H₂) (V : H₁ → H₂)) :=
    V.continuous.prodMap V.continuous
  have hmem2 := image_closure_subset_closure_image hcont ⟨_, hmem1, rfl⟩
  have heq_pt : Prod.map (V : H₁ → H₂) (V : H₁ → H₂) (V.symm y, T ⟨V.symm y, hyT⟩) =
      (y₀, z) := by
    have hyEq : y = (y₀, z).1 := hyp1
    have hzEq : (LinearPMap.unitaryConj V T ⟨y, hyD⟩ : H₂) = (y₀, z).2 := hyp2
    dsimp only [Prod.map] at hyEq hzEq ⊢
    rw [← hyEq, ← hzEq, LinearPMap.unitaryConj_apply, V.apply_symm_apply]
  rw [heq_pt] at hmem2
  refine closure_mono ?_ hmem2
  rintro _ ⟨⟨x₀, w⟩, hxw, rfl⟩
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hxw ⊢
  obtain ⟨⟨x, hx_inf⟩, hxp1, hxp2⟩ := hxw
  obtain ⟨hxS, hxT⟩ := Submodule.mem_inf.mp hx_inf
  have hVx_inf : V x ∈ ((LinearPMap.unitaryConj V T).domRestrict
      (S.map V.toLinearEquiv.toLinearMap)).domain := by
    refine Submodule.mem_inf.mpr ⟨⟨x, hxS, rfl⟩, ?_⟩
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    simpa using hxT
  refine ⟨⟨V x, hVx_inf⟩, by dsimp [Prod.map]; exact congrArg V hxp1, ?_⟩
  change ((LinearPMap.unitaryConj V T) ⟨V x, (Submodule.mem_inf.mp hVx_inf).2⟩ : H₂) = V w
  rw [LinearPMap.unitaryConj_apply]; congr 1
  exact (congrArg (fun u ↦ (T u : H₁)) (Subtype.ext (V.symm_apply_apply x))).trans hxp2

/-- **Corollary 3.5 (`main.tex:1005–1019`)**: for `0 < n` and `α : ℂ` with
`0 < α.re < n / 4`, `C₀^∞(ℝⁿ)` (`testFunctionSubmodule n`) is an operator core of
`H₀^{-α} = freeLaplacianNegPow n α` on `L²(ℝⁿ)`. -/
theorem hasCore_freeLaplacianNegPow_testFunctionSubmodule {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4) :
    (freeLaplacianNegPow n α).HasCore (testFunctionSubmodule n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let U := MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ
  let M_sym := l2MultOp (volume : Measure E) (laplacianNegPowSymbol n α)
  have h2conj : (2 : ℝ≥0∞).conjExponent = 2 := by
    rw [ENNReal.conjExponent, ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top one_add_one_eq_two.symm,
      inv_one, one_add_one_eq_two]
  have hη : AEMeasurable (laplacianNegPowSymbol n α) volume :=
    (measurable_laplacianNegPowSymbol n α).aemeasurable
  have hcore_freq : M_sym.HasCore (testFunctionComplZeroSubmodule n) :=
    hasCore_l2MultOp_laplacianNegPowSymbol_testFunctionComplZero hn α
  have hcore_conj : (freeLaplacianNegPow n α).HasCore
      ((testFunctionComplZeroSubmodule n).map U.symm.toLinearEquiv.toLinearMap) := by
    rw [freeLaplacianNegPow_def]
    exact hasCore_unitaryConj U.symm (l2MultOp_isClosed hη) hcore_freq
  refine ((isClosed_freeLaplacianNegPow n α).hasCore_iff_graph_subset_closure
    ((testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos hn hα0).mpr
      ⟨hα0, hαn⟩)).mpr ?_
  have hsub1 := hcore_conj.graph_subset_of_isClosed isClosed_closure subset_closure
  refine hsub1.trans (closure_minimal ?_ isClosed_closure)
  rintro ⟨f₀, y⟩ hfy
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hfy
  obtain ⟨⟨f, hf_inf⟩, hfp1, hfp2⟩ := hfy
  obtain ⟨⟨g, ⟨φ, rfl⟩, hgf⟩, hfD⟩ := Submodule.mem_inf.mp hf_inf
  have hf_eq : f = U.symm (TestFunction.ambientToLp 2 volume φ) := hgf.symm
  let φ_s : 𝓢(E, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  let ψ₀ : 𝓢(E, ℂ) := bochnerFourierInvSchwartzCLM n φ_s
  have hψ₀_toLp : ψ₀.toLp 2 volume = f := by
    rw [hf_eq]; apply U.injective; rw [U.apply_symm_apply]
    have hU_eq : U (ψ₀.toLp 2 volume) = (bochnerFourierSchwartzCLM n ψ₀).toLp 2 volume := by
      apply Lp.ext
      refine (bochnerFourierLp_two_eq n (ψ₀.toLp 2 volume)).symm.trans ?_
      rw [bochnerFourierLp_toLp_schwartz n 2 le_rfl ψ₀, h2conj]
    rw [hU_eq]; dsimp only [ψ₀]; rw [bochnerFourierSchwartzCLM_bochnerFourierInvSchwartzCLM]
    apply Lp.ext
    filter_upwards [φ_s.coeFn_toLp 2 volume,
      TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with ξ h1 h2
    rw [h1, h2]; exact HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  let dom_schwartz : ∀ ψ : 𝓢(E, ℂ), ψ.toLp 2 volume ∈ (freeLaplacianNegPow n α).domain :=
    fun ψ ↦ schwartzSubmodule_le_freeLaplacianNegPow_domain hn hαn
      (schwartz_toLp_mem_schwartzSubmodule n ψ)
  let Φ : 𝓢(E, ℂ) → Lp ℂ 2 volume × Lp ℂ 2 volume :=
    fun ψ ↦ (ψ.toLp 2 volume, freeLaplacianNegPow n α ⟨ψ.toLp 2 volume, dom_schwartz ψ⟩)
  have hΦ_cont : Continuous Φ := by
    refine Continuous.prodMk (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous ?_
    have hU_emb : IsInducing (U : Lp ℂ 2 volume → Lp ℂ 2 volume) := U.toHomeomorph.isInducing
    rw [hU_emb.continuous_iff]
    let M_schwartz : 𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ 2 volume :=
      { toFun F := (memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F).toLp _
        map_add' F₁ F₂ := by
          apply Lp.ext
          filter_upwards
            [(memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn (F₁ + F₂)).coeFn_toLp,
            Lp.coeFn_add
              ((memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F₁).toLp _)
              ((memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F₂).toLp _),
            (memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F₁).coeFn_toLp,
            (memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F₂).coeFn_toLp]
            with ξ h12 hadd h1 h2
          rw [h12, hadd, Pi.add_apply, h1, h2, add_apply, mul_add]
        map_smul' c F := by
          apply Lp.ext
          filter_upwards
            [(memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn (c • F)).coeFn_toLp,
            Lp.coeFn_smul c
              ((memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F).toLp _),
            (memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F).coeFn_toLp]
            with ξ hc hsmul h1
          rw [RingHom.id_apply, hc, hsmul, Pi.smul_apply, h1, smul_apply, smul_eq_mul, smul_eq_mul]
          ring }
    have hM_cont : Continuous M_schwartz := by
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ)
        (norm_withSeminorms ℂ (Lp ℂ 2 volume)) M_schwartz fun _ ↦ ?_
      obtain ⟨k_hi, C_tot, hC_tot0, hbd⟩ :=
        integrable_and_integral_sq_laplacianNegPowSymbol_mul_schwartz_le hn hαn
      let s : Finset (ℕ × ℕ) := Finset.Iic (k_hi, 0)
      refine ⟨s, (⟨C_tot, hC_tot0⟩ : ℝ≥0), fun F ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm]
      let S_F : ℝ := s.sup (schwartzSeminormFamily ℂ E ℂ) F
      have hSF0 : 0 ≤ S_F := apply_nonneg _ _
      have hnorm_sq : ‖M_schwartz F‖ ^ 2 ≤ C_tot ^ 2 * S_F ^ 2 := by
        have h1 : ((‖M_schwartz F‖ ^ 2 : ℝ) : ℂ) = ⟪M_schwartz F, M_schwartz F⟫_ℂ := by
          exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (M_schwartz F)).symm
        rw [MeasureTheory.L2.inner_def] at h1
        have h2 : ∫ ξ : E, ⟪(M_schwartz F : E → ℂ) ξ, (M_schwartz F : E → ℂ) ξ⟫_ℂ =
            ((∫ ξ : E, ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          refine integral_congr_ae
            ((memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn F).coeFn_toLp.mono
              fun ξ hξ ↦ ?_)
          dsimp only [M_schwartz, LinearMap.coe_mk, AddHom.coe_mk]; rw [hξ]
          exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (laplacianNegPowSymbol n α ξ * F ξ)
        rw [Complex.ofReal_injective (h1.trans h2)]
        exact (hbd F).2
      calc ‖M_schwartz F‖ = Real.sqrt (‖M_schwartz F‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (C_tot ^ 2 * S_F ^ 2) := Real.sqrt_le_sqrt hnorm_sq
        _ = C_tot * S_F := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_tot0, Real.sqrt_sq hSF0]
    have hcomp_eq : (fun ψ : 𝓢(E, ℂ) ↦
        U (freeLaplacianNegPow n α ⟨ψ.toLp 2 volume, dom_schwartz ψ⟩)) =
        fun ψ ↦ M_schwartz (bochnerFourierSchwartzCLM n ψ) := by
      ext1 ψ
      have hdom_F : U (ψ.toLp 2 volume) ∈ M_sym.domain := by
        rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
        have hF2 := schwartzSubmodule_le_freeLaplacianNegPow_domain hn hαn
          (schwartz_toLp_mem_schwartzSubmodule n ψ)
        rw [mem_freeLaplacianNegPow_domain_iff] at hF2
        exact hF2
      have hU_eq : U (freeLaplacianNegPow n α ⟨ψ.toLp 2 volume, dom_schwartz ψ⟩) =
          M_sym ⟨U (ψ.toLp 2 volume), hdom_F⟩ := by
        have hdom_conj : ψ.toLp 2 volume ∈ (LinearPMap.unitaryConj U.symm M_sym).domain := by
          rw [LinearPMap.mem_unitaryConj_domain_iff]; simpa [U] using hdom_F
        have hcongr : ∀ (S T : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
            (hST : S = T) (x : Lp ℂ 2 (volume : Measure E)) (hxS : x ∈ S.domain)
            (hxT : x ∈ T.domain), S ⟨x, hxS⟩ = T ⟨x, hxT⟩ := by rintro S _ rfl x hxS hxT; rfl
        have hconj : LinearPMap.unitaryConj U.symm M_sym ⟨ψ.toLp 2 volume, hdom_conj⟩ =
            freeLaplacianNegPow n α ⟨ψ.toLp 2 volume, dom_schwartz ψ⟩ :=
          hcongr _ _ (freeLaplacianNegPow_def n α).symm _ _ _
        rw [← hconj, LinearPMap.unitaryConj_apply, U.apply_symm_apply]; simp
      rw [hU_eq]; apply Lp.ext
      filter_upwards [l2MultOp_apply_ae volume (laplacianNegPowSymbol n α)
          ⟨U (ψ.toLp 2 volume), hdom_F⟩,
        (memLp_laplacianNegPowSymbol_mul_schwartz_of_re_lt hn hαn
          (bochnerFourierSchwartzCLM n ψ)).coeFn_toLp,
        (bochnerFourierSchwartzCLM n ψ).coeFn_toLp 2 volume] with ξ hM hMs hFξ
      dsimp only [M_schwartz, LinearMap.coe_mk, AddHom.coe_mk]; rw [hM, hMs]
      have h1 : U (ψ.toLp 2 volume) = (bochnerFourierSchwartzCLM n ψ).toLp 2 volume := by
        apply Lp.ext
        refine (bochnerFourierLp_two_eq n (ψ.toLp 2 volume)).symm.trans ?_
        rw [bochnerFourierLp_toLp_schwartz n 2 le_rfl ψ, h2conj]
      rw [h1, hFξ]
    change Continuous (fun ψ ↦ U (freeLaplacianNegPow n α ⟨ψ.toLp 2 volume, dom_schwartz ψ⟩))
    rw [hcomp_eq]; exact hM_cont.comp (bochnerFourierSchwartzCLM n).continuous
  have hmem_cl : ψ₀ ∈ closure {ψ : 𝓢(E, ℂ) | HasCompactSupport (ψ : E → ℂ)} :=
    SchwartzMap.dense_hasCompactSupport ψ₀
  have himg_cl := image_closure_subset_closure_image hΦ_cont ⟨ψ₀, hmem_cl, rfl⟩
  have hΦ_ψ₀ : Φ ψ₀ = (f₀, y) := by
    have hfEq : f = f₀ := hfp1
    have hyEq : (freeLaplacianNegPow n α ⟨f, hfD⟩ : Lp ℂ 2 volume) = y := hfp2
    change (ψ₀.toLp 2 volume, freeLaplacianNegPow n α ⟨ψ₀.toLp 2 volume, dom_schwartz ψ₀⟩) = (f₀, y)
    rw [← hfEq, ← hyEq]
    exact Prod.ext hψ₀_toLp
      (congrArg (fun x ↦ (freeLaplacianNegPow n α x : Lp ℂ 2 volume)) (Subtype.ext hψ₀_toLp))
  rw [hΦ_ψ₀] at himg_cl; refine closure_mono ?_ himg_cl
  rintro _ ⟨ψ, hψ_cs, rfl⟩; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
  have hψ_test : ψ.toLp 2 volume ∈ testFunctionSubmodule n := by
    let φ_test : 𝓓((⊤ : Opens E), ℂ) := ⟨(ψ : E → ℂ), ψ.smooth ⊤, hψ_cs, fun _ _ ↦ Set.mem_univ _⟩
    refine ⟨φ_test, ?_⟩; apply Lp.ext
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ_test,
      ψ.coeFn_toLp 2 volume] with x h1 h2; rw [h1, h2]; rfl
  refine ⟨⟨ψ.toLp 2 volume, Submodule.mem_inf.mpr ⟨hψ_test, dom_schwartz ψ⟩⟩, rfl, rfl⟩

end Corollary3435
end Papers.arxiv_2311_05095
end
