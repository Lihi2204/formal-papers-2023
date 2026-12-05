module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Periodic Singular System and Cobos–Kühn–Sickel Exact Approximation Numbers

Construct the nonincreasing eigenvalue rearrangement $\{\lambda_{k,d}\}_{k \ge 1}$ of
$\{\omega(\mathbf{k})^{-2}\}_{\mathbf{k} \in \mathbb{Z}^d}$, evaluate the reproducing kernel
diagonal norm $\|K_d^\omega\|_\infty$, build the singular system of $\mathrm{APP}_{2,d}$ with
Christoffel sum $N_{\mathrm{vol}}(m, \mathbf{x}) = m$ and Nikolskii constant
$N_{\mathrm{vol}}(m) = m$, and prove the Cobos–Kühn–Sickel (`[CKS, Theorem 3.4]`) exact formula
$$e(n, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}) = a_{n+1}(\mathrm{APP}_{\infty, d})
  = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}.$$

## Main declarations

* `Papers.arxiv_2304_14748.periodicModeEquiv`, `periodicEigenvalue`,
  `periodicEigenvalue_pos`, `periodicEigenvalue_antitone`, `summable_periodicEigenvalue`,
  `tsum_periodicEigenvalue`: nonincreasing rearrangement of $\{\omega(\mathbf{k})^{-2}\}$.
* `Papers.arxiv_2304_14748.kernelSupNorm_periodicSobolevSpace`: exact reproducing kernel
  supremum norm $\|K_d^\omega\|_\infty = (\sum_{\mathbf{k}} \omega(\mathbf{k})^{-2})^{1/2}$.
* `Papers.arxiv_2304_14748.periodicBasis`, `periodicSingularSystem`,
  `christoffelAt_periodicSingularSystem`, `christoffelSup_periodicSingularSystem`: orthonormal
  eigenbasis, singular decomposition of $\mathrm{APP}_{2,d}$, and Nikolskii constant $m$.
* `Papers.arxiv_2304_14748.approxNumber_periodicEmbeddingInfty`,
  `minWorstCaseErr_all_periodicEmbeddingInfty`, `initialErr_periodicEmbeddingInfty`,
  `initialErr_periodicEmbeddingInfty_pos`: Cobos–Kühn–Sickel exact approximation numbers and
  initial error for $\mathrm{APP}_{\infty, d}$.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 2, Subsection 2.2):
* `periodicModeEquiv`, `periodicEigenvalue`, `periodicEigenvalue_pos`,
  `periodicEigenvalue_antitone`, `summable_periodicEigenvalue`, `tsum_periodicEigenvalue`.
* `kernelSupNorm_periodicSobolevSpace`.
* `periodicBasis`, `periodicSingularSystem`, `christoffelAt_periodicSingularSystem`,
  `christoffelSup_periodicSingularSystem`.
* `approxNumber_periodicEmbeddingInfty`, `minWorstCaseErr_all_periodicEmbeddingInfty`,
  `initialErr_periodicEmbeddingInfty`, `initialErr_periodicEmbeddingInfty_pos`
  (`[CKS, Theorem 3.4]`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Cardinal

namespace Papers.arxiv_2304_14748

/-! ### 1. Nonincreasing Eigenvalue Rearrangement (Subsection 2.2) -/

section Rearrangement

private lemma exists_max_inv_sq {d : ℕ} (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    {S : Set (Fin d → ℤ)} (hS : S.Nonempty) :
    ∃ h₀ ∈ S, ∀ h ∈ S, (ω h ^ 2)⁻¹ ≤ (ω h₀ ^ 2)⁻¹ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  set t : ℝ := (ω x₀ ^ 2)⁻¹
  have ht : 0 < t := inv_pos.mpr (hω_pos.out x₀)
  have hfin : {h : Fin d → ℤ | t ≤ (ω h ^ 2)⁻¹}.Finite := by
    have hev : ∀ᶠ h : Fin d → ℤ in cofinite, (ω h ^ 2)⁻¹ < t :=
      hω_sum.out.tendsto_cofinite_zero (Iio_mem_nhds ht)
    simpa [Filter.Eventually, Filter.mem_cofinite, Set.compl_ofPred, not_lt] using hev
  let A : Finset (Fin d → ℤ) := hfin.toFinset.filter (· ∈ S)
  have hx₀A : x₀ ∈ A :=
    Finset.mem_filter.mpr ⟨(Finite.mem_toFinset hfin).mpr (show t ≤ (ω x₀ ^ 2)⁻¹ from le_rfl), hx₀⟩
  obtain ⟨h₀, hh₀A, hh₀max⟩ := Finset.exists_max_image A (fun h ↦ (ω h ^ 2)⁻¹) ⟨x₀, hx₀A⟩
  have hh₀S : h₀ ∈ S := (Finset.mem_filter.mp hh₀A).2
  refine ⟨h₀, hh₀S, fun h hhS ↦ ?_⟩
  by_cases hth : t ≤ (ω h ^ 2)⁻¹
  · exact hh₀max h (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hth, hhS⟩)
  · push Not at hth
    exact le_trans hth.le (hh₀max x₀ hx₀A)

private lemma infinite_mode_index {d : ℕ} (hd : 1 ≤ d) : Infinite (Fin d → ℤ) :=
  Infinite.of_injective _ (Pi.single_injective (M := fun _ : Fin d ↦ ℤ) ⟨0, hd⟩)

private noncomputable def greedyModeStep {d : ℕ} (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (n : ℕ) (prev : ∀ k < n, Fin d → ℤ) : Fin d → ℤ :=
  let V : Finset (Fin d → ℤ) :=
    (Finset.range n).attach.image fun ⟨k, hk⟩ ↦ prev k (Finset.mem_range.mp hk)
  have hne : {h : Fin d → ℤ | h ∉ V}.Nonempty := by
    have : Infinite (Fin d → ℤ) := infinite_mode_index hd
    obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff V.finite_toSet).nonempty
    exact ⟨x, hx.2⟩
  Classical.choose (exists_max_inv_sq ω hne)

private noncomputable def greedyMode {d : ℕ} (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] : ℕ → Fin d → ℤ :=
  WellFounded.fix Nat.lt_wfRel.wf (greedyModeStep hd ω)

private lemma greedyMode_eq_choose {d : ℕ} (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    ∃ (hne : {h : Fin d → ℤ | h ∉ (Finset.range n).attach.image fun ⟨k, _⟩ ↦
      greedyMode hd ω k}.Nonempty),
      greedyMode hd ω n = Classical.choose (exists_max_inv_sq ω hne) := by
  have heq : greedyMode hd ω n = greedyModeStep hd ω n (fun k _ ↦ greedyMode hd ω k) := by
    rw [greedyMode, WellFounded.fix_eq]; rfl
  refine ⟨?_, heq⟩
  have : Infinite (Fin d → ℤ) := infinite_mode_index hd
  obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff
    (((Finset.range n).attach.image fun ⟨k, _⟩ ↦ greedyMode hd ω k).finite_toSet)).nonempty
  exact ⟨x, hx.2⟩

private lemma greedyMode_notMem_of_lt {d : ℕ} (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    {k n : ℕ} (hkn : k < n) : greedyMode hd ω n ≠ greedyMode hd ω k := by
  obtain ⟨hne, heq⟩ := greedyMode_eq_choose hd ω n
  have hspec := (Classical.choose_spec (exists_max_inv_sq ω hne)).1
  rw [heq]
  intro hcontra
  apply hspec
  refine Finset.mem_image.mpr ⟨⟨k, Finset.mem_range.mpr hkn⟩, Finset.mem_attach _ _, ?_⟩
  exact hcontra.symm

private lemma greedyMode_injective {d : ℕ} (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Function.Injective (greedyMode hd ω) := by
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd hmn.symm (greedyMode_notMem_of_lt hd ω hlt)
  · rfl
  · exact absurd hmn (greedyMode_notMem_of_lt hd ω hgt)

private lemma greedyMode_max_spec {d : ℕ} (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (m : ℕ) {h : Fin d → ℤ} (hh : ∀ k < m, h ≠ greedyMode hd ω k) :
    (ω h ^ 2)⁻¹ ≤ (ω (greedyMode hd ω m) ^ 2)⁻¹ := by
  obtain ⟨hne, heq⟩ := greedyMode_eq_choose hd ω m
  have hnotMem : h ∉ (Finset.range m).attach.image fun ⟨k, _⟩ ↦ greedyMode hd ω k := by
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    rintro ⟨k, hkm, hk⟩
    exact hh k hkm hk.symm
  have hspec := (Classical.choose_spec (exists_max_inv_sq ω hne)).2
  rw [heq]
  exact hspec h hnotMem

private lemma greedyMode_surjective {d : ℕ} (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Function.Surjective (greedyMode hd ω) := by
  intro h
  by_contra hnot
  push Not at hnot
  set t : ℝ := (ω h ^ 2)⁻¹
  have ht : 0 < t := inv_pos.mpr (hω_pos.out h)
  have hfin : {x : Fin d → ℤ | t ≤ (ω x ^ 2)⁻¹}.Finite := by
    have hev : ∀ᶠ x : Fin d → ℤ in cofinite, (ω x ^ 2)⁻¹ < t :=
      hω_sum.out.tendsto_cofinite_zero (Iio_mem_nhds ht)
    simpa [Filter.Eventually, Filter.mem_cofinite, Set.compl_ofPred, not_lt] using hev
  have hsub : Set.range (greedyMode hd ω) ⊆ {x : Fin d → ℤ | t ≤ (ω x ^ 2)⁻¹} := by
    rintro _ ⟨m, rfl⟩
    exact greedyMode_max_spec hd ω m fun k _ ↦ (hnot k).symm
  have hinf : (Set.range (greedyMode hd ω)).Infinite :=
    Set.infinite_range_of_injective (greedyMode_injective hd ω)
  exact hinf (hfin.subset hsub)

/-- Bijection `ℕ ≃ (Fin d → ℤ)` ordering the Fourier modes `h` by nonincreasing eigenvalue
`(ω h ^ 2)⁻¹` (0-indexed `k : ℕ` corresponds to `k + 1` in 1-indexed notation). -/
noncomputable def periodicModeEquiv (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    ℕ ≃ (Fin d → ℤ) :=
  Equiv.ofBijective (greedyMode hd ω) ⟨greedyMode_injective hd ω, greedyMode_surjective hd ω⟩

/-- `k`-th rearranged eigenvalue `λ_{k+1, d} = (ω (periodicModeEquiv d hd ω k) ^ 2)⁻¹` of
$\widetilde W = \mathrm{APP}_{2, d}^* \mathrm{APP}_{2, d}$. -/
noncomputable def periodicEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) : ℝ :=
  (ω (periodicModeEquiv d hd ω k) ^ 2)⁻¹

/-- Definitional unfolding of `periodicEigenvalue`. -/
theorem periodicEigenvalue_def (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) :
    periodicEigenvalue d hd ω k = (ω (periodicModeEquiv d hd ω k) ^ 2)⁻¹ := by rfl

/-- Positivity `0 < periodicEigenvalue d hd ω k` for every `k : ℕ`. -/
theorem periodicEigenvalue_pos (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) :
    0 < periodicEigenvalue d hd ω k :=
  inv_pos.mpr (hω_pos.out _)

/-- Nonincreasing ordering `m ≤ n → periodicEigenvalue d hd ω n ≤ periodicEigenvalue d hd ω m`. -/
theorem periodicEigenvalue_antitone (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Antitone (periodicEigenvalue d hd ω) := by
  intro m n hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact greedyMode_max_spec hd ω m fun k hkm ↦
      greedyMode_notMem_of_lt hd ω (lt_trans hkm hlt)

/-- Summability of the rearranged eigenvalues `periodicEigenvalue d hd ω`. -/
theorem summable_periodicEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Summable (periodicEigenvalue d hd ω) :=
  (periodicModeEquiv d hd ω).summable_iff.mpr hω_sum.out

/-- Total trace identity `∑' k, periodicEigenvalue d hd ω k = ∑' h, (ω h ^ 2)⁻¹`. -/
theorem tsum_periodicEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    ∑' k : ℕ, periodicEigenvalue d hd ω k = ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ :=
  (periodicModeEquiv d hd ω).tsum_eq fun h ↦ (ω h ^ 2)⁻¹

end Rearrangement

/-! ### 2. Reproducing Kernel Supremum Norm (Subsection 2.2) -/

section KernelNorm

/-- Reproducing kernel supremum norm `‖K_d^ω‖_∞ = √(∑_{h ∈ ℤ^d} ω(h)^{-2})` of
`PeriodicSobolevSpace d ω`. -/
theorem kernelSupNorm_periodicSobolevSpace (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    kernelSupNorm ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d)) =
      Real.sqrt (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹) := by
  have hdiag : ∀ x : UnitAddTorus (Fin d),
      Real.sqrt ‖RKHS.kernel (PeriodicSobolevSpace d ω) x x‖ =
        Real.sqrt (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹) := by
    intro x
    have hker1 : RKHS.kernel (PeriodicSobolevSpace d ω) x x 1 =
        ((∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum x x, sub_self]
      have hm0 : ∀ h : Fin d → ℤ,
          (((ω h ^ 2 : ℝ) : ℂ)⁻¹) * UnitAddTorus.mFourier h 0 = (((ω h ^ 2)⁻¹ : ℝ) : ℂ) :=
        fun h ↦ by
          have h1 : UnitAddTorus.mFourier h (0 : UnitAddTorus (Fin d)) = 1 := by
            change ∏ i : Fin d, fourier (h i) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
            simp
          rw [h1, mul_one, Complex.ofReal_inv]
      exact (tsum_congr hm0).trans (Complex.ofReal_tsum (fun h ↦ (ω h ^ 2)⁻¹)).symm
    have hnorm_op : ‖RKHS.kernel (PeriodicSobolevSpace d ω) x x‖ =
        ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ := by
      have hnonneg : 0 ≤ ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ :=
        tsum_nonneg fun h ↦ inv_nonneg.mpr (hω_pos.out h).le
      have h1 : ‖RKHS.kernel (PeriodicSobolevSpace d ω) x x 1‖ =
          ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ := by
        rw [hker1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun z ↦ ?_
        have hmap : RKHS.kernel (PeriodicSobolevSpace d ω) x x z =
            z • RKHS.kernel (PeriodicSobolevSpace d ω) x x 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [hmap, norm_smul, h1, mul_comm]
      · rw [← h1]
        simpa using ContinuousLinearMap.le_opNorm
          (RKHS.kernel (PeriodicSobolevSpace d ω) x x) (1 : ℂ)
    rw [hnorm_op]
  rw [kernelSupNorm_def]
  have hrange : (Set.range fun x : UnitAddTorus (Fin d) ↦
      Real.sqrt ‖RKHS.kernel (PeriodicSobolevSpace d ω) x x‖) =
      {Real.sqrt (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹)} := by
    ext r
    simp [hdiag]
  rw [hrange, csSup_singleton]

end KernelNorm

/-! ### 3. Periodic Singular System and Nikolskii Constant (Subsection 2.2) -/

section SingularSystemPeriodic

private lemma inner_smul_fourierMode {d : ℕ} (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)]
    (c : ℂ) (h : Fin d → ℤ) (f : PeriodicSobolevSpace d ω) :
    ⟪c • (UnitAddTorus.WeightedFourierSpace.fourierMode h : PeriodicSobolevSpace d ω), f⟫_ℂ =
      star c * ((ω h ^ 2 : ℝ) : ℂ) * f.coeff h := by
  rw [inner_smul_left, UnitAddTorus.WeightedFourierSpace.inner_fourierMode, mul_assoc,
    RCLike.star_def]

private lemma evalFun_smul_fourierMode {d : ℕ} (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (c : ℂ) (h : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.WeightedFourierSpace.evalFun
        (c • UnitAddTorus.WeightedFourierSpace.fourierMode (r := fun m ↦ ω m ^ 2) h) x =
      c * UnitAddTorus.mFourier h x := by
  rw [UnitAddTorus.WeightedFourierSpace.evalFun_apply]
  simp only [UnitAddTorus.WeightedFourierSpace.coeff_smul, mul_assoc]
  rw [tsum_mul_left, ← UnitAddTorus.WeightedFourierSpace.evalFun_apply,
    ← UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun,
    UnitAddTorus.WeightedFourierSpace.fourierMode_apply]

private noncomputable def periodicBasisVec (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) :
    PeriodicSobolevSpace d ω :=
  ((Real.sqrt (periodicEigenvalue d hd ω k) : ℝ) : ℂ) •
    UnitAddTorus.WeightedFourierSpace.fourierMode (periodicModeEquiv d hd ω k)

private lemma orthonormal_periodicBasisVec (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Orthonormal ℂ (periodicBasisVec d hd ω) := by
  rw [orthonormal_iff_ite]
  intro j k
  unfold periodicBasisVec
  rw [inner_smul_left, UnitAddTorus.WeightedFourierSpace.inner_fourierMode,
    ← mul_assoc, UnitAddTorus.WeightedFourierSpace.coeff_smul,
    UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, Complex.conj_ofReal]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, periodicEigenvalue, mul_one]
    have hpos := hω_pos.out (periodicModeEquiv d hd ω j)
    have hsq : ((Real.sqrt ((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹) : ℝ) : ℂ) *
        ((Real.sqrt ((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹) : ℝ) : ℂ) =
        (((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hpos.le)]
    calc ((Real.sqrt ((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹) : ℝ) : ℂ) *
            ((ω (periodicModeEquiv d hd ω j) ^ 2 : ℝ) : ℂ) *
            ((Real.sqrt ((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹) : ℝ) : ℂ)
        = (((Real.sqrt ((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹) : ℝ) : ℂ) *
            ((Real.sqrt ((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹) : ℝ) : ℂ)) *
            ((ω (periodicModeEquiv d hd ω j) ^ 2 : ℝ) : ℂ) := by ring
      _ = (((ω (periodicModeEquiv d hd ω j) ^ 2)⁻¹ : ℝ) : ℂ) *
            ((ω (periodicModeEquiv d hd ω j) ^ 2 : ℝ) : ℂ) := by rw [hsq]
      _ = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · have hne : periodicModeEquiv d hd ω j ≠ periodicModeEquiv d hd ω k :=
      (periodicModeEquiv d hd ω).injective.ne hjk
    simp [hjk, hne]

private lemma orthogonal_span_periodicBasisVec_eq_bot (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    (Submodule.span ℂ (Set.range (periodicBasisVec d hd ω)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  ext h
  set k : ℕ := (periodicModeEquiv d hd ω).symm h
  have hk : periodicModeEquiv d hd ω k = h := (periodicModeEquiv d hd ω).apply_symm_apply h
  have horth : ⟪periodicBasisVec d hd ω k, f⟫_ℂ = 0 :=
    hf (periodicBasisVec d hd ω k) (Submodule.subset_span ⟨k, rfl⟩)
  unfold periodicBasisVec at horth
  rw [inner_smul_left, UnitAddTorus.WeightedFourierSpace.inner_fourierMode,
    ← mul_assoc, Complex.conj_ofReal, hk] at horth
  have h1 : ((Real.sqrt (periodicEigenvalue d hd ω k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (periodicEigenvalue_pos d hd ω k)).ne'
  have h2 : ((ω h ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hω_pos.out h).ne'
  rcases mul_eq_zero.mp horth with hzero | hcoeff
  · rcases mul_eq_zero.mp hzero with hzero1 | hzero2
    · exact absurd hzero1 h1
    · exact absurd hzero2 h2
  · exact hcoeff

/-- Orthonormal eigenbasis `{e_{k, d}}_{k ∈ ℕ}` of `PeriodicSobolevSpace d ω` ordered by
nonincreasing eigenvalues. -/
noncomputable def periodicBasis (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    HilbertBasis ℕ ℂ (PeriodicSobolevSpace d ω) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_periodicBasisVec d hd ω)
    (orthogonal_span_periodicBasisVec_eq_bot d hd ω)

/-- Explicit formula `periodicBasis d hd ω k = √(λ_{k+1, d}) • fourierMode (e k)`. -/
theorem periodicBasis_apply (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) :
    periodicBasis d hd ω k =
      ((Real.sqrt (periodicEigenvalue d hd ω k) : ℝ) : ℂ) •
        UnitAddTorus.WeightedFourierSpace.fourierMode (periodicModeEquiv d hd ω k) := by
  rw [periodicBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

/-- Canonical singular system `(σ, e, η)` of the periodic embedding
$\mathrm{APP}_{2, d} : H^\omega(\mathbb{T}^d) \to L_2(\mathbb{T}^d)$. -/
noncomputable def periodicSingularSystem (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    SingularSystem ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d)) volume where
  σ := fun k ↦ Real.sqrt (periodicEigenvalue d hd ω k)
  σ_pos := fun k ↦ Real.sqrt_pos.mpr (periodicEigenvalue_pos d hd ω k)
  σ_antitone := fun _ _ hmn ↦ Real.sqrt_le_sqrt (periodicEigenvalue_antitone d hd ω hmn)
  summable_σ_sq := (summable_periodicEigenvalue d hd ω).congr fun k ↦
    (Real.sq_sqrt (periodicEigenvalue_pos d hd ω k).le).symm
  e := periodicBasis d hd ω
  η := fun k x ↦ UnitAddTorus.mFourier (periodicModeEquiv d hd ω k) x
  measurable_η := fun k ↦ (UnitAddTorus.mFourier (periodicModeEquiv d hd ω k)).continuous.measurable
  memLp_η := fun k ↦ MemLp.of_bound
    (UnitAddTorus.mFourier (periodicModeEquiv d hd ω k)).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
  orthonormal_η := by
    have hmem : ∀ k : ℕ, MemLp (fun x ↦ UnitAddTorus.mFourier (periodicModeEquiv d hd ω k) x)
        2 (volume : Measure (UnitAddTorus (Fin d))) := fun k ↦ MemLp.of_bound
      (UnitAddTorus.mFourier (periodicModeEquiv d hd ω k)).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
    have htoLp : ∀ k : ℕ,
        (hmem k).toLp (fun x ↦ UnitAddTorus.mFourier (periodicModeEquiv d hd ω k) x) =
        UnitAddTorus.WeightedFourierSpace.toL2 (d := d) (r := fun h ↦ ω h ^ 2)
          (UnitAddTorus.WeightedFourierSpace.fourierMode (periodicModeEquiv d hd ω k)) := by
      intro k
      rw [Lp.ext_iff]
      have hae1 := (hmem k).coeFn_toLp
      have hae2 := UnitAddTorus.WeightedFourierSpace.toL2_eq_ae_evalFun
        (d := d) (r := fun h ↦ ω h ^ 2)
        (UnitAddTorus.WeightedFourierSpace.fourierMode (periodicModeEquiv d hd ω k))
      filter_upwards [hae1, hae2] with x hx1 hx2
      rw [hx1, hx2, ← UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun,
        UnitAddTorus.WeightedFourierSpace.fourierMode_apply]
    rw [orthonormal_iff_ite]
    intro j k
    rw [htoLp j, htoLp k, UnitAddTorus.WeightedFourierSpace.inner_toL2_eq_tsum]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      rw [tsum_eq_single (periodicModeEquiv d hd ω j)]
      · simp [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
      · intro h hh
        simp [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, hh]
    · simp only [hjk, ↓reduceIte]
      have hzero : ∀ h : Fin d → ℤ,
          star ((UnitAddTorus.WeightedFourierSpace.fourierMode
              (d := d) (r := fun m ↦ ω m ^ 2) (periodicModeEquiv d hd ω j)).coeff h) *
            (UnitAddTorus.WeightedFourierSpace.fourierMode
              (d := d) (r := fun m ↦ ω m ^ 2) (periodicModeEquiv d hd ω k)).coeff h = 0 := by
        intro h
        have hne : periodicModeEquiv d hd ω j ≠ periodicModeEquiv d hd ω k :=
          (periodicModeEquiv d hd ω).injective.ne hjk
        simp only [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
        by_cases h1 : h = periodicModeEquiv d hd ω j
        · subst h1; simp [hne]
        · simp [h1]
      exact (tsum_congr hzero).trans tsum_zero
  e_apply := fun k x ↦ by
    rw [periodicBasis_apply, UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun,
      evalFun_smul_fourierMode]
    rfl

/-- Christoffel sum `N_{vol}(m, x) = m` for `periodicSingularSystem`. -/
theorem christoffelAt_periodicSingularSystem (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (m : ℕ) (x : UnitAddTorus (Fin d)) :
    christoffelAt (periodicSingularSystem d hd ω) m x = (m : ℝ) := by
  rw [christoffelAt_def]
  simp [periodicSingularSystem, norm_mFourier_apply]

/-- Exact Nikolskii constant `N_{vol}(m) = m` for `periodicSingularSystem`. -/
theorem christoffelSup_periodicSingularSystem (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (m : ℕ) :
    christoffelSup (periodicSingularSystem d hd ω) m = (m : ℝ) := by
  rw [christoffelSup_def]
  simp [christoffelAt_periodicSingularSystem]

end SingularSystemPeriodic

/-! ### 4. Cobos–Kühn–Sickel Exact Approximation Numbers (Subsection 2.2) -/

section CKSApprox

/-- Abel summation tail bound: for a summable nonnegative antitone sequence `lam` and weights
`0 ≤ α k ≤ 1` with `∑' k, α k ≤ n`, `∑' k, lam k * α k ≤ ∑ k ∈ Finset.range n, lam k`. -/
theorem abel_tail_bound {lam α : ℕ → ℝ} (n : ℕ)
    (hlam_nonneg : ∀ k, 0 ≤ lam k) (hlam_anti : Antitone lam)
    (hlam_sum : Summable lam)
    (hα_nonneg : ∀ k, 0 ≤ α k) (hα_le_one : ∀ k, α k ≤ 1)
    (hα_sum : Summable α) (hα_tsum : ∑' k : ℕ, α k ≤ (n : ℝ)) :
    ∑' k : ℕ, lam k * α k ≤ ∑ k ∈ Finset.range n, lam k := by
  have hlam_alpha_sum : Summable fun k : ℕ ↦ lam k * α k :=
    hlam_sum.of_nonneg_of_le (fun k ↦ mul_nonneg (hlam_nonneg k) (hα_nonneg k))
      fun k ↦ mul_le_of_le_one_right (hlam_nonneg k) (hα_le_one k)
  have hsplit_la : (∑ k ∈ Finset.range n, lam k * α k) +
      (∑' k : ℕ, lam (k + n) * α (k + n)) = ∑' k : ℕ, lam k * α k :=
    hlam_alpha_sum.sum_add_tsum_nat_add n
  have hsplit_a : (∑ k ∈ Finset.range n, α k) + (∑' k : ℕ, α (k + n)) = ∑' k : ℕ, α k :=
    hα_sum.sum_add_tsum_nat_add n
  have htail_le : ∑' k : ℕ, lam (k + n) * α (k + n) ≤ lam n * ∑' k : ℕ, α (k + n) := by
    rw [← tsum_mul_left]
    refine ((hlam_alpha_sum.comp_injective (add_left_injective n)).tsum_le_tsum (fun k ↦ ?_)
      ((hα_sum.comp_injective (add_left_injective n)).mul_left (lam n)))
    exact mul_le_mul_of_nonneg_right (hlam_anti (Nat.le_add_left n k)) (hα_nonneg (k + n))
  have hhead_ge : lam n * ((n : ℝ) - ∑ k ∈ Finset.range n, α k) ≤
      ∑ k ∈ Finset.range n, lam k * (1 - α k) := by
    have hsum1 : ∑ k ∈ Finset.range n, (1 - α k) = (n : ℝ) - ∑ k ∈ Finset.range n, α k := by
      simp [Finset.sum_sub_distrib]
    rw [← hsum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact mul_le_mul_of_nonneg_right (hlam_anti (Finset.mem_range.mp hk).le)
      (sub_nonneg.mpr (hα_le_one k))
  have hsub_head : ∑ k ∈ Finset.range n, lam k * (1 - α k) =
      (∑ k ∈ Finset.range n, lam k) - ∑ k ∈ Finset.range n, lam k * α k := by
    simp [mul_sub, Finset.sum_sub_distrib]
  have hrem_le : ∑' k : ℕ, α (k + n) ≤ (n : ℝ) - ∑ k ∈ Finset.range n, α k := by linarith
  have hmul_rem : lam n * ∑' k : ℕ, α (k + n) ≤
      lam n * ((n : ℝ) - ∑ k ∈ Finset.range n, α k) :=
    mul_le_mul_of_nonneg_left hrem_le (hlam_nonneg n)
  linarith

private lemma approxNumber_periodicEmbeddingInfty_le (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (n : ℕ) :
    approxNumber ℂ (periodicEmbeddingInfty d ω) n ≤
      Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) := by
  let H := PeriodicSobolevSpace d ω
  let G := C(UnitAddTorus (Fin d), ℂ)
  let S := periodicEmbeddingInfty d ω
  let e := periodicModeEquiv d hd ω
  let B : Finset (Fin d → ℤ) := (Finset.range n).image e
  let R : H →L[ℂ] G := S ∘L UnitAddTorus.WeightedFourierSpace.freqProj B
  have hR_rank : R.rank ≤ n := by
    have hsub : LinearMap.range (R : H →ₗ[ℂ] G) ≤
        Submodule.span ℂ ((fun h ↦ S (UnitAddTorus.WeightedFourierSpace.fourierMode h)) ''
          (B : Set (Fin d → ℤ))) := by
      rintro _ ⟨f, rfl⟩
      have hproj := UnitAddTorus.WeightedFourierSpace.freqProj_eq_sum_fourierMode
        (r := fun h ↦ ω h ^ 2) B f
      change S (UnitAddTorus.WeightedFourierSpace.freqProj B f) ∈ _
      rw [hproj, map_sum]
      refine Submodule.sum_mem _ fun h hh ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, hh, rfl⟩)
    have hcard : #(B : Set (Fin d → ℤ)) ≤ (n : Cardinal) := by
      rw [Finset.coe_sort_coe, Cardinal.mk_fintype, Fintype.card_coe]
      exact_mod_cast Finset.card_image_le.trans (by simp)
    exact (Submodule.rank_mono hsub).trans
      ((rank_span_le _).trans (Cardinal.mk_image_le.trans hcard))
  let tailSum : ℝ := ∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0
  have htail_nonneg : 0 ≤ tailSum := tsum_nonneg fun k ↦ by
    split_ifs
    · exact (periodicEigenvalue_pos d hd ω k).le
    · exact le_rfl
  have htail_summable : Summable fun k : ℕ ↦ if n ≤ k then periodicEigenvalue d hd ω k else 0 :=
    (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
      (fun k ↦ by
        split_ifs
        · exact (periodicEigenvalue_pos d hd ω k).le
        · exact le_rfl)
      (fun k ↦ by
        split_ifs
        · exact le_rfl
        · exact (periodicEigenvalue_pos d hd ω k).le)
  have hnorm : ‖S - R‖ ≤ Real.sqrt tailSum := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr
      fun x ↦ ?_
    have hdiff : (S - R) f x =
        ∑' h : Fin d → ℤ, (f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h *
          UnitAddTorus.mFourier h x := by
      change S f x - S (UnitAddTorus.WeightedFourierSpace.freqProj B f) x = _
      rw [← ContinuousMap.sub_apply, ← map_sub, periodicEmbeddingInfty_apply,
        UnitAddTorus.WeightedFourierSpace.evalFun_apply]
    rw [hdiff]
    have h1 : ‖∑' h : Fin d → ℤ, (f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h *
        UnitAddTorus.mFourier h x‖ ≤
        ∑' h : Fin d → ℤ, ‖(f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h‖ := by
      refine (norm_tsum_le_tsum_norm
        (UnitAddTorus.WeightedFourierSpace.summable_coeff_mul_mFourier _ x).norm).trans_eq ?_
      exact tsum_congr fun h ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
    have h2 : ∑' h : Fin d → ℤ, ‖(f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h‖ =
        ∑' k : ℕ, if n ≤ k then ‖f.coeff (e k)‖ else 0 := by
      rw [← e.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [UnitAddTorus.WeightedFourierSpace.coeff_sub,
        UnitAddTorus.WeightedFourierSpace.coeff_freqProj]
      by_cases hnk : n ≤ k
      · have hnotMem : e k ∉ B := by
          simp only [B, Finset.mem_image, Finset.mem_range]
          rintro ⟨j, hjn, hjeq⟩
          have hj : j = k := e.injective hjeq
          omega
        simp [hnk, hnotMem]
      · have hmem : e k ∈ B :=
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_not_ge hnk), rfl⟩
        simp [hnk, hmem]
    have hsum_tail_coeff : Summable fun k : ℕ ↦ if n ≤ k then ‖f.coeff (e k)‖ else 0 := by
      have hsub := (UnitAddTorus.WeightedFourierSpace.summable_norm_coeff f).comp_injective
        e.injective
      exact hsub.of_nonneg_of_le
        (fun k ↦ by
          split_ifs
          · exact norm_nonneg _
          · exact le_rfl)
        (fun k ↦ by
          split_ifs
          · exact le_rfl
          · exact norm_nonneg _)
    have h3 : (∑' k : ℕ, if n ≤ k then ‖f.coeff (e k)‖ else 0) ≤ Real.sqrt tailSum * ‖f‖ := by
      refine hsum_tail_coeff.tsum_le_of_sum_le fun s ↦ ?_
      let a : ℕ → ℝ := fun k ↦ if n ≤ k then Real.sqrt (periodicEigenvalue d hd ω k) else 0
      let b : ℕ → ℝ := fun k ↦
        if n ≤ k then Real.sqrt (ω (e k) ^ 2) * ‖f.coeff (e k)‖ else 0
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
      have hab : ∑ k ∈ s, a k * b k = ∑ k ∈ s, if n ≤ k then ‖f.coeff (e k)‖ else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [a, b, periodicEigenvalue]
        split_ifs
        · have hpos := hω_pos.out (e k)
          rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
            Real.sqrt_one, one_mul]
        · ring
      have ha2 : ∑ k ∈ s, a k ^ 2 ≤ tailSum := by
        have ha_eq : (fun k ↦ a k ^ 2) =
            fun k ↦ if n ≤ k then periodicEigenvalue d hd ω k else 0 := funext fun k ↦ by
          dsimp [a]
          split_ifs
          · exact Real.sq_sqrt (periodicEigenvalue_pos d hd ω k).le
          · simp
        rw [ha_eq]
        exact htail_summable.sum_le_tsum s fun k _ ↦ by
          split_ifs
          · exact (periodicEigenvalue_pos d hd ω k).le
          · exact le_rfl
      have hb2 : ∑ k ∈ s, b k ^ 2 ≤ ‖f‖ ^ 2 := by
        have hb_le : ∀ k : ℕ, b k ^ 2 ≤ ω (e k) ^ 2 * ‖f.coeff (e k)‖ ^ 2 := fun k ↦ by
          dsimp [b]
          split_ifs
          · rw [mul_pow, Real.sq_sqrt (hω_pos.out (e k)).le]
          · simp [mul_nonneg (hω_pos.out (e k)).le (sq_nonneg _)]
        have hsum_w : Summable fun k : ℕ ↦ ω (e k) ^ 2 * ‖f.coeff (e k)‖ ^ 2 :=
          f.summable_weighted_sq.comp_injective e.injective
        calc ∑ k ∈ s, b k ^ 2
            ≤ ∑ k ∈ s, ω (e k) ^ 2 * ‖f.coeff (e k)‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hb_le k
          _ ≤ ∑' k : ℕ, ω (e k) ^ 2 * ‖f.coeff (e k)‖ ^ 2 :=
              hsum_w.sum_le_tsum s fun k _ ↦ mul_nonneg (hω_pos.out (e k)).le (sq_nonneg _)
          _ = ∑' h : Fin d → ℤ, ω h ^ 2 * ‖f.coeff h‖ ^ 2 :=
              e.tsum_eq fun h ↦ ω h ^ 2 * ‖f.coeff h‖ ^ 2
          _ = ‖f‖ ^ 2 := (UnitAddTorus.WeightedFourierSpace.norm_sq_eq_tsum f).symm
      rw [hab] at hcs
      have hprod : (∑ k ∈ s, if n ≤ k then ‖f.coeff (e k)‖ else 0) ^ 2 ≤
          (Real.sqrt tailSum * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htail_nonneg]
        exact hcs.trans (mul_le_mul ha2 hb2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htail_nonneg)
      nlinarith [Finset.sum_nonneg (s := s) (f := fun k ↦ if n ≤ k then ‖f.coeff (e k)‖ else 0)
        (fun k _ ↦ by
          split_ifs
          · exact norm_nonneg _
          · exact le_rfl),
        mul_nonneg (Real.sqrt_nonneg tailSum) (norm_nonneg f)]
    exact h1.trans (h2 ▸ h3)
  exact (approxNumber_le_norm_sub S R hR_rank).trans hnorm

private lemma integrable_weightedFourier_norm_sq {d : ℕ} (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (f : PeriodicSobolevSpace d ω) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦
      ‖UnitAddTorus.WeightedFourierSpace.evalFun f x‖ ^ 2) volume := by
  let gL2 := UnitAddTorus.WeightedFourierSpace.toL2 f
  have hae : (gL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ UnitAddTorus.WeightedFourierSpace.evalFun f x :=
    UnitAddTorus.WeightedFourierSpace.toL2_eq_ae_evalFun f
  have hint_in : Integrable (fun x : UnitAddTorus (Fin d) ↦
      star (UnitAddTorus.WeightedFourierSpace.evalFun f x) *
        UnitAddTorus.WeightedFourierSpace.evalFun f x) volume :=
    (L2.integrable_inner gL2 gL2).congr <| hae.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  exact (Complex.reCLM.integrable_comp hint_in).congr <| Eventually.of_forall fun x ↦ by
    simp only [Complex.reCLM_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]

private lemma integral_weightedFourier_norm_sq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (f : PeriodicSobolevSpace d ω) :
    ∫ x : UnitAddTorus (Fin d), ‖UnitAddTorus.WeightedFourierSpace.evalFun f x‖ ^ 2 ∂volume =
      ∑' k : ℕ, periodicEigenvalue d hd ω k * ‖⟪periodicBasis d hd ω k, f⟫_ℂ‖ ^ 2 := by
  let e := periodicModeEquiv d hd ω
  let gL2 := UnitAddTorus.WeightedFourierSpace.toL2 f
  have hae : (gL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ UnitAddTorus.WeightedFourierSpace.evalFun f x :=
    UnitAddTorus.WeightedFourierSpace.toL2_eq_ae_evalFun f
  have hint_in : Integrable (fun x : UnitAddTorus (Fin d) ↦
      star (UnitAddTorus.WeightedFourierSpace.evalFun f x) *
        UnitAddTorus.WeightedFourierSpace.evalFun f x) volume :=
    (L2.integrable_inner gL2 gL2).congr <| hae.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  have h_inner : ∫ x : UnitAddTorus (Fin d),
      star (UnitAddTorus.WeightedFourierSpace.evalFun f x) *
        UnitAddTorus.WeightedFourierSpace.evalFun f x ∂volume = ⟪gL2, gL2⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae <| hae.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  have h_eq : (fun x : UnitAddTorus (Fin d) ↦
      ‖UnitAddTorus.WeightedFourierSpace.evalFun f x‖ ^ 2) =
      fun x ↦ Complex.reCLM (star (UnitAddTorus.WeightedFourierSpace.evalFun f x) *
        UnitAddTorus.WeightedFourierSpace.evalFun f x) := funext fun x ↦ by
    simp only [Complex.reCLM_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hL2_eq : ∫ x : UnitAddTorus (Fin d),
      ‖UnitAddTorus.WeightedFourierSpace.evalFun f x‖ ^ 2 ∂volume = ‖gL2‖ ^ 2 := by
    rw [h_eq, Complex.reCLM.integral_comp_comm hint_in, h_inner, Complex.reCLM_apply,
      ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rw [hL2_eq, UnitAddTorus.WeightedFourierSpace.norm_toL2_sq_eq_tsum, ← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have heb_inner : ⟪periodicBasis d hd ω k, f⟫_ℂ =
      ((Real.sqrt (periodicEigenvalue d hd ω k) : ℝ) : ℂ) *
        ((ω (e k) ^ 2 : ℝ) : ℂ) * f.coeff (e k) := by
    rw [periodicBasis_apply, inner_smul_fourierMode, RCLike.star_def, Complex.conj_ofReal]
  have hpos_w := hω_pos.out (e k)
  have hpos_l := periodicEigenvalue_pos d hd ω k
  have hnorm_inner : ‖⟪periodicBasis d hd ω k, f⟫_ℂ‖ ^ 2 =
      periodicEigenvalue d hd ω k * (ω (e k) ^ 2) ^ 2 * ‖f.coeff (e k)‖ ^ 2 := by
    rw [heb_inner, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hpos_w, mul_pow, mul_pow, Real.sq_sqrt hpos_l.le]
  rw [hnorm_inner]
  have hcancel : periodicEigenvalue d hd ω k *
      (periodicEigenvalue d hd ω k * (ω (e k) ^ 2) ^ 2) = 1 := by
    have hpos_e := hω_pos.out (periodicModeEquiv d hd ω k)
    dsimp [periodicEigenvalue, e]
    field_simp [hpos_e.ne']
    exact div_self (sq_pos_iff.mp hpos_e)
  calc ‖f.coeff (e k)‖ ^ 2
      = 1 * ‖f.coeff (e k)‖ ^ 2 := (one_mul _).symm
    _ = (periodicEigenvalue d hd ω k * (periodicEigenvalue d hd ω k * (ω (e k) ^ 2) ^ 2)) *
          ‖f.coeff (e k)‖ ^ 2 := by rw [hcancel]
    _ = periodicEigenvalue d hd ω k *
          (periodicEigenvalue d hd ω k * (ω (e k) ^ 2) ^ 2 * ‖f.coeff (e k)‖ ^ 2) := by ring

private lemma sq_tail_le_norm_sub_sq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (n : ℕ) (R : PeriodicSobolevSpace d ω →L[ℂ] C(UnitAddTorus (Fin d), ℂ))
    (hR : R.rank ≤ n) :
    (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
      ‖periodicEmbeddingInfty d ω - R‖ ^ 2 := by
  let H := PeriodicSobolevSpace d ω
  let G := C(UnitAddTorus (Fin d), ℂ)
  let S := periodicEmbeddingInfty d ω
  let eb := periodicBasis d hd ω
  let lam := periodicEigenvalue d hd ω
  let V_R : Submodule ℂ G := LinearMap.range (R : H →ₗ[ℂ] G)
  have hVR_rank : Module.rank ℂ V_R ≤ n := hR
  let _ : FiniteDimensional ℂ V_R :=
    Module.rank_lt_aleph0_iff.mp (hVR_rank.trans_lt Cardinal.natCast_lt_aleph0)
  have hVR_finrank : Module.finrank ℂ V_R ≤ n := by
    have h1 : (Module.finrank ℂ V_R : Cardinal) = Module.rank ℂ V_R := Module.finrank_eq_rank ℂ V_R
    exact_mod_cast h1.trans_le hVR_rank
  let res : (G →L[ℂ] ℂ) →ₗ[ℂ] Module.Dual ℂ V_R :=
    { toFun := fun φ ↦ (φ : G →ₗ[ℂ] ℂ).domRestrict V_R
      map_add' := fun φ₁ φ₂ ↦ by ext ⟨y, hy⟩; rfl
      map_smul' := fun c φ ↦ by ext ⟨y, hy⟩; rfl }
  let precompR : (G →L[ℂ] ℂ) →ₗ[ℂ] (H →L[ℂ] ℂ) :=
    { toFun := fun φ ↦ φ.comp R
      map_add' := fun φ₁ φ₂ ↦ by ext f; rfl
      map_smul' := fun c φ ↦ by ext f; rfl }
  let W₀ : Submodule ℂ (H →L[ℂ] ℂ) := LinearMap.range precompR
  have hker_le : LinearMap.ker res ≤ LinearMap.ker precompR := by
    intro φ hφ
    ext f
    have h0 : res φ ⟨R f, ⟨f, rfl⟩⟩ = 0 := congrFun (congrArg DFunLike.coe hφ) ⟨R f, ⟨f, rfl⟩⟩
    exact h0
  have hW₀_rank : Module.rank ℂ W₀ ≤ n := by
    let liftPre : ((G →L[ℂ] ℂ) ⧸ LinearMap.ker res) →ₗ[ℂ] (H →L[ℂ] ℂ) :=
      Submodule.liftQ (LinearMap.ker res) precompR hker_le
    have hW₀_eq : W₀ = LinearMap.range liftPre := by
      ext ψ
      simp only [W₀, liftPre, LinearMap.mem_range]
      constructor
      · rintro ⟨φ, rfl⟩
        exact ⟨Submodule.Quotient.mk φ, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨φ, rfl⟩
    rw [hW₀_eq]
    have hr1 : Module.rank ℂ (LinearMap.range liftPre) ≤
        Module.rank ℂ ((G →L[ℂ] ℂ) ⧸ LinearMap.ker res) :=
      rank_range_le liftPre
    have hr2 : Module.rank ℂ ((G →L[ℂ] ℂ) ⧸ LinearMap.ker res) =
        Module.rank ℂ (LinearMap.range res) :=
      res.quotKerEquivRange.rank_eq
    have hr3 : Module.rank ℂ (LinearMap.range res) ≤ Module.rank ℂ (Module.Dual ℂ V_R) :=
      Submodule.rank_le _
    have hr4 : Module.rank ℂ (Module.Dual ℂ V_R) ≤ n := by
      rw [← Module.finrank_eq_rank ℂ (Module.Dual ℂ V_R), Subspace.dual_finrank_eq]
      exact_mod_cast hVR_finrank
    exact hr1.trans (hr2.trans_le (hr3.trans hr4))
  let _ : FiniteDimensional ℂ W₀ :=
    Module.rank_lt_aleph0_iff.mp (hW₀_rank.trans_lt Cardinal.natCast_lt_aleph0)
  have hW₀_finrank : Module.finrank ℂ W₀ ≤ n := by
    have h1 : (Module.finrank ℂ W₀ : Cardinal) = Module.rank ℂ W₀ := Module.finrank_eq_rank ℂ W₀
    exact_mod_cast h1.trans_le hW₀_rank
  let J := (InnerProductSpace.toDual ℂ H).symm
  let b₀ := Module.finBasis ℂ W₀
  let W : Submodule ℂ H :=
    Submodule.span ℂ (Set.range fun j : Fin (Module.finrank ℂ W₀) ↦ J (b₀ j : H →L[ℂ] ℂ))
  let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW_finrank : Module.finrank ℂ W ≤ n := by
    classical
    calc Module.finrank ℂ W
        ≤ (Set.range fun j : Fin (Module.finrank ℂ W₀) ↦ J (b₀ j : H →L[ℂ] ℂ)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card (Fin (Module.finrank ℂ W₀)) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = Module.finrank ℂ W₀ := Fintype.card_fin _
      _ ≤ n := hW₀_finrank
  have hW_closed : IsClosed (W : Set H) := Submodule.isClosed_of_finiteDimensional W
  let _ : CompleteSpace W := hW_closed.completeSpace_coe
  let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hJ_mem_W : ∀ φ : G →L[ℂ] ℂ, J (precompR φ) ∈ W := by
    intro φ
    have hmem : precompR φ ∈ W₀ := ⟨φ, rfl⟩
    have hdecomp : (⟨precompR φ, hmem⟩ : W₀) = ∑ j, b₀.repr ⟨precompR φ, hmem⟩ j • b₀ j :=
      (b₀.sum_repr ⟨precompR φ, hmem⟩).symm
    have hval : precompR φ = ∑ j, b₀.repr ⟨precompR φ, hmem⟩ j • (b₀ j : H →L[ℂ] ℂ) := by
      have h1 : ((⟨precompR φ, hmem⟩ : W₀) : H →L[ℂ] ℂ) =
          ((∑ j, b₀.repr ⟨precompR φ, hmem⟩ j • b₀ j : W₀) : H →L[ℂ] ℂ) :=
        congrArg Subtype.val hdecomp
      rw [Submodule.coe_sum] at h1
      exact h1
    rw [hval, map_sum]
    refine Submodule.sum_mem W fun j _ ↦ ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
  let evalC : UnitAddTorus (Fin d) → G →L[ℂ] ℂ := fun x ↦
    LinearMap.mkContinuous
      { toFun := fun u ↦ u x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ by
        rw [one_mul]
        exact ContinuousMap.norm_coe_le_norm u x
  let Kx : UnitAddTorus (Fin d) → H := fun x ↦ RKHS.kerFun H x 1
  have hKx_norm_sq : ∀ x : UnitAddTorus (Fin d), ‖Kx x‖ ^ 2 = ∑' k : ℕ, lam k := by
    intro x
    have hinner : ⟪Kx x, Kx x⟫_ℂ = ((∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, RKHS.kerFun_apply,
        UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum x x, sub_self]
      have hm0 : ∀ h : Fin d → ℤ,
          (((ω h ^ 2 : ℝ) : ℂ)⁻¹) * UnitAddTorus.mFourier h 0 = (((ω h ^ 2)⁻¹ : ℝ) : ℂ) :=
        fun h ↦ by
          have h1 : UnitAddTorus.mFourier h (0 : UnitAddTorus (Fin d)) = 1 := by
            change ∏ i : Fin d, fourier (h i) ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
            simp
          rw [h1, mul_one, Complex.ofReal_inv]
      exact (tsum_congr hm0).trans (Complex.ofReal_tsum (fun h ↦ (ω h ^ 2)⁻¹)).symm
    have hnorm_in : ⟪Kx x, Kx x⟫_ℂ = ((‖Kx x‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Kx x)).trans (Complex.ofReal_pow ‖Kx x‖ 2).symm
    dsimp [lam]
    exact Complex.ofReal_injective
      (hnorm_in.symm.trans (hinner.trans
        (congrArg Complex.ofReal (tsum_periodicEigenvalue d hd ω).symm)))
  have hpt_bound : ∀ x : UnitAddTorus (Fin d),
      ‖Kx x‖ ^ 2 - ‖W.starProjection (Kx x)‖ ^ 2 ≤ ‖S - R‖ ^ 2 := by
    intro x
    let gx : H := J (precompR (evalC x))
    have hgx_mem : gx ∈ W := hJ_mem_W (evalC x)
    have hinner_diff : ∀ f : H, ⟪Kx x - gx, f⟫_ℂ = (S - R) f x := fun f ↦ by
      rw [inner_sub_left, RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
      have hgx_f : ⟪gx, f⟫_ℂ = R f x := by
        dsimp [gx, J]
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      have hSf : f x = S f x := by
        rw [periodicEmbeddingInfty_apply, ← UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun]
      rw [hgx_f, hSf]
      simp [ContinuousMap.sub_apply]
    have hdiff_le : ‖Kx x - gx‖ ≤ ‖S - R‖ := by
      rcases eq_or_ne (Kx x - gx) 0 with h0 | hne
      · rw [h0, norm_zero]; exact norm_nonneg _
      · have hpos : 0 < ‖Kx x - gx‖ := norm_pos_iff.mpr hne
        let u : H := ((‖Kx x - gx‖⁻¹ : ℝ) : ℂ) • (Kx x - gx)
        have hu_norm : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
        have h1 : ‖⟪Kx x - gx, u⟫_ℂ‖ = ‖Kx x - gx‖ := by
          have hu_eq : u = ((‖Kx x - gx‖⁻¹ : ℝ) : ℂ) • (Kx x - gx) := rfl
          rw [hu_eq, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_mul, norm_pow]
          simp only [Complex.ofReal_inv, norm_inv, Complex.norm_real, norm_norm,
            Complex.coe_algebraMap, sq]
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        have h2 : ‖(S - R) u x‖ ≤ ‖S - R‖ :=
          (ContinuousMap.norm_coe_le_norm ((S - R) u) x).trans
            (((S - R).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu_norm))
        rw [← h1, hinner_diff u]
        exact h2
    have hproj_le : ‖Kx x - W.starProjection (Kx x)‖ ≤ ‖Kx x - gx‖ := by
      have horth : ⟪Kx x - W.starProjection (Kx x), W.starProjection (Kx x) - gx⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.sub_mem W (Submodule.starProjection_apply_mem W (Kx x)) hgx_mem)
          (W.sub_starProjection_mem_orthogonal (Kx x))
      have hpyth : ‖Kx x - gx‖ ^ 2 =
          ‖Kx x - W.starProjection (Kx x)‖ ^ 2 + ‖W.starProjection (Kx x) - gx‖ ^ 2 := by
        rw [show Kx x - gx = (Kx x - W.starProjection (Kx x)) + (W.starProjection (Kx x) - gx) by
          abel, norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
      nlinarith [norm_nonneg (Kx x - W.starProjection (Kx x)), norm_nonneg (Kx x - gx),
        sq_nonneg ‖W.starProjection (Kx x) - gx‖]
    have horth2 : ⟪W.starProjection (Kx x), Kx x - W.starProjection (Kx x)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.starProjection_apply_mem W (Kx x))
        (W.sub_starProjection_mem_orthogonal (Kx x))
    have hpyth2 : ‖Kx x‖ ^ 2 =
        ‖W.starProjection (Kx x)‖ ^ 2 + ‖Kx x - W.starProjection (Kx x)‖ ^ 2 := by
      conv_lhs =>
        rw [show Kx x = W.starProjection (Kx x) + (Kx x - W.starProjection (Kx x)) by abel]
      rw [norm_add_sq (𝕜 := ℂ), horth2, RCLike.zero_re, mul_zero, add_zero]
    have hsq_le : ‖Kx x - W.starProjection (Kx x)‖ ^ 2 ≤ ‖S - R‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hproj_le.trans hdiff_le) 2
    linarith
  set p : ℕ := Module.finrank ℂ W
  let w : OrthonormalBasis (Fin p) ℂ W := stdOrthonormalBasis ℂ W
  have hproj_norm_sq : ∀ x : UnitAddTorus (Fin d),
      ‖W.starProjection (Kx x)‖ ^ 2 =
        ∑ j : Fin p, ‖UnitAddTorus.WeightedFourierSpace.evalFun (w j : H) x‖ ^ 2 := by
    intro x
    let u : W := W.orthogonalProjectionOnto (Kx x)
    have hu_coe : (u : H) = W.starProjection (Kx x) := W.coe_orthogonalProjectionOnto_apply (Kx x)
    have hu_repr : u = ∑ j : Fin p, ⟪w j, u⟫_ℂ • w j := (w.sum_repr' u).symm
    have hnorm_u : ‖(u : H)‖ ^ 2 = ∑ j : Fin p, ‖⟪w j, u⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(u : H)‖ ^ 2 = ‖w.repr u‖ ^ 2 := by
        change ‖u‖ ^ 2 = _
        rw [w.repr.norm_map]
      rw [h1, EuclideanSpace.norm_sq_eq]
      simp [w.repr_apply_apply]
    rw [← hu_coe, hnorm_u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ⟪w j, u⟫_ℂ = ⟪(w j : H), Kx x⟫_ℂ := by
      have horth_wj : ⟪(w j : H), Kx x - W.starProjection (Kx x)⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (w j).2 (W.sub_starProjection_mem_orthogonal (Kx x))
      rw [inner_sub_right, sub_eq_zero] at horth_wj
      change ⟪(w j : H), (u : H)⟫_ℂ = _
      rw [hu_coe, horth_wj]
    have h2 : ⟪(w j : H), Kx x⟫_ℂ =
        star (UnitAddTorus.WeightedFourierSpace.evalFun (w j : H) x) := by
      rw [← inner_conj_symm, RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
      exact congrArg (starRingEnd ℂ)
        (congrFun (UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun (w j : H)) x)
    rw [h1, h2, norm_star]
  have hint_wj : ∀ j : Fin p,
      Integrable (fun x : UnitAddTorus (Fin d) ↦
        ‖UnitAddTorus.WeightedFourierSpace.evalFun (w j : H) x‖ ^ 2) volume := fun j ↦
    integrable_weightedFourier_norm_sq ω (w j : H)
  have hint_wj_val : ∀ j : Fin p,
      ∫ x : UnitAddTorus (Fin d),
        ‖UnitAddTorus.WeightedFourierSpace.evalFun (w j : H) x‖ ^ 2 ∂volume =
        ∑' k : ℕ, lam k * ‖⟪eb k, (w j : H)⟫_ℂ‖ ^ 2 := fun j ↦
    integral_weightedFourier_norm_sq d hd ω (w j : H)
  let α : ℕ → ℝ := fun k ↦ ∑ j : Fin p, ‖⟪eb k, (w j : H)⟫_ℂ‖ ^ 2
  have hα_nonneg : ∀ k : ℕ, 0 ≤ α k := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hα_le_one : ∀ k : ℕ, α k ≤ 1 := by
    intro k
    have horth_w : Orthonormal ℂ (fun j : Fin p ↦ (w j : H)) :=
      ⟨fun j ↦ w.orthonormal.1 j, fun i j hij ↦ w.orthonormal.2 hij⟩
    have hbes := horth_w.sum_inner_products_le (s := Finset.univ) (x := eb k)
    have heq_sum : (∑ j : Fin p, ‖⟪(w j : H), eb k⟫_ℂ‖ ^ 2) = α k :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← inner_conj_symm, RCLike.norm_conj]
    rw [← heq_sum]
    exact hbes.trans (by rw [eb.orthonormal.1 k, one_pow])
  have hsum_j : ∀ j : Fin p, Summable fun k : ℕ ↦ ‖⟪eb k, (w j : H)⟫_ℂ‖ ^ 2 := by
    intro j
    have hlp := lp.hasSum_inner (𝕜 := ℂ) (eb.repr (w j : H)) (eb.repr (w j : H))
    have hre := Complex.reCLM.hasSum hlp
    refine hre.summable.congr fun k ↦ ?_
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
      HilbertBasis.repr_apply_apply]
  have htsum_j : ∀ j : Fin p, ∑' k : ℕ, ‖⟪eb k, (w j : H)⟫_ℂ‖ ^ 2 = 1 := by
    intro j
    have hlp := lp.hasSum_inner (𝕜 := ℂ) (eb.repr (w j : H)) (eb.repr (w j : H))
    rw [eb.repr.inner_map_map] at hlp
    have hre := Complex.reCLM.hasSum hlp
    have hL : (fun k ↦ Complex.reCLM ⟪eb.repr (w j : H) k, eb.repr (w j : H) k⟫_ℂ) =
        fun k ↦ ‖⟪eb k, (w j : H)⟫_ℂ‖ ^ 2 := funext fun k ↦ by
      rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
        HilbertBasis.repr_apply_apply]
    have hR : Complex.reCLM ⟪(w j : H), (w j : H)⟫_ℂ = 1 := by
      have hw1 : ‖(w j : H)‖ = 1 := w.orthonormal.1 j
      simp [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, hw1]
    rw [hL, hR] at hre
    exact hre.tsum_eq
  have hα_sum : Summable α := summable_sum fun j _ ↦ hsum_j j
  have hα_tsum : ∑' k : ℕ, α k ≤ (n : ℝ) := by
    have h1 : ∑' k : ℕ, α k = ∑ j : Fin p, ∑' k : ℕ, ‖⟪eb k, (w j : H)⟫_ℂ‖ ^ 2 :=
      Summable.tsum_finsetSum fun j _ ↦ hsum_j j
    rw [h1]
    simp only [htsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hW_finrank
  have hint_proj_val :
      ∫ x : UnitAddTorus (Fin d), ‖W.starProjection (Kx x)‖ ^ 2 ∂volume =
        ∑' k : ℕ, lam k * α k := by
    simp_rw [hproj_norm_sq]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_wj j]
    simp_rw [hint_wj_val]
    have hsum_lam_j : ∀ j : Fin p, Summable fun k : ℕ ↦ lam k * ‖⟪eb k, (w j : H)⟫_ℂ‖ ^ 2 :=
      fun j ↦ (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
        (fun k ↦ mul_nonneg (periodicEigenvalue_pos d hd ω k).le (sq_nonneg _))
        fun k ↦ mul_le_of_le_one_right (periodicEigenvalue_pos d hd ω k).le
          ((Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖⟪eb k, (w i : H)⟫_ℂ‖)
            (Finset.mem_univ j)).trans (hα_le_one k))
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsum_lam_j j]
    exact tsum_congr fun k ↦ (Finset.mul_sum _ _ _).symm
  have hvol : (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal = 1 := by
    let f0 : H := UnitAddTorus.WeightedFourierSpace.fourierMode (0 : Fin d → ℤ)
    have h0 := integral_weightedFourier_norm_sq d hd ω f0
    have hlhs : ∫ x : UnitAddTorus (Fin d),
        ‖UnitAddTorus.WeightedFourierSpace.evalFun f0 x‖ ^ 2 ∂volume =
        (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal := by
      have h1 : (fun x : UnitAddTorus (Fin d) ↦
          ‖UnitAddTorus.WeightedFourierSpace.evalFun f0 x‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
        funext fun x ↦ by
          dsimp [f0]
          rw [UnitAddTorus.WeightedFourierSpace.evalFun_apply,
            tsum_eq_single (0 : Fin d → ℤ)]
          · rw [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, ite_eq_left rfl,
              one_mul, norm_mFourier_apply, one_pow]
          · intro h hh
            rw [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, ite_eq_right hh, zero_mul]
      rw [h1, integral_const, Measure.real, smul_eq_mul, mul_one]
    have hrhs : (∑' k : ℕ, lam k * ‖⟪eb k, f0⟫_ℂ‖ ^ 2) = 1 := by
      let e := periodicModeEquiv d hd ω
      rw [tsum_eq_single (e.symm 0)]
      · have hpos0 := hω_pos.out 0
        have hposl := periodicEigenvalue_pos d hd ω (e.symm 0)
        have hinner0 : ⟪eb (e.symm 0), f0⟫_ℂ =
            ((Real.sqrt (lam (e.symm 0)) : ℝ) : ℂ) * ((ω 0 ^ 2 : ℝ) : ℂ) := by
          dsimp [eb, f0]
          rw [periodicBasis_apply, inner_smul_fourierMode, e.apply_symm_apply,
            UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, ite_eq_left rfl,
            mul_one, RCLike.star_def, Complex.conj_ofReal]
        rw [hinner0, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hpos0, mul_pow,
          Real.sq_sqrt hposl.le]
        dsimp [lam, periodicEigenvalue]
        rw [e.apply_symm_apply]
        field_simp [hpos0.ne']
        exact div_self (sq_pos_iff.mp hpos0)
      · intro k hk
        have hne0 : (periodicModeEquiv d hd ω) k ≠ 0 := fun h0k ↦
          hk ((periodicModeEquiv d hd ω).injective
            (h0k.trans ((periodicModeEquiv d hd ω).apply_symm_apply 0).symm))
        have hinnerk : ⟪eb k, f0⟫_ℂ = 0 := by
          dsimp [eb, f0]
          rw [periodicBasis_apply, inner_smul_fourierMode,
            UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, ite_eq_right hne0, mul_zero]
        simp [hinnerk]
    linarith
  have hint_all :
      ∫ x : UnitAddTorus (Fin d), (‖Kx x‖ ^ 2 - ‖W.starProjection (Kx x)‖ ^ 2) ∂volume ≤
        ‖S - R‖ ^ 2 := by
    have hint_diff : Integrable
        (fun x : UnitAddTorus (Fin d) ↦ ‖Kx x‖ ^ 2 - ‖W.starProjection (Kx x)‖ ^ 2) volume := by
      simp_rw [hKx_norm_sq, hproj_norm_sq]
      exact (integrable_const _).sub (integrable_finsetSum Finset.univ fun j _ ↦ hint_wj j)
    calc ∫ x : UnitAddTorus (Fin d), (‖Kx x‖ ^ 2 - ‖W.starProjection (Kx x)‖ ^ 2) ∂volume
        ≤ ∫ _ : UnitAddTorus (Fin d), ‖S - R‖ ^ 2 ∂volume :=
          integral_mono hint_diff (integrable_const _) hpt_bound
      _ = ‖S - R‖ ^ 2 := by simp [Measure.real, hvol]
  have hint_eval :
      ∫ x : UnitAddTorus (Fin d), (‖Kx x‖ ^ 2 - ‖W.starProjection (Kx x)‖ ^ 2) ∂volume =
        (∑' k : ℕ, lam k) - ∑' k : ℕ, lam k * α k := by
    have hint_proj : Integrable (fun x : UnitAddTorus (Fin d) ↦ ‖W.starProjection (Kx x)‖ ^ 2)
        volume := by
      simp_rw [hproj_norm_sq]
      exact integrable_finsetSum Finset.univ fun j _ ↦ hint_wj j
    simp_rw [hKx_norm_sq]
    rw [integral_sub (integrable_const _) hint_proj, hint_proj_val]
    simp [Measure.real, hvol]
  have habel := abel_tail_bound n
    (fun k ↦ (periodicEigenvalue_pos d hd ω k).le)
    (periodicEigenvalue_antitone d hd ω)
    (summable_periodicEigenvalue d hd ω)
    hα_nonneg hα_le_one hα_sum hα_tsum
  have htail_split : (∑ k ∈ Finset.range n, lam k) +
      (∑' k : ℕ, if n ≤ k then lam k else 0) = ∑' k : ℕ, lam k := by
    have hsplit := (summable_periodicEigenvalue d hd ω).sum_add_tsum_nat_add n
    have hshift : (∑' k : ℕ, if n ≤ k then lam k else 0) = ∑' k : ℕ, lam (k + n) := by
      have hinj : ∑' k : ℕ, (if n ≤ k + n then lam (k + n) else 0) =
          ∑' k : ℕ, if n ≤ k then lam k else 0 :=
        (add_left_injective n).tsum_eq (f := fun k ↦ if n ≤ k then lam k else 0) fun k hk ↦ by
          rw [Function.mem_support] at hk
          have hnk : n ≤ k := by
            by_contra h
            exact hk (ite_eq_right h)
          exact ⟨k - n, Nat.sub_add_cancel hnk⟩
      rw [← hinj]
      exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left n k)
    linarith
  linarith

/-- **Cobos–Kühn–Sickel (`[CKS, Theorem 3.4]`) exact linear approximation numbers**:
$$a_{n+1}(\mathrm{APP}_{\infty, d}) = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}.$$ -/
theorem approxNumber_periodicEmbeddingInfty (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    approxNumber ℂ (periodicEmbeddingInfty d ω) n =
      Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) := by
  apply le_antisymm (approxNumber_periodicEmbeddingInfty_le d hd ω n)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt_nn : (periodicEmbeddingInfty d ω).singularValue n <
      (periodicEmbeddingInfty d ω).singularValue n + ⟨ε, hε.le⟩ := by
    exact_mod_cast lt_add_of_pos_right ((periodicEmbeddingInfty d ω).singularValue n : ℝ) hε
  obtain ⟨R, hR_rank, hR_norm⟩ :=
    (periodicEmbeddingInfty d ω).exists_rank_le_nnnorm_sub_lt hlt_nn
  have hsq := sq_tail_le_norm_sub_sq d hd ω n R hR_rank
  have hsqrt : Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
      ‖periodicEmbeddingInfty d ω - R‖ := by
    calc Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0)
        ≤ Real.sqrt (‖periodicEmbeddingInfty d ω - R‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖periodicEmbeddingInfty d ω - R‖ := Real.sqrt_sq (norm_nonneg _)
  have hR_lt : ‖periodicEmbeddingInfty d ω - R‖ <
      approxNumber ℂ (periodicEmbeddingInfty d ω) n + ε := by
    rw [approxNumber_def]
    exact_mod_cast hR_norm
  exact hsqrt.trans_lt hR_lt

/-- Exact minimal worst-case error for general linear information (`[CKS, Theorem 3.4]`):
$$e(n, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}})
  = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}.$$ -/
theorem minWorstCaseErr_all_periodicEmbeddingInfty (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d ω) n InfoClass.all =
      Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) := by
  rw [minWorstCaseErr_all_eq_approxNumber, approxNumber_periodicEmbeddingInfty]

/-- Exact initial error
$e(0, \mathrm{APP}_{\infty, d}) = (\sum_{\mathbf{k}} \omega(\mathbf{k})^{-2})^{1/2}$. -/
theorem initialErr_periodicEmbeddingInfty (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    initialErr ℂ (periodicEmbeddingInfty d ω) =
      Real.sqrt (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹) := by
  rw [← minWorstCaseErr_zero_eq_initialErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d ω) InfoClass.all,
    minWorstCaseErr_all_periodicEmbeddingInfty d hd ω 0]
  simp [tsum_periodicEigenvalue d hd ω]

/-- Positivity of the initial error $e(0, \mathrm{APP}_{\infty, d}) > 0$. -/
theorem initialErr_periodicEmbeddingInfty_pos (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    0 < initialErr ℂ (periodicEmbeddingInfty d ω) := by
  rw [initialErr_periodicEmbeddingInfty d hd ω]
  refine Real.sqrt_pos.mpr (lt_of_lt_of_le (inv_pos.mpr (hω_pos.out 0)) ?_)
  exact hω_sum.out.le_tsum 0 fun h _ ↦ inv_nonneg.mpr (hω_pos.out h).le

/-- General finite-support Fourier cutoff upper bound: for any finite frequency set `B`,
$e(|B|, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}) \le
(\sum_{h \notin B} \omega(h)^{-2})^{1/2}$. -/
theorem minWorstCaseErr_all_le_of_finset {d : ℕ} (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (B : Finset (Fin d → ℤ)) :
    minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d ω) B.card InfoClass.all ≤
      Real.sqrt (∑' h : Fin d → ℤ, if h ∉ B then (ω h ^ 2)⁻¹ else 0) := by
  classical
  rw [minWorstCaseErr_all_eq_approxNumber]
  let H := PeriodicSobolevSpace d ω
  let G := C(UnitAddTorus (Fin d), ℂ)
  let S := periodicEmbeddingInfty d ω
  let R : H →L[ℂ] G := S ∘L UnitAddTorus.WeightedFourierSpace.freqProj B
  have hR_rank : R.rank ≤ B.card := by
    have hsub : LinearMap.range (R : H →ₗ[ℂ] G) ≤
        Submodule.span ℂ ((fun h ↦ S (UnitAddTorus.WeightedFourierSpace.fourierMode h)) ''
          (B : Set (Fin d → ℤ))) := by
      rintro _ ⟨f, rfl⟩
      have hproj := UnitAddTorus.WeightedFourierSpace.freqProj_eq_sum_fourierMode
        (r := fun h ↦ ω h ^ 2) B f
      change S (UnitAddTorus.WeightedFourierSpace.freqProj B f) ∈ _
      rw [hproj, map_sum]
      refine Submodule.sum_mem _ fun h hh ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, hh, rfl⟩)
    have hcard : Cardinal.mk (B : Set (Fin d → ℤ)) ≤ (B.card : Cardinal) := by
      rw [Finset.coe_sort_coe, Cardinal.mk_fintype, Fintype.card_coe]
    exact (Submodule.rank_mono hsub).trans
      ((rank_span_le _).trans (Cardinal.mk_image_le.trans hcard))
  let tailSum : ℝ := ∑' h : Fin d → ℤ, if h ∉ B then (ω h ^ 2)⁻¹ else 0
  have htail_nonneg : 0 ≤ tailSum := tsum_nonneg fun h ↦ by
    by_cases hh : h ∈ B <;> simp [hh, inv_nonneg.mpr (hω_pos.out h).le]
  have htail_summable : Summable fun h : Fin d → ℤ ↦ if h ∉ B then (ω h ^ 2)⁻¹ else 0 :=
    hω_sum.out.of_nonneg_of_le
      (fun h ↦ by by_cases hh : h ∈ B <;> simp [hh, inv_nonneg.mpr (hω_pos.out h).le])
      (fun h ↦ by by_cases hh : h ∈ B <;> simp [hh, inv_nonneg.mpr (hω_pos.out h).le])
  have hnorm : ‖S - R‖ ≤ Real.sqrt tailSum := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr
      fun x ↦ ?_
    have hdiff : (S - R) f x =
        ∑' h : Fin d → ℤ, (f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h *
          UnitAddTorus.mFourier h x := by
      change S f x - S (UnitAddTorus.WeightedFourierSpace.freqProj B f) x = _
      rw [← ContinuousMap.sub_apply, ← map_sub, periodicEmbeddingInfty_apply,
        UnitAddTorus.WeightedFourierSpace.evalFun_apply]
    rw [hdiff]
    have h1 : ‖∑' h : Fin d → ℤ, (f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h *
        UnitAddTorus.mFourier h x‖ ≤
        ∑' h : Fin d → ℤ, ‖(f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h‖ := by
      refine (norm_tsum_le_tsum_norm
        (UnitAddTorus.WeightedFourierSpace.summable_coeff_mul_mFourier _ x).norm).trans_eq ?_
      exact tsum_congr fun h ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
    have h2 : ∑' h : Fin d → ℤ, ‖(f - UnitAddTorus.WeightedFourierSpace.freqProj B f).coeff h‖ =
        ∑' h : Fin d → ℤ, if h ∉ B then ‖f.coeff h‖ else 0 := by
      refine tsum_congr fun h ↦ ?_
      rw [UnitAddTorus.WeightedFourierSpace.coeff_sub,
        UnitAddTorus.WeightedFourierSpace.coeff_freqProj]
      by_cases hh : h ∈ B <;> simp [hh]
    have hsum_tail_coeff : Summable fun h : Fin d → ℤ ↦ if h ∉ B then ‖f.coeff h‖ else 0 :=
      (UnitAddTorus.WeightedFourierSpace.summable_norm_coeff f).of_nonneg_of_le
        (fun h ↦ by by_cases hh : h ∈ B <;> simp [hh])
        (fun h ↦ by by_cases hh : h ∈ B <;> simp [hh])
    have h3 : (∑' h : Fin d → ℤ, if h ∉ B then ‖f.coeff h‖ else 0) ≤ Real.sqrt tailSum * ‖f‖ := by
      refine hsum_tail_coeff.tsum_le_of_sum_le fun s ↦ ?_
      let a : (Fin d → ℤ) → ℝ := fun h ↦ if h ∉ B then Real.sqrt (ω h ^ 2)⁻¹ else 0
      let b : (Fin d → ℤ) → ℝ := fun h ↦ if h ∉ B then Real.sqrt (ω h ^ 2) * ‖f.coeff h‖ else 0
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
      have hab : ∑ h ∈ s, a h * b h = ∑ h ∈ s, if h ∉ B then ‖f.coeff h‖ else 0 := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        dsimp [a, b]
        by_cases hh : h ∈ B
        · simp [hh]
        · simp only [hh, not_false_eq_true, ↓reduceIte]
          have hpos := hω_pos.out h
          rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
            Real.sqrt_one, one_mul]
      have ha2 : ∑ h ∈ s, a h ^ 2 ≤ tailSum := by
        have ha_eq : (fun h ↦ a h ^ 2) = fun h ↦ if h ∉ B then (ω h ^ 2)⁻¹ else 0 :=
          funext fun h ↦ by
            dsimp [a]
            by_cases hh : h ∈ B
            · simp [hh]
            · simp only [hh, not_false_eq_true, ↓reduceIte]
              exact Real.sq_sqrt (inv_nonneg.mpr (hω_pos.out h).le)
        rw [ha_eq]
        exact htail_summable.sum_le_tsum s fun h _ ↦ by
          by_cases hh : h ∈ B <;> simp [hh, inv_nonneg.mpr (hω_pos.out h).le]
      have hb2 : ∑ h ∈ s, b h ^ 2 ≤ ‖f‖ ^ 2 := by
        have hb_le : ∀ h : Fin d → ℤ, b h ^ 2 ≤ ω h ^ 2 * ‖f.coeff h‖ ^ 2 := fun h ↦ by
          dsimp [b]
          by_cases hh : h ∈ B
          · simp [hh, mul_nonneg (hω_pos.out h).le (sq_nonneg _)]
          · simp only [hh, not_false_eq_true, ↓reduceIte]
            rw [mul_pow, Real.sq_sqrt (hω_pos.out h).le]
        calc ∑ h ∈ s, b h ^ 2
            ≤ ∑ h ∈ s, ω h ^ 2 * ‖f.coeff h‖ ^ 2 := Finset.sum_le_sum fun h _ ↦ hb_le h
          _ ≤ ∑' h : Fin d → ℤ, ω h ^ 2 * ‖f.coeff h‖ ^ 2 :=
              f.summable_weighted_sq.sum_le_tsum s fun h _ ↦
                mul_nonneg (hω_pos.out h).le (sq_nonneg _)
          _ = ‖f‖ ^ 2 := (UnitAddTorus.WeightedFourierSpace.norm_sq_eq_tsum f).symm
      rw [hab] at hcs
      have hprod : (∑ h ∈ s, if h ∉ B then ‖f.coeff h‖ else 0) ^ 2 ≤
          (Real.sqrt tailSum * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htail_nonneg]
        exact hcs.trans (mul_le_mul ha2 hb2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htail_nonneg)
      nlinarith [Finset.sum_nonneg (s := s) (f := fun h ↦ if h ∉ B then ‖f.coeff h‖ else 0)
        (fun h _ ↦ by by_cases hh : h ∈ B <;> simp [hh]),
        mul_nonneg (Real.sqrt_nonneg tailSum) (norm_nonneg f)]
    exact h1.trans (h2 ▸ h3)
  exact (approxNumber_le_norm_sub S R hR_rank).trans hnorm

end CKSApprox

end Papers.arxiv_2304_14748
