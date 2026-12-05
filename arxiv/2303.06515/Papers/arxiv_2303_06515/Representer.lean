module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2303_06515.RKHSProduct
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Representer Theorems for Regularized Single- and Multi-Stage Kernel Problems

Formalizes Proposition 1 (`\label{repthmsingle}`, `\eqref{repsingleoriginaleq}`,
`\eqref{repsingleform}`, `\eqref{repsinglefinaleq}`, `\eqref{repsingleform2}`) from Appendix A and
the multistage empirical regularized formulation `\eqref{directemp}` ($\mathbf{u}_t(\cdot) =
\mathbf{A}_t \mathbf{K}_t(\mathbf{Z}_t, \cdot)$) from Section 3 of Dimitris Bertsimas and
Kimberly Villalobos Carballo, *"Multistage Stochastic Optimization via Kernels"*
(`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.kernelMatrix`: Gram / cross-kernel matrix $\mathbf{K}[\mathbf{z},
  \tilde{\mathbf{z}}]$.
* `Papers.arxiv_2303_06515.singleEmpRegObj`, `Papers.arxiv_2303_06515.singleKernelExpansion`,
  `Papers.arxiv_2303_06515.singleKernelParamObj`: single-dimensional regularized objective
  `\eqref{repsingleoriginaleq}` and finite-dimensional reduction `\eqref{repsinglefinaleq}`.
* `Papers.arxiv_2303_06515.iInf_singleEmpRegObj_eq_iInf_singleKernelParamObj`,
  `Papers.arxiv_2303_06515.exists_singleKernelExpansion_isMinOn_of_exists_isMinOn`,
  `Papers.arxiv_2303_06515.exists_isMinOn_singleEmpRegObj_of_pos`: infimum equivalence for all
  $\lambda \ge 0$, attainment transfer whenever a minimizer exists, and guaranteed attainment for
  $\lambda > 0$ under continuous bounded-below or Lipschitz losses.
* `Papers.arxiv_2303_06515.multistageKernelExpansion`,
  `Papers.arxiv_2303_06515.multistageSampleSubspace`,
  `Papers.arxiv_2303_06515.multistageSampleProj`,
  `Papers.arxiv_2303_06515.multistageEmpRegObj`: multistage kernel subspace, orthogonal
  projection, and regularized empirical loss `\eqref{directemp}`.
* `Papers.arxiv_2303_06515.iInf_multistageEmpRegObj_eq_iInf_matrix`,
  `Papers.arxiv_2303_06515.mem_multistageSampleSubspace_of_isMinOn_multistageEmpRegObj`,
  `Papers.arxiv_2303_06515.exists_isMinOn_multistageEmpRegObj_of_lipschitz`: multistage matrix
  representer theorem $\mathbf{u}_t(\cdot) = \mathbf{A}_t \mathbf{K}_t(\mathbf{Z}_t, \cdot)$.

## Source correspondence

* Appendix A, Proposition 1 (`\label{repthmsingle}`, `\eqref{repsingleoriginaleq}`–
  `\eqref{repsingleform2}`, lines 805–826): `singleEmpRegObj`, `singleKernelParamObj`,
  `iInf_singleEmpRegObj_eq_iInf_singleKernelParamObj`,
  `exists_singleKernelExpansion_isMinOn_of_exists_isMinOn`,
  `exists_isMinOn_singleEmpRegObj_of_pos`.
* Section 3 (`\eqref{directemp}`, lines 261–270): `multistageEmpRegObj`,
  `multistageKernelExpansion`, `iInf_multistageEmpRegObj_eq_iInf_matrix`,
  `exists_isMinOn_multistageEmpRegObj_of_lipschitz`.

## Formalization Notes

* **Appendix A, Proposition 1 (`\label{repthmsingle}`, line 806)**: Proposition 1 asserts
  existence of an attained minimizer for *any* arbitrary loss $c$ and *any* $\lambda \ge 0$.
  For $\lambda = 0$ with $c(y, z) = e^{-y}$, or for $\lambda > 0$ with a discontinuous loss, the
  infimum need not be attained. The infimum reduction `\eqref{repsinglefinaleq}` holds for all
  $\lambda \ge 0$ and arbitrary $c$, and attained minimizers exist whenever either a global
  minimizer exists on $\mathcal{H}$ or $\lambda > 0$ with continuous bounded-below/Lipschitz loss
  (see `ErrataWitnesses.lean` for compiling counterexamples).
-/

public section

noncomputable section

open InnerProductSpace Filter Set
open scoped BigOperators Topology Matrix

namespace Papers.arxiv_2303_06515

section KernelMatrix

/-- Kernel cross-Gram matrix $\mathbf{K}[\mathbf{z}_1, \mathbf{z}_2]$ whose $(n, m)$-entry is
$K(\mathbf{z}_{1,n}, \mathbf{z}_{2,m})$. -/
def kernelMatrix {Z : Type*} {N M : ℕ} (K : Z → Z → ℝ)
    (z₁ : Fin N → Z) (z₂ : Fin M → Z) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun n m ↦ K (z₁ n) (z₂ m)

theorem kernelMatrix_def {Z : Type*} {N M : ℕ} (K : Z → Z → ℝ)
    (z₁ : Fin N → Z) (z₂ : Fin M → Z) :
    kernelMatrix K z₁ z₂ = Matrix.of fun n m ↦ K (z₁ n) (z₂ m) := by
  rw [kernelMatrix]

@[simp, grind =]
theorem kernelMatrix_apply {Z : Type*} {N M : ℕ} (K : Z → Z → ℝ)
    (z₁ : Fin N → Z) (z₂ : Fin M → Z) (n : Fin N) (m : Fin M) :
    kernelMatrix K z₁ z₂ n m = K (z₁ n) (z₂ m) := by
  rw [kernelMatrix_def]; rfl

private lemma inner_scalarKer_scalarKer {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (z₁ z₂ : Z) :
    ⟪RKHS.scalarKer H z₁, RKHS.scalarKer H z₂⟫_ℝ = RKHS.kernel H z₁ z₂ 1 := by
  have h := RKHS.kernel_inner H z₁ z₂ (1 : ℝ) 1
  have h1 : ⟪RKHS.kernel H z₁ z₂ (1 : ℝ), (1 : ℝ)⟫_ℝ = RKHS.kernel H z₁ z₂ 1 := by simp
  rw [← RKHS.scalarKer_def, ← RKHS.scalarKer_def, h1, real_inner_comm] at h
  exact h.symm

private lemma scalarKernel_symm {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] (z₁ z₂ : Z) :
    RKHS.kernel H z₁ z₂ 1 = RKHS.kernel H z₂ z₁ 1 := by
  rw [← inner_scalarKer_scalarKer, real_inner_comm, inner_scalarKer_scalarKer]

end KernelMatrix

section FiniteDimCoerciveHelper

private lemma exists_isMinOn_of_finiteDimensional_coercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : E → ℝ} (hJ_cont : Continuous J)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x : E, R ≤ ‖x‖ → J 0 ≤ J x) :
    ∃ xStar : E, IsMinOn J Set.univ xStar := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR⟩
  obtain ⟨xStar, _, hxStar⟩ := hcomp.exists_isMinOn hne hJ_cont.continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  rcases le_total ‖x‖ R with hx | hx
  · exact hxStar (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))
  · exact (hxStar (Metric.mem_closedBall_self hR)).trans (hcoer x hx)

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end FiniteDimCoerciveHelper

section SingleDimRepresenter

/-- Single-dimensional regularized empirical objective (`\eqref{repsingleoriginaleq}`):
$\frac{1}{N} \sum_{n=1}^N c(h(\mathbf{z}^n), \mathbf{z}^n) +
\frac{\lambda}{2} \|h\|_{\mathcal{H}}^2$. -/
def singleEmpRegObj {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H Z ℝ] {N : ℕ} (c : ℝ → Z → ℝ) (z : Fin N → Z) (lam : ℝ) (h : H) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, c (h (z n)) (z n) + (lam / 2) * ‖h‖ ^ 2

theorem singleEmpRegObj_def {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H Z ℝ] {N : ℕ} (c : ℝ → Z → ℝ) (z : Fin N → Z) (lam : ℝ) (h : H) :
    singleEmpRegObj c z lam h =
      (1 / (N : ℝ)) * ∑ n : Fin N, c (h (z n)) (z n) + (lam / 2) * ‖h‖ ^ 2 := by
  rw [singleEmpRegObj]

/-- Finite kernel expansion $h_{\mathbf{a}}(\cdot) = \sum_{n=1}^N a_n K(\mathbf{z}^n, \cdot)$
(`\eqref{repsingleform}`). -/
def singleKernelExpansion {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (z : Fin N → Z) (a : Fin N → ℝ) : H :=
  ∑ n : Fin N, a n • RKHS.scalarKer H (z n)

theorem singleKernelExpansion_def {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (z : Fin N → Z) (a : Fin N → ℝ) :
    singleKernelExpansion (H := H) z a = ∑ n : Fin N, a n • RKHS.scalarKer H (z n) := by
  rw [singleKernelExpansion]

/-- Finite-dimensional kernelized optimization objective (`\eqref{repsinglefinaleq}`):
$\frac{1}{N} \sum_{n=1}^N c((\mathbf{K}[\mathbf{z}, \mathbf{z}]\mathbf{a})_n, \mathbf{z}^n) +
\frac{\lambda}{2} \mathbf{a}^\top \mathbf{K}[\mathbf{z}, \mathbf{z}] \mathbf{a}$. -/
def singleKernelParamObj {Z : Type*} {N : ℕ} (K : Z → Z → ℝ) (c : ℝ → Z → ℝ)
    (z : Fin N → Z) (lam : ℝ) (a : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, c ((kernelMatrix K z z *ᵥ a) n) (z n) +
    (lam / 2) * dotProduct a (kernelMatrix K z z *ᵥ a)

theorem singleKernelParamObj_def {Z : Type*} {N : ℕ} (K : Z → Z → ℝ) (c : ℝ → Z → ℝ)
    (z : Fin N → Z) (lam : ℝ) (a : Fin N → ℝ) :
    singleKernelParamObj K c z lam a =
      (1 / (N : ℝ)) * ∑ n : Fin N, c ((kernelMatrix K z z *ᵥ a) n) (z n) +
        (lam / 2) * dotProduct a (kernelMatrix K z z *ᵥ a) := by
  rw [singleKernelParamObj]

/-- Pointwise evaluation of a finite kernel expansion at sample $\mathbf{z}^m$ equals
$(\mathbf{K}[\mathbf{z}, \mathbf{z}]\mathbf{a})_m$. -/
theorem singleKernelExpansion_apply_sample {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ}
    (z : Fin N → Z) (a : Fin N → ℝ) (m : Fin N) :
    (singleKernelExpansion (H := H) z a) (z m) =
      (kernelMatrix (fun x y ↦ RKHS.kernel H x y 1) z z *ᵥ a) m := by
  rw [singleKernelExpansion_def, ← RKHS.inner_scalarKer_left (H := H), inner_sum (𝕜 := ℝ)]
  simp only [inner_smul_right, inner_scalarKer_scalarKer, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [kernelMatrix_apply, scalarKernel_symm, mul_comm]

/-- Squared Hilbert norm $\|h_{\mathbf{a}}\|_{\mathcal{H}}^2 = \mathbf{a}^\top
\mathbf{K}[\mathbf{z}, \mathbf{z}] \mathbf{a}$. -/
theorem norm_singleKernelExpansion_sq {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ}
    (z : Fin N → Z) (a : Fin N → ℝ) :
    ‖singleKernelExpansion (H := H) z a‖ ^ 2 =
      dotProduct a (kernelMatrix (fun x y ↦ RKHS.kernel H x y 1) z z *ᵥ a) := by
  rw [← real_inner_self_eq_norm_sq, singleKernelExpansion_def, sum_inner (𝕜 := ℝ)]
  simp only [inner_sum (𝕜 := ℝ), inner_smul_left, inner_smul_right, conj_trivial,
    inner_scalarKer_scalarKer, dotProduct, Matrix.mulVec, kernelMatrix_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Exact objective equivalence between `singleEmpRegObj` on `singleKernelExpansion z a` and
`singleKernelParamObj`. -/
@[simp, grind =]
theorem singleEmpRegObj_singleKernelExpansion {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ}
    (c : ℝ → Z → ℝ) (z : Fin N → Z) (lam : ℝ) (a : Fin N → ℝ) :
    singleEmpRegObj c z lam (singleKernelExpansion (H := H) z a) =
      singleKernelParamObj (fun x y ↦ RKHS.kernel H x y 1) c z lam a := by
  rw [singleEmpRegObj_def, singleKernelParamObj_def, norm_singleKernelExpansion_sq]
  simp only [singleKernelExpansion_apply_sample]

/-- Characterization of `RKHS.sampleSubspace H z` as finite kernel expansions
`singleKernelExpansion z a`. -/
theorem mem_sampleSubspace_iff_exists_singleKernelExpansion {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ}
    (z : Fin N → Z) {h : H} :
    h ∈ RKHS.sampleSubspace H z ↔ ∃ a : Fin N → ℝ, h = singleKernelExpansion (H := H) z a := by
  rw [RKHS.sampleSubspace_def]
  have hr : Set.range (fun n : Fin N ↦ RKHS.kerFun H (z n) 1) =
      Set.range (fun n : Fin N ↦ RKHS.scalarKer H (z n)) := by
    ext f; simp only [Set.mem_range, RKHS.scalarKer_def]
  rw [hr, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩

private lemma singleEmpRegObj_eq_regObjective {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H Z ℝ] {N : ℕ} (c : ℝ → Z → ℝ) (z : Fin N → Z)
    (lam : ℝ) (h : H) :
    singleEmpRegObj c z lam h =
      RKHS.regObjective (fun y : Fin N → ℝ ↦ (1 / (N : ℝ)) * ∑ n : Fin N, c (y n) (z n))
        (fun t ↦ (lam / 2) * t ^ 2) z h := by
  rw [singleEmpRegObj_def, RKHS.regObjective_apply]

/-- Projecting any $h \in \mathcal{H}$ onto `RKHS.sampleSubspace H z` never increases
`singleEmpRegObj` when $\lambda \ge 0$, and strictly decreases it when $\lambda > 0$ and
$h \notin \mathrm{sampleSubspace}\;H\;\mathbf{z}$. -/
theorem singleEmpRegObj_sampleProj_le {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (c : ℝ → Z → ℝ) (z : Fin N → Z)
    {lam : ℝ} (hlam : 0 ≤ lam) (h : H) :
    singleEmpRegObj c z lam (RKHS.sampleProj H z h) ≤ singleEmpRegObj c z lam h := by
  rw [singleEmpRegObj_eq_regObjective, singleEmpRegObj_eq_regObjective]
  refine RKHS.regObjective_sampleProj_le (fun {a} ha {b} _ hab ↦ ?_) z h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (div_nonneg hlam zero_le_two)

theorem singleEmpRegObj_sampleProj_lt_of_notMem {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (c : ℝ → Z → ℝ)
    (z : Fin N → Z) {lam : ℝ} (hlam : 0 < lam) {h : H} (hh : h ∉ RKHS.sampleSubspace H z) :
    singleEmpRegObj c z lam (RKHS.sampleProj H z h) < singleEmpRegObj c z lam h := by
  rw [singleEmpRegObj_eq_regObjective, singleEmpRegObj_eq_regObjective]
  refine RKHS.regObjective_sampleProj_lt_of_notMem (fun {a} ha {b} _ hab ↦ ?_) hh
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha two_ne_zero) (div_pos hlam two_pos)

/-- **Proposition 1 (Infimum reduction `\eqref{repsingleoriginaleq}`–`\eqref{repsinglefinaleq}`)**:
for every loss $c$ bounded below on the functional problem and every $\lambda \ge 0$, the
functional infimum over $\mathcal{H}$ equals the finite-dimensional infimum over $\mathbf{a} \in
\mathbb{R}^N$. -/
theorem iInf_singleEmpRegObj_eq_iInf_singleKernelParamObj {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (c : ℝ → Z → ℝ)
    (z : Fin N → Z) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbdd : BddBelow (Set.range (singleEmpRegObj (H := H) c z lam))) :
    (⨅ h : H, singleEmpRegObj c z lam h) =
      ⨅ a : Fin N → ℝ, singleKernelParamObj (fun x y ↦ RKHS.kernel H x y 1) c z lam a := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun a ↦ ?_
    rw [← singleEmpRegObj_singleKernelExpansion (H := H) c z lam a]
    exact ciInf_le hbdd _
  · refine le_ciInf fun h ↦ ?_
    obtain ⟨a, ha⟩ := (mem_sampleSubspace_iff_exists_singleKernelExpansion z).mp
      (RKHS.sampleProj_mem (H := H) z h)
    have hle := singleEmpRegObj_sampleProj_le c z hlam h
    rw [ha, singleEmpRegObj_singleKernelExpansion] at hle
    have hbdd_a : BddBelow (Set.range
        (singleKernelParamObj (fun x y ↦ RKHS.kernel H x y 1) c z lam)) := by
      rcases hbdd with ⟨B, hB⟩
      refine ⟨B, ?_⟩
      rintro _ ⟨a', rfl⟩
      rw [← singleEmpRegObj_singleKernelExpansion (H := H) c z lam a']
      exact hB ⟨_, rfl⟩
    exact (ciInf_le hbdd_a a).trans hle

/-- Whenever any global minimizer exists for `\eqref{repsingleoriginaleq}` at $\lambda \ge 0$,
there exists a finite kernel expansion `\eqref{repsingleform}` that minimizes both the functional
problem and the finite-dimensional quadratic problem `\eqref{repsinglefinaleq}`. -/
theorem exists_singleKernelExpansion_isMinOn_of_exists_isMinOn {Z H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ}
    (c : ℝ → Z → ℝ) (z : Fin N → Z) {lam : ℝ} (hlam : 0 ≤ lam)
    (hex : ∃ h₀ : H, IsMinOn (singleEmpRegObj c z lam) Set.univ h₀) :
    ∃ a : Fin N → ℝ,
      IsMinOn (singleEmpRegObj (H := H) c z lam) Set.univ (singleKernelExpansion z a) ∧
      IsMinOn (singleKernelParamObj (fun x y ↦ RKHS.kernel H x y 1) c z lam) Set.univ a := by
  obtain ⟨h₀, hh₀⟩ := hex
  obtain ⟨a, ha⟩ := (mem_sampleSubspace_iff_exists_singleKernelExpansion z).mp
    (RKHS.sampleProj_mem (H := H) z h₀)
  refine ⟨a, ?_, ?_⟩
  · intro h _
    have h1 := singleEmpRegObj_sampleProj_le c z hlam h₀
    rw [ha] at h1
    exact h1.trans (hh₀ trivial)
  · intro a' _
    change singleKernelParamObj _ c z lam a ≤ singleKernelParamObj _ c z lam a'
    rw [← singleEmpRegObj_singleKernelExpansion (H := H) c z lam a,
      ← singleEmpRegObj_singleKernelExpansion (H := H) c z lam a', ← ha]
    exact (singleEmpRegObj_sampleProj_le c z hlam h₀).trans (hh₀ trivial)

/-- **Proposition 1 (Representer Theorem attainment for $\lambda > 0$ under continuous
bounded-below or Lipschitz loss)**: every minimizer lies in `RKHS.sampleSubspace H z`, and a
finite kernel-expansion minimizer exists. -/
theorem exists_isMinOn_singleEmpRegObj_of_pos {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {N : ℕ} (c : ℝ → Z → ℝ)
    (z : Fin N → Z) {lam : ℝ} (hlam : 0 < lam)
    (hcont : ∀ n, Continuous (fun y ↦ c y (z n)))
    (hcoer_loss : ∃ A B : ℝ, 0 ≤ A ∧ ∀ y n, -A * |y| + B ≤ c y (z n)) :
    (∀ h : H, IsMinOn (singleEmpRegObj c z lam) Set.univ h →
      ∃ a : Fin N → ℝ, h = singleKernelExpansion z a) ∧
    (∃ a : Fin N → ℝ,
      IsMinOn (singleEmpRegObj (H := H) c z lam) Set.univ (singleKernelExpansion z a) ∧
      IsMinOn (singleKernelParamObj (fun x y ↦ RKHS.kernel H x y 1) c z lam) Set.univ a) := by
  refine ⟨fun h hh ↦ (mem_sampleSubspace_iff_exists_singleKernelExpansion z).mp ?_, ?_⟩
  · have hh' : IsMinOn (RKHS.regObjective (fun y : Fin N → ℝ ↦
        (1 / (N : ℝ)) * ∑ n : Fin N, c (y n) (z n)) (fun t ↦ (lam / 2) * t ^ 2) z)
        Set.univ h := fun h' _ ↦ by
      change RKHS.regObjective _ _ z h ≤ RKHS.regObjective _ _ z h'
      rw [← singleEmpRegObj_eq_regObjective, ← singleEmpRegObj_eq_regObjective]
      exact hh trivial
    refine RKHS.mem_sampleSubspace_of_isMinOn_regObjective (fun {a} ha {b} _ hab ↦ ?_) hh'
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha two_ne_zero) (div_pos hlam two_pos)
  · obtain ⟨A, B, hA, hAB⟩ := hcoer_loss
    let Jsub : RKHS.sampleSubspace H z → ℝ := fun h ↦ singleEmpRegObj c z lam h.1
    have hJcont : Continuous Jsub := by
      have hev (n : Fin N) : Continuous fun h : RKHS.sampleSubspace H z ↦ h.1 (z n) :=
        (RKHS.continuous_eval_const (H := H) (z n)).comp continuous_subtype_val
      have hloss : Continuous fun h : RKHS.sampleSubspace H z ↦
          (1 / (N : ℝ)) * ∑ n : Fin N, c (h.1 (z n)) (z n) :=
        continuous_const.mul (continuous_sum_real Finset.univ fun n _ ↦ (hcont n).comp (hev n))
      exact hloss.add (continuous_const.mul ((continuous_subtype_val.norm).pow 2))
    let K_S : ℝ := ∑ n : Fin N, ‖RKHS.scalarKer H (z n)‖
    let c0 : ℝ := singleEmpRegObj (H := H) c z lam 0
    have hK_nn : 0 ≤ K_S := Finset.sum_nonneg fun n _ ↦ norm_nonneg _
    let R : ℝ := max 1 ((2 * (A * K_S + |B| + |c0| + 1)) / lam)
    have hR : 0 ≤ R := le_max_of_le_left zero_le_one
    have hcoer : ∀ h : RKHS.sampleSubspace H z, R ≤ ‖h‖ → Jsub 0 ≤ Jsub h := by
      intro h hh
      have hh_norm : R ≤ ‖h.1‖ := hh
      have hval_le (n : Fin N) : |h.1 (z n)| ≤ K_S * ‖h.1‖ := by
        rw [← RKHS.inner_scalarKer_left (H := H)]
        have hcs := abs_real_inner_le_norm (RKHS.scalarKer H (z n)) h.1
        refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact Finset.single_le_sum (f := fun m : Fin N ↦ ‖RKHS.scalarKer H (z m)‖)
          (fun m _ ↦ norm_nonneg _) (Finset.mem_univ n)
      have hsum_lb : -A * K_S * ‖h.1‖ - |B| ≤
          (1 / (N : ℝ)) * ∑ n : Fin N, c (h.1 (z n)) (z n) := by
        rcases eq_or_ne N 0 with rfl | hN
        · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
          have h1 : 0 ≤ A * K_S * ‖h.1‖ := by positivity
          have h2 : 0 ≤ |B| := abs_nonneg _
          linarith
        · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          have each_n (n : Fin N) : -A * K_S * ‖h.1‖ + B ≤ c (h.1 (z n)) (z n) := by
            have h1 := hAB (h.1 (z n)) n
            have h2 := mul_le_mul_of_nonneg_left (hval_le n) hA
            linarith
          have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ each_n n
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have hdiv := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hNpos.le)
          have hmulN : (1 / (N : ℝ)) * ((N : ℝ) * (-A * K_S * ‖h.1‖ + B)) =
              -A * K_S * ‖h.1‖ + B := by field_simp [hNpos.ne']
          rw [hmulN] at hdiv
          have hBneg : -|B| ≤ B := neg_abs_le B
          linarith
      have hquad : (lam / 2) * ‖h.1‖ ^ 2 ≥ A * K_S * ‖h.1‖ + |B| + |c0| := by
        have hR2 : (2 * (A * K_S + |B| + |c0| + 1)) / lam ≤ ‖h.1‖ :=
          (le_max_right _ _).trans hh_norm
        have hmul : 2 * (A * K_S + |B| + |c0| + 1) ≤ lam * ‖h.1‖ := by
          linarith [(div_le_iff₀ hlam).mp hR2]
        have hone : 1 ≤ ‖h.1‖ := (le_max_left _ _).trans hh_norm
        have hstep1 : A * K_S + |B| + |c0| ≤ (lam / 2) * ‖h.1‖ := by linarith
        have hstep2 : (A * K_S + |B| + |c0|) * ‖h.1‖ ≤ ((lam / 2) * ‖h.1‖) * ‖h.1‖ :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
        have hbc : |B| + |c0| ≤ (|B| + |c0|) * ‖h.1‖ :=
          le_mul_of_one_le_right (by positivity) hone
        nlinarith [sq_nonneg ‖h.1‖]
      change c0 ≤ singleEmpRegObj c z lam h.1
      rw [singleEmpRegObj_def]
      linarith [le_abs_self c0]
    obtain ⟨hSub, hhSub⟩ := exists_isMinOn_of_finiteDimensional_coercive hJcont hR hcoer
    refine exists_singleKernelExpansion_isMinOn_of_exists_isMinOn c z hlam.le ⟨hSub.1, fun h _ ↦ ?_⟩
    have hproj := singleEmpRegObj_sampleProj_le c z hlam.le h
    exact (hhSub (mem_univ ⟨RKHS.sampleProj (H := H) z h, RKHS.sampleProj_mem (H := H) z h⟩)).trans
      hproj

end SingleDimRepresenter

section MultistageRepresenter

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] {r : Fin T → ℕ}

/-- Multistage regularized empirical objective `\eqref{directemp}` over `ProductRKHS H r`:
$\frac{1}{N} \sum_{n=1}^N c(\mathbf{u}(\mathbf{z}^n), \mathbf{z}^n) +
\frac{\lambda}{2} \|\mathbf{u}\|_{\mathcal{H}}^2$. -/
def multistageEmpRegObj [∀ t, FunLike (H t) (PrefixData X W t) ℝ] {N : ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (S : Fin N → FullData X W) (lam : ℝ)
    (u : ProductRKHS H r) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, c (evalDecision H u (S n)) (S n) + (lam / 2) * ‖u‖ ^ 2

theorem multistageEmpRegObj_def [∀ t, FunLike (H t) (PrefixData X W t) ℝ] {N : ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (S : Fin N → FullData X W) (lam : ℝ)
    (u : ProductRKHS H r) :
    multistageEmpRegObj H c S lam u =
      (1 / (N : ℝ)) * ∑ n : Fin N, c (evalDecision H u (S n)) (S n) + (lam / 2) * ‖u‖ ^ 2 := by
  rw [multistageEmpRegObj]

variable [∀ t, InnerProductSpace ℝ (H t)] [∀ t, CompleteSpace (H t)]
  [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ]

/-- Multistage matrix-parametrized kernel expansion $\mathbf{u}_t(\cdot) =
\mathbf{A}_t \mathbf{K}_t(\mathbf{Z}_t, \cdot)$ (`Section 3`, `\eqref{repsingleform2}`). -/
def multistageKernelExpansion {N : ℕ} (S : Fin N → FullData X W)
    (A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ) : ProductRKHS H r :=
  WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦
    singleKernelExpansion (H := H t) (fun n ↦ prefixDataProj t (S n)) (A t i)

theorem multistageKernelExpansion_def {N : ℕ} (S : Fin N → FullData X W)
    (A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ) :
    multistageKernelExpansion (r := r) H S A =
      WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦
        singleKernelExpansion (H := H t) (fun n ↦ prefixDataProj t (S n)) (A t i) := by
  rw [multistageKernelExpansion]

/-- Stage-$t$ evaluation formula $\mathbf{u}_t(\mathbf{z}_{0:t-1}) =
\mathbf{A}_t \mathbf{K}_t(\mathbf{S}_t, \mathbf{z}_{0:t-1})$ (`Section 3`). -/
theorem evalStage_multistageKernelExpansion {N : ℕ} (S : Fin N → FullData X W)
    (A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ) (t : Fin T)
    (zPref : PrefixData X W t) (i : Fin (r t)) :
    evalStage H (multistageKernelExpansion (r := r) H S A) t zPref i =
      ∑ n : Fin N, A t i n * stageKernel H t (prefixDataProj t (S n)) zPref := by
  rw [evalStage_apply, multistageKernelExpansion_def]
  change (singleKernelExpansion (H := H t) (fun n ↦ prefixDataProj t (S n)) (A t i)) zPref = _
  rw [singleKernelExpansion_def, ← RKHS.inner_scalarKer_left (H := H t),
    inner_sum (𝕜 := ℝ)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_right, real_inner_comm, inner_scalarKer_scalarKer_eq]

/-- Squared Hilbert norm of `multistageKernelExpansion` in terms of the stagewise kernel matrices
$\mathbf{K}_t[\mathbf{S}_t, \mathbf{S}_t]$. -/
theorem norm_multistageKernelExpansion_sq {N : ℕ} (S : Fin N → FullData X W)
    (A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ) :
    ‖multistageKernelExpansion (r := r) H S A‖ ^ 2 =
      ∑ t : Fin T, ∑ i : Fin (r t),
        dotProduct (A t i)
          (kernelMatrix (stageKernel (X := X) (W := W) H t)
            (fun n ↦ prefixDataProj t (S n)) (fun n ↦ prefixDataProj t (S n)) *ᵥ A t i) := by
  rw [productRKHS_norm_sq]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multistageKernelExpansion_def]
  change ‖singleKernelExpansion (H := H t) (fun n ↦ prefixDataProj t (S n)) (A t i)‖ ^ 2 = _
  rw [norm_singleKernelExpansion_sq]
  congr 2; ext n m; rw [kernelMatrix_apply, kernelMatrix_apply, stageKernel_def]

/-- Finite-sample subspace inside `ProductRKHS H r` spanned by all stage-$t$, coordinate-$i$,
sample-$n$ atoms. -/
def multistageSampleSubspace {N : ℕ} (S : Fin N → FullData X W) :
    Submodule ℝ (ProductRKHS H r) :=
  Submodule.span ℝ
    (Set.range fun p : Σ t : Fin T, Fin (r t) × Fin N ↦
      productAtom H r p.1 p.2.1 (prefixDataProj p.1 (S p.2.2)))

theorem multistageSampleSubspace_def {N : ℕ} (S : Fin N → FullData X W) :
    multistageSampleSubspace (r := r) H S =
      Submodule.span ℝ
        (Set.range fun p : Σ t : Fin T, Fin (r t) × Fin N ↦
          productAtom H r p.1 p.2.1 (prefixDataProj p.1 (S p.2.2))) := by
  rw [multistageSampleSubspace]

/-- Finite dimensionality of `multistageSampleSubspace H S`. -/
instance instFiniteDimensionalMultistageSampleSubspace {N : ℕ} (S : Fin N → FullData X W) :
    FiniteDimensional ℝ (multistageSampleSubspace (r := r) H S) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma sum_productAtom_eq_multistageKernelExpansion {N : ℕ} (S : Fin N → FullData X W)
    (coeff : (Σ t : Fin T, Fin (r t) × Fin N) → ℝ) :
    (∑ p : Σ t : Fin T, Fin (r t) × Fin N,
        coeff p • productAtom H r p.1 p.2.1 (prefixDataProj p.1 (S p.2.2))) =
      multistageKernelExpansion H S (fun t ↦ Matrix.of fun i n ↦ coeff ⟨t, i, n⟩) := by
  refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
  rw [multistageKernelExpansion_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  change (∑ p : Σ s : Fin T, Fin (r s) × Fin N,
      (coeff p • productAtom H r p.1 p.2.1 (prefixDataProj p.1 (S p.2.2))) t i) =
    singleKernelExpansion (H := H t) (fun n ↦ prefixDataProj t (S n))
      (fun n ↦ coeff ⟨t, i, n⟩)
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [singleKernelExpansion_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
        coordEmbed_apply_same]
    · intro j _ hji
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
          coordEmbed_apply_of_ne_coord H r t hji.symm, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro s _ hst
    exact Finset.sum_eq_zero fun jn _ ↦ by
      rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
        coordEmbed_apply_of_ne_stage H r hst.symm, smul_zero]
  · intro ht; exact (ht (Finset.mem_univ t)).elim

/-- Equivalence between `u ∈ multistageSampleSubspace H S` and matrix representation
`multistageKernelExpansion H S A`. -/
theorem mem_multistageSampleSubspace_iff {N : ℕ} (S : Fin N → FullData X W)
    {u : ProductRKHS H r} :
    u ∈ multistageSampleSubspace (r := r) H S ↔
      ∃ A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ,
        u = multistageKernelExpansion H S A := by
  rw [multistageSampleSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨coeff, rfl⟩
    exact ⟨fun t ↦ Matrix.of fun i n ↦ coeff ⟨t, i, n⟩,
      sum_productAtom_eq_multistageKernelExpansion H S coeff⟩
  · rintro ⟨A, rfl⟩
    refine ⟨fun p ↦ A p.1 p.2.1 p.2.2, ?_⟩
    exact sum_productAtom_eq_multistageKernelExpansion H S (fun p ↦ A p.1 p.2.1 p.2.2)

/-- Stage- and coordinate-wise orthogonal projection onto the sample spans of $S$. -/
def multistageSampleProj {N : ℕ} (S : Fin N → FullData X W) (u : ProductRKHS H r) :
    ProductRKHS H r :=
  WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦
    RKHS.sampleProj (H t) (fun n ↦ prefixDataProj t (S n)) (u t i)

theorem multistageSampleProj_def {N : ℕ} (S : Fin N → FullData X W) (u : ProductRKHS H r) :
    multistageSampleProj H S u =
      WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦
        RKHS.sampleProj (H t) (fun n ↦ prefixDataProj t (S n)) (u t i) := by
  rw [multistageSampleProj]

theorem evalDecision_multistageSampleProj {N : ℕ} (S : Fin N → FullData X W)
    (u : ProductRKHS H r) (n : Fin N) :
    evalDecision H (multistageSampleProj H S u) (S n) = evalDecision H u (S n) := by
  ext t i
  rw [evalDecision_apply, evalStage_apply, evalDecision_apply, evalStage_apply,
    multistageSampleProj_def]
  change (RKHS.sampleProj (H t) (fun m ↦ prefixDataProj t (S m)) (u t i))
    (prefixDataProj t (S n)) = u t i (prefixDataProj t (S n))
  exact RKHS.sampleProj_apply_sample _ _ n

theorem multistageSampleProj_mem {N : ℕ} (S : Fin N → FullData X W) (u : ProductRKHS H r) :
    multistageSampleProj H S u ∈ multistageSampleSubspace (r := r) H S := by
  rw [mem_multistageSampleSubspace_iff]
  have hex : ∀ t : Fin T, ∀ i : Fin (r t), ∃ a : Fin N → ℝ,
      RKHS.sampleProj (H t) (fun n ↦ prefixDataProj t (S n)) (u t i) =
        singleKernelExpansion (H := H t) (fun n ↦ prefixDataProj t (S n)) a := fun t i ↦
    (mem_sampleSubspace_iff_exists_singleKernelExpansion _).mp (RKHS.sampleProj_mem (H := H t) _ _)
  choose a ha using hex
  refine ⟨fun t ↦ Matrix.of fun i n ↦ a t i n, ?_⟩
  refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
  rw [multistageSampleProj_def, multistageKernelExpansion_def]
  exact ha t i

theorem norm_multistageSampleProj_le {N : ℕ} (S : Fin N → FullData X W) (u : ProductRKHS H r) :
    ‖multistageSampleProj H S u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [productRKHS_norm_sq, productRKHS_norm_sq]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rw [multistageSampleProj_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_sampleProj_le _ _) 2

theorem norm_multistageSampleProj_lt_of_notMem {N : ℕ} (S : Fin N → FullData X W)
    {u : ProductRKHS H r} (hu : u ∉ multistageSampleSubspace (r := r) H S) :
    ‖multistageSampleProj H S u‖ < ‖u‖ := by
  have hlt_coord : ∃ (t : Fin T) (i : Fin (r t)),
      u t i ∉ RKHS.sampleSubspace (H t) (fun n ↦ prefixDataProj t (S n)) := by
    by_contra h_all
    push Not at h_all
    have hex : ∀ t i, ∃ a : Fin N → ℝ,
        u t i = singleKernelExpansion (H := H t) (fun n ↦ prefixDataProj t (S n)) a :=
      fun t i ↦ (mem_sampleSubspace_iff_exists_singleKernelExpansion _).mp (h_all t i)
    choose a ha using hex
    refine hu ((mem_multistageSampleSubspace_iff H S).mpr ⟨fun t ↦ Matrix.of fun i n ↦ a t i n, ?_⟩)
    refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
    rw [multistageKernelExpansion_def]
    exact ha t i
  obtain ⟨t₀, i₀, hnot⟩ := hlt_coord
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [productRKHS_norm_sq, productRKHS_norm_sq]
  refine Finset.sum_lt_sum (fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
  · rw [multistageSampleProj_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_sampleProj_le _ _) 2
  · refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [multistageSampleProj_def]
      exact pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_sampleProj_le _ _) 2
    · rw [multistageSampleProj_def]
      exact pow_lt_pow_left₀ (RKHS.norm_sampleProj_lt_of_notMem hnot) (norm_nonneg _) two_ne_zero

theorem multistageEmpRegObj_sampleProj_le {N : ℕ} (c : DecisionVec T r → FullData X W → ℝ)
    (S : Fin N → FullData X W) {lam : ℝ} (hlam : 0 ≤ lam) (u : ProductRKHS H r) :
    multistageEmpRegObj H c S lam (multistageSampleProj H S u) ≤
      multistageEmpRegObj H c S lam u := by
  simp only [multistageEmpRegObj_def, evalDecision_multistageSampleProj, add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_multistageSampleProj_le H S u) 2)
    (div_nonneg hlam zero_le_two)

/-- **Multistage Representer Theorem (Infimum equivalence `\eqref{directemp}`)**: for any cost $c$
and any $\lambda \ge 0$, the functional infimum over `ProductRKHS H r` equals the infimum over
matrix representations $\mathbf{u}_t(\cdot) = \mathbf{A}_t \mathbf{K}_t(\mathbf{S}_t, \cdot)$. -/
theorem iInf_multistageEmpRegObj_eq_iInf_matrix {N : ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (S : Fin N → FullData X W) {lam : ℝ}
    (hlam : 0 ≤ lam) (hbdd : BddBelow (Set.range (multistageEmpRegObj H c S lam))) :
    (⨅ u : ProductRKHS H r, multistageEmpRegObj H c S lam u) =
      ⨅ A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ,
        multistageEmpRegObj H c S lam (multistageKernelExpansion H S A) := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun A ↦ ciInf_le hbdd _
  · refine le_ciInf fun u ↦ ?_
    obtain ⟨A, hA⟩ := (mem_multistageSampleSubspace_iff H S).mp (multistageSampleProj_mem H S u)
    have hle := multistageEmpRegObj_sampleProj_le H c S hlam u
    rw [hA] at hle
    have hbddA : BddBelow (Set.range fun A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ ↦
        multistageEmpRegObj H c S lam (multistageKernelExpansion H S A)) := by
      rcases hbdd with ⟨B, hB⟩
      exact ⟨B, by rintro _ ⟨A, rfl⟩; exact hB ⟨_, rfl⟩⟩
    exact (ciInf_le hbddA A).trans hle

/-- **Multistage Representer Theorem (Minimizer structure)**: when $\lambda > 0$, every global
minimizer of `\eqref{directemp}` belongs to `multistageSampleSubspace H S`, and thus takes the
matrix form $\mathbf{u}_t(\cdot) = \mathbf{A}_t \mathbf{K}_t(\mathbf{S}_t, \cdot)$. -/
theorem mem_multistageSampleSubspace_of_isMinOn_multistageEmpRegObj {N : ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (S : Fin N → FullData X W) {lam : ℝ}
    (hlam : 0 < lam) {u : ProductRKHS H r}
    (hu : IsMinOn (multistageEmpRegObj H c S lam) Set.univ u) :
    ∃ A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ,
      u = multistageKernelExpansion H S A := by
  rw [← mem_multistageSampleSubspace_iff]
  by_contra hnot
  have hlt : multistageEmpRegObj H c S lam (multistageSampleProj H S u) <
      multistageEmpRegObj H c S lam u := by
    simp only [multistageEmpRegObj_def, evalDecision_multistageSampleProj, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (norm_multistageSampleProj_lt_of_notMem H S hnot) (norm_nonneg _)
        two_ne_zero)
      (div_pos hlam two_pos)
  exact hlt.not_ge (hu trivial)

/-- **Multistage Representer Theorem (Attainment under Lipschitz or bounded-below loss)**: for
$\lambda > 0$ and any $C$-Lipschitz continuous stagewise cost $c$, `\eqref{directemp}` attains a
global minimizer of the matrix form $\mathbf{u}_t(\cdot) =
\mathbf{A}_t \mathbf{K}_t(\mathbf{S}_t, \cdot)$. -/
theorem exists_isMinOn_multistageEmpRegObj_of_lipschitz {N : ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (S : Fin N → FullData X W) {lam : ℝ}
    (hlam : 0 < lam) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ n v₁ v₂, |c v₁ (S n) - c v₂ (S n)| ≤ C * ‖v₁ - v₂‖) :
    ∃ A : (t : Fin T) → Matrix (Fin (r t)) (Fin N) ℝ,
      IsMinOn (multistageEmpRegObj H c S lam) Set.univ (multistageKernelExpansion H S A) := by
  let Jsub : multistageSampleSubspace (r := r) H S → ℝ := fun u ↦
    multistageEmpRegObj H c S lam u.1
  have hcont_c (n : Fin N) : Continuous fun v : DecisionVec T r ↦ c v (S n) := by
    refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C)
      fun v₁ v₂ ↦ ?_)
    rw [Real.dist_eq, Real.coe_toNNReal C hC, dist_eq_norm]
    exact hlip n v₁ v₂
  have hJcont : Continuous Jsub := by
    have hev (n : Fin N) : Continuous fun u : multistageSampleSubspace (r := r) H S ↦
        evalDecision H u.1 (S n) := by
      rw [show (fun u : multistageSampleSubspace (r := r) H S ↦ evalDecision H u.1 (S n)) =
          fun u ↦ evalDecisionCLM H (S n) u.1 from
        funext fun u ↦ (evalDecisionCLM_apply H (S n) u.1).symm]
      exact (evalDecisionCLM H (S n)).continuous.comp continuous_subtype_val
    have hloss : Continuous fun u : multistageSampleSubspace (r := r) H S ↦
        (1 / (N : ℝ)) * ∑ n : Fin N, c (evalDecision H u.1 (S n)) (S n) :=
      continuous_const.mul (continuous_sum_real Finset.univ fun n _ ↦ (hcont_c n).comp (hev n))
    exact hloss.add (continuous_const.mul ((continuous_subtype_val.norm).pow 2))
  let K_S : ℝ := ∑ n : Fin N, ‖evalDecisionCLM (r := r) H (S n)‖
  let B₀ : ℝ := (1 / (N : ℝ)) * ∑ n : Fin N, c 0 (S n)
  let c0 : ℝ := multistageEmpRegObj H c S lam 0
  have hK_nn : 0 ≤ K_S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R : ℝ := max 1 ((2 * (C * K_S + |B₀| + |c0| + 1)) / lam)
  have hR : 0 ≤ R := le_max_of_le_left zero_le_one
  have hcoer : ∀ u : multistageSampleSubspace (r := r) H S, R ≤ ‖u‖ → Jsub 0 ≤ Jsub u := by
    intro u hu
    have hu_norm : R ≤ ‖u.1‖ := hu
    have hev_le (n : Fin N) : ‖evalDecision H u.1 (S n)‖ ≤ K_S * ‖u.1‖ := by
      have h1 : ‖evalDecision H u.1 (S n)‖ ≤ ‖evalDecisionCLM (r := r) H (S n)‖ * ‖u.1‖ := by
        rw [← evalDecisionCLM_apply H (S n) u.1]
        exact (evalDecisionCLM H (S n)).le_opNorm u.1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun m : Fin N ↦ ‖evalDecisionCLM (r := r) H (S m)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ n)) (norm_nonneg _))
    have hsum_lb : -C * K_S * ‖u.1‖ + B₀ ≤
        (1 / (N : ℝ)) * ∑ n : Fin N, c (evalDecision H u.1 (S n)) (S n) := by
      rcases eq_or_ne N 0 with rfl | hN
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, B₀]
        have : 0 ≤ C * K_S * ‖u.1‖ := by positivity
        linarith
      · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have each_n (n : Fin N) : -C * K_S * ‖u.1‖ + c 0 (S n) ≤
            c (evalDecision H u.1 (S n)) (S n) := by
          have h1 := hlip n (evalDecision H u.1 (S n)) 0
          rw [sub_zero, abs_sub_comm] at h1
          have h2 : c 0 (S n) - c (evalDecision H u.1 (S n)) (S n) ≤ C * (K_S * ‖u.1‖) :=
            (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left (hev_le n) hC))
          linarith
        have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ each_n n
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum
        have hdiv := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hNpos.le)
        rw [mul_add] at hdiv
        have hmulN : (1 / (N : ℝ)) * ((N : ℝ) * (-C * K_S * ‖u.1‖)) = -C * K_S * ‖u.1‖ := by
          field_simp [hNpos.ne']
        rw [hmulN] at hdiv
        exact hdiv
    have hquad : (lam / 2) * ‖u.1‖ ^ 2 ≥ C * K_S * ‖u.1‖ + |B₀| + |c0| := by
      have hR2 : (2 * (C * K_S + |B₀| + |c0| + 1)) / lam ≤ ‖u.1‖ :=
        (le_max_right _ _).trans hu_norm
      have hmul : 2 * (C * K_S + |B₀| + |c0| + 1) ≤ lam * ‖u.1‖ := by
        linarith [(div_le_iff₀ hlam).mp hR2]
      have hone : 1 ≤ ‖u.1‖ := (le_max_left _ _).trans hu_norm
      have hstep1 : C * K_S + |B₀| + |c0| ≤ (lam / 2) * ‖u.1‖ := by linarith
      have hstep2 : (C * K_S + |B₀| + |c0|) * ‖u.1‖ ≤ ((lam / 2) * ‖u.1‖) * ‖u.1‖ :=
        mul_le_mul_of_nonneg_right hstep1 (by positivity)
      have hbc : |B₀| + |c0| ≤ (|B₀| + |c0|) * ‖u.1‖ :=
        le_mul_of_one_le_right (by positivity) hone
      nlinarith [sq_nonneg ‖u.1‖]
    change c0 ≤ multistageEmpRegObj H c S lam u.1
    rw [multistageEmpRegObj_def]
    linarith [neg_abs_le B₀, le_abs_self c0]
  obtain ⟨uSub, huSub⟩ := exists_isMinOn_of_finiteDimensional_coercive hJcont hR hcoer
  obtain ⟨A, hA⟩ := (mem_multistageSampleSubspace_iff H S).mp uSub.2
  refine ⟨A, fun u _ ↦ ?_⟩
  rw [← hA]
  have h1 := huSub (mem_univ ⟨multistageSampleProj H S u, multistageSampleProj_mem H S u⟩)
  exact h1.trans (multistageEmpRegObj_sampleProj_le H c S hlam.le u)

end MultistageRepresenter

end Papers.arxiv_2303_06515
