module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zekun Shi, George Em
   Karniadakis, Kenji Kawaguchi, "Hutchinson Trace Estimation for High-Dimensional and
   High-Order Physics-Informed Neural Networks", arXiv:2312.14499 (v2),
   https://arxiv.org/abs/2312.14499, DOI: https://doi.org/10.1016/j.cma.2024.116883. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2312_14499.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Variance Comparison between HTE and SDGD

This module formalizes Section 3.3 and Appendices B.2–B.3 of Z. Hu, Z. Shi, G. E. Karniadakis,
and K. Kawaguchi, *Hutchinson Trace Estimation for High-Dimensional and High-Order
Physics-Informed Neural Networks* (`arXiv:2312.14499v2`), comparing Stochastic Dimension
Gradient Descent (SDGD) and Hutchinson Trace Estimation (HTE), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_14499.quadForm_sdgdBasisProbe`,
  `Papers.arxiv_2312_14499.sdgdBasisProbe_isIsotropicProbe`,
  `Papers.arxiv_2312_14499.hteTraceEst_sdgdBasisProbe_of_injective`:
  representation of SDGD via scaled standard basis probes $\sqrt{d}\, e_i$.
- `Papers.arxiv_2312_14499.sdgdMean`, `Papers.arxiv_2312_14499.sdgdVariance`,
  `Papers.arxiv_2312_14499.sdgdMean_eq_trace`,
  `Papers.arxiv_2312_14499.sdgdVariance_eq_diagonal_spread`,
  `Papers.arxiv_2312_14499.sdgdVariance_eq_zero_of_const_diag`,
  `Papers.arxiv_2312_14499.sdgdPaperFormula_counterexample`:
  unbiasedness and exact variance of the SDGD trace estimator over $B$-element index subsets,
  together with a counterexample to the misplaced square in `main.tex` Theorem `thm:sdgd_var`.
- `Papers.arxiv_2312_14499.IsRademacherVector.variance_quadForm`,
  `Papers.arxiv_2312_14499.variance_hteTraceEst_rademacher`,
  `Papers.arxiv_2312_14499.variance_hteTraceEst_rademacher_of_isSymm`,
  `Papers.arxiv_2312_14499.variance_hteTraceEst_rademacher_eq_zero_of_diag`,
  `Papers.arxiv_2312_14499.htePaperFormula_counterexample`:
  exact variance of the Rademacher HTE trace estimator and a counterexample showing the missing
  off-diagonal cross term $A_{ij} A_{ji}$ in `main.tex` Theorem `thm:hte_var`.
- `Papers.arxiv_2312_14499.exampleSol1`, `Papers.arxiv_2312_14499.exampleSol2`,
  `Papers.arxiv_2312_14499.exampleSol3`:
  the three 2D harmonic comparison examples comparing SDGD and HTE variance.

## Source correspondence

- `main.tex` Section 3.3.1 (lines 220–225): SDGD as a special case of HTE with probes
  $\sqrt{d}\, e_i$ sampled uniformly on $\{1, \dots, d\}$.
- `main.tex` Section 3.3.2 & Appendix B.2 (lines 234–252, 661–689): Theorem `thm:sdgd_var` and
  Remark 1 on SDGD variance.
- `main.tex` Section 3.3.2 & Appendix B.3 (lines 253–268, 691–726): Theorem `thm:hte_var` and
  Remark 2 on Rademacher HTE variance.
- `main.tex` Section 3.3.2 (lines 276–280): three 2D harmonic comparison functions.
-/

namespace Papers.arxiv_2312_14499

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal Matrix

public section

section SDGDAsHTE

variable {d : ℕ}

private lemma isFiniteMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) :
    IsFiniteMeasure (Measure.uniformOfFinset s) := by
  classical
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  by_cases hs : s.card = 0
  · simp [hs]
  · simp [ENNReal.div_self (Nat.cast_ne_zero.mpr hs) (ENNReal.natCast_ne_top _)]

private lemma integral_uniformOfFinset {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    ∫ a, f a ∂(Measure.uniformOfFinset s) = (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a := by
  classical
  cases nonempty_fintype α
  have : IsFiniteMeasure (Measure.uniformOfFinset s) := isFiniteMeasure_uniformOfFinset s
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  have h1 : ∀ a : α,
      (Measure.uniformOfFinset s).real {a} • f a =
        if a ∈ s then (s.card : ℝ)⁻¹ * f a else 0 := by
    intro a
    rw [Measure.real, Measure.uniformOfFinset_apply_singleton]
    split_ifs with ha
    · simp [ENNReal.toReal_inv]
    · simp
  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Evaluating the quadratic form $v^{\mathsf{T}} A v$ at the scaled basis probe
$\sqrt{d}\, e_i$ yields $d\, A_{ii}$ (`main.tex` line 220). -/
theorem quadForm_sdgdBasisProbe (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    quadForm A (sdgdBasisProbe d i) = (d : ℝ) * A i i := by
  rw [sdgdBasisProbe_def, quadForm_single, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- For $d > 0$, the scaled basis probe $i \mapsto \sqrt{d}\, e_i$ under the uniform discrete
distribution on $\{1, \dots, d\}$ is an isotropic probe, i.e., $\mathbb{E}[v v^{\mathsf{T}}] = I_d$
(`main.tex` line 220). -/
theorem sdgdBasisProbe_isIsotropicProbe (hd : 0 < d) :
    IsIsotropicProbe (Measure.uniformOfFinset (Finset.univ : Finset (Fin d)))
      (fun i : Fin d ↦ sdgdBasisProbe d i) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin d))) :=
    isFiniteMeasure_uniformOfFinset _
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine memLp_of_bounded (a := -Real.sqrt d) (b := Real.sqrt d)
      (Filter.Eventually.of_forall fun k ↦ ?_)
      (Measurable.of_discrete.aestronglyMeasurable) 2
    rw [Set.mem_Icc]
    by_cases hki : i = k
    · subst hki
      simp [Real.sqrt_nonneg]
    · simp [sdgdBasisProbe_apply_of_ne d hki, Real.sqrt_nonneg]
  · rw [integral_uniformOfFinset, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single i]
      · simp [Real.mul_self_sqrt (Nat.cast_nonneg d), inv_mul_cancel₀ hd_ne]
      · intro k _ hki
        simp [sdgdBasisProbe_apply_of_ne d hki.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, Finset.sum_eq_zero]
      intro k _
      by_cases hki : i = k
      · subst hki
        simp [sdgdBasisProbe_apply_of_ne d (Ne.symm hij)]
      · simp [sdgdBasisProbe_apply_of_ne d hki]

/-- When $V$ basis probes are sampled without replacement via an injective map
$\iota : \mathrm{Fin}\, V \to \mathrm{Fin}\, d$, the Hutchinson trace estimator coincides with the
SDGD trace estimator on $I = \mathrm{im}(\iota)$ (`main.tex` lines 220–222). -/
theorem hteTraceEst_sdgdBasisProbe_of_injective {V : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {ι : Fin V → Fin d} (hι : Function.Injective ι) :
    hteTraceEst A V (fun k ↦ sdgdBasisProbe d (ι k)) =
      sdgdTraceEst A (Finset.univ.image ι) := by
  rw [hteTraceEst_def, sdgdTraceEst_def]
  simp_rw [quadForm_sdgdBasisProbe]
  rw [← Finset.mul_sum, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin,
    Finset.sum_image (fun a _ b _ h ↦ hι h)]
  ring

end SDGDAsHTE

section SDGDVariance

variable {d : ℕ}

/-- Population mean of the SDGD trace estimator over all $B$-element index subsets
$I \subseteq \{1, \dots, d\}$ (`main.tex` line 242). -/
@[expose] noncomputable def sdgdMean (A : Matrix (Fin d) (Fin d) ℝ) (B : ℕ) : ℝ :=
  (1 / (Nat.choose d B : ℝ)) *
    ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I

theorem sdgdMean_def (A : Matrix (Fin d) (Fin d) ℝ) (B : ℕ) :
    sdgdMean A B =
      (1 / (Nat.choose d B : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I :=
  rfl

/-- True population variance $\mathbb{V}[\frac{d}{B}\sum_{i \in I} A_{ii}]$ of the SDGD trace
estimator over uniformly sampled $B$-element subsets $I \subseteq \{1, \dots, d\}$
(corrected form of `main.tex` Theorem `thm:sdgd_var`, line 242). -/
@[expose] noncomputable def sdgdVariance (A : Matrix (Fin d) (Fin d) ℝ) (B : ℕ) : ℝ :=
  (1 / (Nat.choose d B : ℝ)) *
    ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, (sdgdTraceEst A I - A.trace) ^ 2

theorem sdgdVariance_def (A : Matrix (Fin d) (Fin d) ℝ) (B : ℕ) :
    sdgdVariance A B =
      (1 / (Nat.choose d B : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, (sdgdTraceEst A I - A.trace) ^ 2 :=
  rfl

/-- Formula printed in `main.tex` Theorem `thm:sdgd_var` (line 242), which places the square
outside the sum over $B$-element subsets $I$. -/
@[expose] noncomputable def sdgdPaperFormula (A : Matrix (Fin d) (Fin d) ℝ) (B : ℕ) : ℝ :=
  (1 / (Nat.choose d B : ℝ)) *
    (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I - A.trace) ^ 2

theorem sdgdPaperFormula_def (A : Matrix (Fin d) (Fin d) ℝ) (B : ℕ) :
    sdgdPaperFormula A B =
      (1 / (Nat.choose d B : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I - A.trace) ^ 2 :=
  rfl

private lemma sum_powersetCard_sum_diag (a : Fin d → ℝ) {B : ℕ} (hB : 1 ≤ B) :
    (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, ∑ i ∈ I, a i) =
      (Nat.choose (d - 1) (B - 1) : ℝ) * ∑ i : Fin d, a i := by
  classical
  have hswap : (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, ∑ i ∈ I, a i) =
      ∑ i : Fin d,
        ∑ I ∈ ((Finset.univ : Finset (Fin d)).powersetCard B).filter ({i} ⊆ ·), a i := by
    simp_rw [Finset.singleton_subset_iff, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul,
    Finset.card_filter_powersetCard_subset {i} Finset.univ B (Finset.subset_univ _) (by simpa)]
  simp

private lemma choose_mul_eq_choose_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * (Nat.choose n k : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnat : (k' + 1) * Nat.choose (n' + 1) (k' + 1) = (n' + 1) * Nat.choose n' k' := by
    rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq]
  exact_mod_cast hnat

/-- **Unbiasedness of SDGD** (`main.tex` line 237): for $1 \le B \le d$, the average of the SDGD
trace estimator over all $\binom{d}{B}$ subsets of size $B$ equals $\mathrm{Tr}(A)$. -/
theorem sdgdMean_eq_trace (A : Matrix (Fin d) (Fin d) ℝ) {B : ℕ} (hB1 : 1 ≤ B) (hBd : B ≤ d) :
    sdgdMean A B = A.trace := by
  rw [sdgdMean_def]
  have hsum : (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I) =
      ((d : ℝ) / (B : ℝ)) * ((Nat.choose (d - 1) (B - 1) : ℝ) * A.trace) := by
    have h1 : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B,
        sdgdTraceEst A I = ((d : ℝ) / (B : ℝ)) * ∑ i ∈ I, A i i := by
      intro I hI
      rw [sdgdTraceEst_def, (Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_powersetCard_sum_diag (fun i ↦ A i i) hB1]
    simp [Matrix.trace, Matrix.diag]
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose d B : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hBd))
  have hrel := choose_mul_eq_choose_pred hB1 hBd
  rw [hsum]
  calc
    (1 / (Nat.choose d B : ℝ)) *
        (((d : ℝ) / (B : ℝ)) * ((Nat.choose (d - 1) (B - 1) : ℝ) * A.trace))
      = (((d : ℝ) * (Nat.choose (d - 1) (B - 1) : ℝ)) /
          ((B : ℝ) * (Nat.choose d B : ℝ))) * A.trace := by ring
    _ = (((B : ℝ) * (Nat.choose d B : ℝ)) / ((B : ℝ) * (Nat.choose d B : ℝ))) * A.trace := by
        rw [hrel]
    _ = A.trace := by
        rw [div_self (mul_ne_zero hB_ne hch_ne), one_mul]

/-- Connection between `sdgdVariance` and `ProbabilityTheory.variance` under the uniform
distribution on $B$-element index subsets (`main.tex` line 242). -/
theorem sdgdVariance_eq_variance (A : Matrix (Fin d) (Fin d) ℝ) {B : ℕ}
    (hB1 : 1 ≤ B) (hBd : B ≤ d) :
    sdgdVariance A B =
      variance (sdgdTraceEst A)
        (Measure.uniformOfFinset ((Finset.univ : Finset (Fin d)).powersetCard B)) := by
  set S : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard B
  have hScard : S.card = Nat.choose d B := by simp [S]
  have hint : ∫ I, sdgdTraceEst A I ∂(Measure.uniformOfFinset S) = A.trace := by
    rw [integral_uniformOfFinset, hScard, ← one_div]
    exact sdgdMean_eq_trace A hB1 hBd
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hint, integral_uniformOfFinset,
    hScard, ← one_div, sdgdVariance_def]

private lemma sum_powersetCard_sq_sum_diag (a : Fin d → ℝ) {B : ℕ} (hB2 : 2 ≤ B) :
    (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, (∑ i ∈ I, a i) ^ 2) =
      (Nat.choose (d - 1) (B - 1) : ℝ) * ∑ i : Fin d, a i ^ 2 +
        (Nat.choose (d - 2) (B - 2) : ℝ) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, a i * a j := by
  classical
  have hexp : ∀ I : Finset (Fin d),
      (∑ i ∈ I, a i) ^ 2 = ∑ i ∈ I, a i ^ 2 + ∑ i ∈ I, ∑ j ∈ I.erase i, a i * a j := by
    intro I
    rw [sq, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase I (fun j ↦ a i * a j) hi, sq]
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [sum_powersetCard_sum_diag (fun i ↦ a i ^ 2) (by omega)]
  congr 1
  have hswap :
      (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B,
        ∑ i ∈ I, ∑ j ∈ I.erase i, a i * a j) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        ∑ I ∈ ((Finset.univ : Finset (Fin d)).powersetCard B).filter ({i, j} ⊆ ·),
          a i * a j := by
    have h1 : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B,
        (∑ i ∈ I, ∑ j ∈ I.erase i, a i * a j) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            if {i, j} ⊆ I then a i * a j else 0 := by
      intro I _
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have her : I.erase i ⊆ Finset.univ.erase i :=
          Finset.erase_subset_erase i (Finset.subset_univ I)
        rw [← Finset.sum_subset her]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjI : j ∈ I := Finset.mem_of_mem_erase hj
          have hsub : ({i, j} : Finset (Fin d)) ⊆ I := Finset.insert_subset hi (by simpa)
          simp [hsub]
        · intro j hj hjn
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjI : j ∉ I := fun h ↦ hjn (Finset.mem_erase.mpr ⟨hne, h⟩)
          have hnsub : ¬ ({i, j} : Finset (Fin d)) ⊆ I := fun h ↦
            hjI (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
          simp [hnsub]
      · intro i _ hiI
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnsub : ¬ ({i, j} : Finset (Fin d)) ⊆ I := fun h ↦
          hiI (h (Finset.mem_insert_self i _))
        simp [hnsub]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hcard : ({i, j} : Finset (Fin d)).card = 2 := Finset.card_pair hji.symm
  rw [Finset.sum_const, nsmul_eq_mul,
    Finset.card_filter_powersetCard_subset {i, j} Finset.univ B (Finset.subset_univ _)
      (by simp [hcard, hB2])]
  simp [hcard]

/-- **Exact SDGD variance formula** (corrected `main.tex` Theorem `thm:sdgd_var`, line 242):
for $d \ge 2$ and $1 \le B \le d$,
$$\mathbb{V}\left[\frac{d}{B}\sum_{i \in I} A_{ii}\right]
  = \frac{d(d - B)}{B(d - 1)} \sum_{i=1}^d \left(A_{ii} - \frac{\mathrm{Tr}(A)}{d}\right)^2.$$ -/
theorem sdgdVariance_eq_diagonal_spread (A : Matrix (Fin d) (Fin d) ℝ)
    {B : ℕ} (hd : 2 ≤ d) (hB1 : 1 ≤ B) (hBd : B ≤ d) :
    sdgdVariance A B =
      (((d : ℝ) * ((d : ℝ) - (B : ℝ))) / ((B : ℝ) * ((d : ℝ) - 1))) *
        ∑ i : Fin d, (A i i - A.trace / (d : ℝ)) ^ 2 := by
  classical
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose d B : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hBd))
  have hrhs_diag : (∑ i : Fin d, (A i i - A.trace / (d : ℝ)) ^ 2) =
      (∑ i : Fin d, A i i ^ 2) - A.trace ^ 2 / (d : ℝ) := by
    have htr : (∑ i : Fin d, A i i) = A.trace := rfl
    calc
      ∑ i : Fin d, (A i i - A.trace / (d : ℝ)) ^ 2
        = ∑ i : Fin d, (A i i ^ 2 - 2 * (A.trace / (d : ℝ)) * A i i +
            (A.trace / (d : ℝ)) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin d, A i i ^ 2) - 2 * (A.trace / (d : ℝ)) * (∑ i : Fin d, A i i) +
            (d : ℝ) * (A.trace / (d : ℝ)) ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin d, A i i ^ 2) - A.trace ^ 2 / (d : ℝ) := by
          rw [htr]
          field_simp [hd_ne]
          ring
  by_cases hB_eq1 : B = 1
  · subst hB_eq1
    rw [sdgdVariance_def, Finset.powersetCard_one, Finset.sum_map, Nat.choose_one_right]
    simp_rw [Function.Embedding.coeFn_mk, sdgdTraceEst_def, Finset.card_singleton, Nat.cast_one,
      div_one, Finset.sum_singleton]
    have hsum_sq : (∑ i : Fin d, ((d : ℝ) * A i i - A.trace) ^ 2) =
        (d : ℝ) ^ 2 * ((∑ i : Fin d, A i i ^ 2) - A.trace ^ 2 / (d : ℝ)) := by
      have htr : (∑ i : Fin d, A i i) = A.trace := rfl
      calc
        ∑ i : Fin d, ((d : ℝ) * A i i - A.trace) ^ 2
          = ∑ i : Fin d, ((d : ℝ) ^ 2 * A i i ^ 2 - 2 * (d : ℝ) * A.trace * A i i +
              A.trace ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (d : ℝ) ^ 2 * (∑ i : Fin d, A i i ^ 2) -
              2 * (d : ℝ) * A.trace * (∑ i : Fin d, A i i) + (d : ℝ) * A.trace ^ 2 := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (d : ℝ) ^ 2 * ((∑ i : Fin d, A i i ^ 2) - A.trace ^ 2 / (d : ℝ)) := by
            rw [htr]
            field_simp [hd_ne]
            ring
    rw [hsum_sq, hrhs_diag]
    field_simp [hd_ne, hd1_ne]
  · have hB2 : 2 ≤ B := by omega
    have hrel1 : (B : ℝ) * (Nat.choose d B : ℝ) = (d : ℝ) * (Nat.choose (d - 1) (B - 1) : ℝ) :=
      choose_mul_eq_choose_pred hB1 hBd
    have hrel2 : ((B : ℝ) - 1) * (Nat.choose (d - 1) (B - 1) : ℝ) =
        ((d : ℝ) - 1) * (Nat.choose (d - 2) (B - 2) : ℝ) := by
      have h1 : 1 ≤ B - 1 := by omega
      have h2 : B - 1 ≤ d - 1 := by omega
      have hsub : d - 1 - 1 = d - 2 := by omega
      have hsubB : B - 1 - 1 = B - 2 := by omega
      have hr := choose_mul_eq_choose_pred h1 h2
      rw [hsub, hsubB] at hr
      have hcastB : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by simp [Nat.cast_sub hB1]
      have hcastd : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ d)]
      rw [hcastB, hcastd] at hr
      exact hr
    have hoff : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, A i i * A j j) =
        A.trace ^ 2 - ∑ i : Fin d, A i i ^ 2 := by
      have htr : (∑ i : Fin d, A i i) = A.trace := rfl
      have hsplit : A.trace ^ 2 =
          (∑ i : Fin d, A i i ^ 2) + ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, A i i * A j j := by
        rw [← htr, sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i i * A j j) (Finset.mem_univ i), sq]
      linarith
    have hvar_exp : sdgdVariance A B =
        (1 / (Nat.choose d B : ℝ)) *
          (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I ^ 2) -
          A.trace ^ 2 := by
      have hexp : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B,
          (sdgdTraceEst A I - A.trace) ^ 2 =
            sdgdTraceEst A I ^ 2 - 2 * A.trace * sdgdTraceEst A I + A.trace ^ 2 := by
        intro I _
        ring
      rw [sdgdVariance_def, Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmean : (1 / (Nat.choose d B : ℝ)) *
          ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I = A.trace :=
        sdgdMean_eq_trace A hB1 hBd
      calc
        (1 / (Nat.choose d B : ℝ)) *
            ((∑ I ∈ Finset.univ.powersetCard B, sdgdTraceEst A I ^ 2) -
              2 * A.trace * ∑ I ∈ Finset.univ.powersetCard B, sdgdTraceEst A I +
              (Nat.choose d B : ℝ) * A.trace ^ 2)
          = (1 / (Nat.choose d B : ℝ)) *
              (∑ I ∈ Finset.univ.powersetCard B, sdgdTraceEst A I ^ 2) -
              2 * A.trace * ((1 / (Nat.choose d B : ℝ)) *
                ∑ I ∈ Finset.univ.powersetCard B, sdgdTraceEst A I) +
              ((Nat.choose d B : ℝ) / (Nat.choose d B : ℝ)) * A.trace ^ 2 := by ring
        _ = (1 / (Nat.choose d B : ℝ)) *
              (∑ I ∈ Finset.univ.powersetCard B, sdgdTraceEst A I ^ 2) - A.trace ^ 2 := by
            rw [hmean, div_self hch_ne]
            ring
    have hsum_est2 :
        (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B, sdgdTraceEst A I ^ 2) =
          ((d : ℝ) / (B : ℝ)) ^ 2 *
            ((Nat.choose (d - 1) (B - 1) : ℝ) * ∑ i : Fin d, A i i ^ 2 +
              (Nat.choose (d - 2) (B - 2) : ℝ) *
                (A.trace ^ 2 - ∑ i : Fin d, A i i ^ 2)) := by
      have h1 : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B,
          sdgdTraceEst A I ^ 2 = ((d : ℝ) / (B : ℝ)) ^ 2 * (∑ i ∈ I, A i i) ^ 2 := by
        intro I hI
        rw [sdgdTraceEst_def, (Finset.mem_powersetCard.mp hI).2]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
        sum_powersetCard_sq_sum_diag (fun i ↦ A i i) hB2, hoff]
    rw [hvar_exp, hsum_est2, hrhs_diag]
    have hch1_eq : (Nat.choose (d - 1) (B - 1) : ℝ) =
        ((B : ℝ) * (Nat.choose d B : ℝ)) / (d : ℝ) := by
      field_simp [hd_ne]
      linarith
    have hch2_eq : (Nat.choose (d - 2) (B - 2) : ℝ) =
        (((B : ℝ) - 1) * (B : ℝ) * (Nat.choose d B : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [hch1_eq] at hrel2
      field_simp [hd_ne, hd1_ne] at hrel2 ⊢
      linarith
    rw [hch1_eq, hch2_eq]
    field_simp [hd_ne, hd1_ne, hB_ne, hch_ne]
    ring

/-- **Remark 1** (`main.tex` line 251): when all diagonal entries of $A$ are equal and
$1 \le B$, the SDGD trace estimator has zero variance. -/
theorem sdgdVariance_eq_zero_of_const_diag (A : Matrix (Fin d) (Fin d) ℝ) {B : ℕ}
    (hB : 1 ≤ B) (c : ℝ) (hdiag : ∀ i : Fin d, A i i = c) :
    sdgdVariance A B = 0 := by
  rw [sdgdVariance_def]
  have htr : A.trace = (d : ℝ) * c := by
    simp [Matrix.trace, Matrix.diag, hdiag]
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  suffices hzero : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard B,
      (sdgdTraceEst A I - A.trace) ^ 2 = 0 by
    simp [Finset.sum_eq_zero hzero]
  intro I hI
  rw [sdgdTraceEst_def, (Finset.mem_powersetCard.mp hI).2, htr]
  simp only [hdiag, Finset.sum_const, (Finset.mem_powersetCard.mp hI).2, nsmul_eq_mul]
  have heq : ((d : ℝ) / (B : ℝ)) * ((B : ℝ) * c) - (d : ℝ) * c = 0 := by
    field_simp [hB_ne]
    ring
  rw [heq, sq, mul_zero]

/-- **Counterexample to `main.tex` Theorem `thm:sdgd_var` (line 242)**:
for $A = \mathrm{diag}(-2, 2)$ and $B = 1$, the true SDGD variance is $16$, whereas the formula
printed in `main.tex` line 242 evaluates to $0$. -/
theorem sdgdPaperFormula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, 2]
    sdgdVariance A 1 = 16 ∧ sdgdPaperFormula A 1 = 0 := by
  intro A
  have hA0 : A 0 0 = -2 := by simp [A]
  have hA1 : A 1 1 = 2 := by simp [A]
  have htr : A.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hA0, hA1]
  have hvar : sdgdVariance A 1 = 16 := by
    rw [sdgdVariance_eq_diagonal_spread A (by omega) (by omega) (by omega), htr,
      Fin.sum_univ_two, hA0, hA1]
    norm_num
  have hmean : sdgdMean A 1 = A.trace := sdgdMean_eq_trace A (by omega) (by omega)
  have hsum : (∑ I ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1, sdgdTraceEst A I) = 0 := by
    rw [sdgdMean_def, Nat.choose_one_right] at hmean
    linarith
  have hpaper : sdgdPaperFormula A 1 = 0 := by
    rw [sdgdPaperFormula_def, hsum, htr]
    norm_num
  exact ⟨hvar, hpaper⟩

end SDGDVariance

section RademacherHTEVariance

variable {d : ℕ}

private def offDiagBilin (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, A i j * v i * v j

private lemma quadForm_sub_trace_ae_eq_offDiagBilin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsRademacherVector P v)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (fun ω ↦ quadForm A (v ω) - A.trace) =ᵐ[P] fun ω ↦ offDiagBilin A (v ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin d, v ω i ^ 2 = 1 :=
    ae_all_iff.mpr fun i ↦ hv.ae_sq_eq_one i
  filter_upwards [hall] with ω hω
  simp only [quadForm_apply, Matrix.trace, Matrix.diag, offDiagBilin]
  have hsplit : (∑ i : Fin d, ∑ j : Fin d, A i j * v ω i * v ω j) =
      (∑ i : Fin d, A i i) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, A i j * v ω i * v ω j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * v ω i * v ω j) (Finset.mem_univ i)]
    congr 1
    calc
      A i i * v ω i * v ω i = A i i * (v ω i ^ 2) := by ring
      _ = A i i := by rw [hω i, mul_one]
  linarith

private lemma IsRademacherVector.integral_four_mul_of_unique {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ}
    (hv : IsRademacherVector P v) {a b c e : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) :
    ∫ ω, v ω a * (v ω b * v ω c * v ω e) ∂P = 0 := by
  classical
  have ha1 : ∫ ω, v ω a ∂P = 0 := by simpa using hv.integral_pow_coord a 1
  by_cases hbc : b = c
  · subst hbc
    have hae_eq : (fun ω ↦ v ω a * (v ω b * v ω b * v ω e)) =ᵐ[P] fun ω ↦ v ω a * v ω e := by
      filter_upwards [hv.ae_sq_eq_one b] with ω hω
      calc
        v ω a * (v ω b * v ω b * v ω e) = v ω a * (v ω b ^ 2 * v ω e) := by ring
        _ = v ω a * v ω e := by rw [hω, one_mul]
    rw [integral_congr_ae hae_eq, hv.isIsotropicProbe.integral_mul_coord a e,
      ite_eq_right_iff.mpr fun h ↦ absurd h hae]
  · by_cases hbe : b = e
    · subst hbe
      have hae_eq : (fun ω ↦ v ω a * (v ω b * v ω c * v ω b)) =ᵐ[P]
          fun ω ↦ v ω a * v ω c := by
        filter_upwards [hv.ae_sq_eq_one b] with ω hω
        calc
          v ω a * (v ω b * v ω c * v ω b) = v ω a * (v ω b ^ 2 * v ω c) := by ring
          _ = v ω a * v ω c := by rw [hω, one_mul]
      rw [integral_congr_ae hae_eq, hv.isIsotropicProbe.integral_mul_coord a c,
        ite_eq_right_iff.mpr fun h ↦ absurd h hac]
    · by_cases hce : c = e
      · subst hce
        have hae_eq : (fun ω ↦ v ω a * (v ω b * v ω c * v ω c)) =ᵐ[P]
            fun ω ↦ v ω a * v ω b := by
          filter_upwards [hv.ae_sq_eq_one c] with ω hω
          calc
            v ω a * (v ω b * v ω c * v ω c) = v ω a * (v ω c ^ 2 * v ω b) := by ring
            _ = v ω a * v ω b := by rw [hω, one_mul]
        rw [integral_congr_ae hae_eq, hv.isIsotropicProbe.integral_mul_coord a b,
          ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      · set s : Finset (Fin d) := ({b, c, e} : Finset (Fin d))
        have ha_notMem : a ∉ s := by simp [s, hab, hac, hae]
        have hind : (∏ j ∈ s, fun ω ↦ v ω j) ⟂ᵢ[P] (fun ω ↦ v ω a) :=
          hv.1.indepFun_finsetProd_of_notMem₀ (fun i ↦ hv.aemeasurable_coord i) ha_notMem
        have hprod : ∀ ω, v ω a * (v ω b * v ω c * v ω e) =
            (∏ j ∈ s, v ω j) * v ω a := by
          intro ω
          have hmem1 : b ∉ ({c, e} : Finset (Fin d)) := by simp [hbc, hbe]
          have hmem2 : c ∉ ({e} : Finset (Fin d)) := by simp [hce]
          simp only [s, Finset.prod_insert hmem1, Finset.prod_insert hmem2, Finset.prod_singleton]
          ring
        simp_rw [hprod]
        have haesm_prod : AEStronglyMeasurable (∏ j ∈ s, fun ω ↦ v ω j) P := by
          have heq : (∏ j ∈ s, fun ω ↦ v ω j) = fun ω ↦ ∏ j ∈ s, v ω j := by
            ext ω
            simp [Finset.prod_apply]
          rw [heq]
          exact Finset.aestronglyMeasurable_fun_prod s fun j _ ↦
            (hv.aemeasurable_coord j).aestronglyMeasurable
        have hmul_int := hind.integral_fun_mul_eq_mul_integral haesm_prod
          (hv.aemeasurable_coord a).aestronglyMeasurable
        simp only [Finset.prod_apply, ha1, mul_zero] at hmul_int
        exact hmul_int

private lemma IsRademacherVector.integral_offDiag_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → Fin d → ℝ}
    (hv : IsRademacherVector P v) {i j k l : Fin d} (hij : i ≠ j) :
    ∫ ω, (v ω i * v ω j) * (v ω k * v ω l) ∂P =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0 := by
  by_cases hmatch : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmatch h]
    have hae1 : (fun ω ↦ (v ω i * v ω j) * (v ω k * v ω l)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hv.ae_sq_eq_one i, hv.ae_sq_eq_one j] with ω hi hj
      rcases hmatch with ⟨hki, hlj⟩ | ⟨hkj, hli⟩
      · rw [hki, hlj]
        calc
          (v ω i * v ω j) * (v ω i * v ω j) = v ω i ^ 2 * v ω j ^ 2 := by ring
          _ = 1 := by rw [hi, hj, mul_one]
      · rw [hkj, hli]
        calc
          (v ω i * v ω j) * (v ω j * v ω i) = v ω i ^ 2 * v ω j ^ 2 := by ring
          _ = 1 := by rw [hi, hj, mul_one]
    rw [integral_congr_ae hae1, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmatch]
    push Not at hmatch
    obtain ⟨h1, h2⟩ := hmatch
    by_cases hik : i = k
    · have hjl : j ≠ l := fun h ↦ h1 hik.symm h.symm
      have hji : j ≠ i := hij.symm
      have hjk : j ≠ k := hik ▸ hji
      have heq : ∀ ω, (v ω i * v ω j) * (v ω k * v ω l) =
          v ω j * (v ω i * v ω k * v ω l) := fun ω ↦ by ring
      simp_rw [heq]
      exact hv.integral_four_mul_of_unique hji hjk hjl
    · by_cases hil : i = l
      · have hjk : j ≠ k := fun h ↦ h2 h.symm hil.symm
        have hji : j ≠ i := hij.symm
        have hjl : j ≠ l := hil ▸ hji
        have heq : ∀ ω, (v ω i * v ω j) * (v ω k * v ω l) =
            v ω j * (v ω i * v ω k * v ω l) := fun ω ↦ by ring
        simp_rw [heq]
        exact hv.integral_four_mul_of_unique hji hjk hjl
      · have heq : ∀ ω, (v ω i * v ω j) * (v ω k * v ω l) =
            v ω i * (v ω j * v ω k * v ω l) := fun ω ↦ by ring
        simp_rw [heq]
        exact hv.integral_four_mul_of_unique hij hik hil

/-- **Single-sample Rademacher HTE variance** (`main.tex` line 719, corrected): for a
$d$-dimensional Rademacher vector $v$,
$$\mathbb{V}[v^{\mathsf{T}} A v] = \sum_{i \ne j} (A_{ij}^2 + A_{ij} A_{ji}).$$ -/
theorem IsRademacherVector.variance_quadForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → Fin d → ℝ}
    (hv : IsRademacherVector P v) (A : Matrix (Fin d) (Fin d) ℝ) :
    variance (fun ω ↦ quadForm A (v ω)) P =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (A i j ^ 2 + A i j * A j i) := by
  have haesm_v : ∀ i : Fin d, AEStronglyMeasurable (fun ω ↦ v ω i) P :=
    fun i ↦ (hv.aemeasurable_coord i).aestronglyMeasurable
  have haesm_q : AEStronglyMeasurable (fun ω ↦ quadForm A (v ω)) P := by
    simp_rw [quadForm_apply]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    exact ((aestronglyMeasurable_const.mul (haesm_v i)).mul (haesm_v j))
  have haesm_off : AEStronglyMeasurable (fun ω ↦ offDiagBilin A (v ω)) P := by
    simp_rw [offDiagBilin]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    exact ((aestronglyMeasurable_const.mul (haesm_v i)).mul (haesm_v j))
  have hmemLp_prod : ∀ i j : Fin d, MemLp (fun ω ↦ v ω i * v ω j) 2 P := by
    intro i j
    refine memLp_of_bounded (a := -1) (b := 1) ?_ ((haesm_v i).mul (haesm_v j)) 2
    filter_upwards [hv.ae_eq_one_or_neg_one i, hv.ae_eq_one_or_neg_one j] with ω hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]
  have hint_off : ∫ ω, offDiagBilin A (v ω) ∂P = 0 := by
    simp_rw [offDiagBilin]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
      simpa [mul_assoc] using (hv.isIsotropicProbe.integrable_mul_coord i j).const_mul (A i j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ by
      simpa [mul_assoc] using (hv.isIsotropicProbe.integrable_mul_coord i j).const_mul (A i j)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have heq : (fun ω ↦ A i j * v ω i * v ω j) = fun ω ↦ A i j * (v ω i * v ω j) := by
      ext ω; ring
    rw [heq, integral_const_mul, hv.isIsotropicProbe.integral_mul_coord i j,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]
  rw [← variance_sub_const haesm_q A.trace,
    variance_congr (quadForm_sub_trace_ae_eq_offDiagBilin hv A),
    variance_of_integral_eq_zero haesm_off.aemeasurable hint_off]
  have hsq_exp : ∀ ω, (offDiagBilin A (v ω)) ^ 2 =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        ∑ k : Fin d, ∑ l ∈ Finset.univ.erase k,
          (A i j * A k l) * ((v ω i * v ω j) * (v ω k * v ω l)) := by
    intro ω
    simp only [offDiagBilin, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint4 : ∀ (i j k l : Fin d),
      Integrable (fun ω ↦ (A i j * A k l) * ((v ω i * v ω j) * (v ω k * v ω l))) P := by
    intro i j k l
    exact ((hmemLp_prod i j).integrable_mul (hmemLp_prod k l)).const_mul (A i j * A k l)
  simp_rw [hsq_exp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint4 i j k l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hint4 i j k l]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint4 i j k l]
  have hinner : ∀ k : Fin d,
      (∫ ω, ∑ l ∈ Finset.univ.erase k,
        (A i j * A k l) * ((v ω i * v ω j) * (v ω k * v ω l)) ∂P) =
      (if k = i then A i j ^ 2 else 0) + (if k = j then A i j * A j i else 0) := by
    intro k
    rw [integral_finsetSum _ fun l _ ↦ hint4 i j k l]
    have hterm : ∀ l ∈ Finset.univ.erase k,
        (∫ ω, (A i j * A k l) * ((v ω i * v ω j) * (v ω k * v ω l)) ∂P) =
        (A i j * A k l) * (if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0) := by
      intro l _
      rw [integral_const_mul, hv.integral_offDiag_four hij]
    rw [Finset.sum_congr rfl hterm]
    by_cases hki : k = i
    · rw [hki]
      simp only [↓reduceIte, hij, add_zero]
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro l hl hlj
        have hli : l ≠ i := (Finset.mem_erase.mp hl).1
        simp [hlj, hli]
      · intro hjn
        exact absurd hj hjn
    · by_cases hkj : k = j
      · rw [hkj]
        simp only [hij.symm, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · simp [hij]
        · intro l hl hli
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          simp [hlj, hli]
        · intro hin
          exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hin
      · simp only [hki, hkj, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'

private lemma measurable_quadForm (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (quadForm A) := by
  have heq : quadForm A = fun v : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * v i * v j := by
    ext v
    exact quadForm_apply A v
  rw [heq]
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact (measurable_const.mul (measurable_pi_apply i)).mul (measurable_pi_apply j)

/-- **Rademacher HTE variance formula** (corrected `main.tex` Theorem `thm:hte_var`, line 260):
for $V > 0$ independent $d$-dimensional Rademacher probe vectors $v_1, \dots, v_V$,
$$\mathbb{V}\left[\frac{1}{V}\sum_{k=1}^V v_k^{\mathsf{T}} A v_k\right]
  = \frac{1}{V} \sum_{i \ne j} (A_{ij}^2 + A_{ij} A_{ji}).$$ -/
theorem variance_hteTraceEst_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ} (hV : 0 < V)
    {v : Fin V → Ω → Fin d → ℝ} (hv : ∀ k : Fin V, IsRademacherVector P (v k))
    (hindep : iIndepFun (fun k ω ↦ v k ω) P) (A : Matrix (Fin d) (Fin d) ℝ) :
    variance (fun ω ↦ hteTraceEst A V (fun k ↦ v k ω)) P =
      (1 / (V : ℝ)) *
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (A i j ^ 2 + A i j * A j i) := by
  set X : Fin V → Ω → ℝ := fun k ω ↦ quadForm A (v k ω)
  have hX_meas : ∀ k : Fin V, AEMeasurable (X k) P := by
    intro k
    refine (measurable_quadForm A).comp_aemeasurable ?_
    exact aemeasurable_pi_iff.mpr fun i ↦ (hv k).aemeasurable_coord i
  have hX_memLp : ∀ k : Fin V, MemLp (X k) 2 P := by
    intro k
    set M : ℝ := ∑ i : Fin d, ∑ j : Fin d, |A i j|
    refine memLp_of_bounded (a := -M) (b := M) ?_ (hX_meas k).aestronglyMeasurable 2
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin d, v k ω i = 1 ∨ v k ω i = -1 :=
      ae_all_iff.mpr fun i ↦ (hv k).ae_eq_one_or_neg_one i
    filter_upwards [hall] with ω hω
    rw [Set.mem_Icc]
    have habs : |X k ω| ≤ M := by
      simp only [X, quadForm_apply, M]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hvi : |v k ω i| = 1 := by rcases hω i with h | h <;> simp [h]
      have hvj : |v k ω j| = 1 := by rcases hω j with h | h <;> simp [h]
      simp [abs_mul, hvi, hvj]
    exact ⟨by linarith [neg_abs_le (X k ω)], (le_abs_self (X k ω)).trans habs⟩
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ ↦ quadForm A) (fun _ ↦ measurable_quadForm A)
  have hV_ne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hV)
  simp_rw [hteTraceEst_def]
  rw [variance_const_mul, variance_fun_sum hX_memLp]
  have hcov : ∀ k : Fin V,
      (∑ l : Fin V, cov[X k, X l; P]) = Var[X k; P] := by
    intro k
    rw [Finset.sum_eq_single k]
    · exact covariance_self (hX_meas k)
    · intro l _ hlk
      exact (hX_indep.indepFun hlk.symm).covariance_eq_zero (hX_memLp k) (hX_memLp l)
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hvar_k : ∀ k : Fin V, Var[X k; P] =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (A i j ^ 2 + A i j * A j i) :=
    fun k ↦ (hv k).variance_quadForm A
  simp_rw [hcov, hvar_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hV_ne]

/-- For symmetric matrices $A^{\mathsf{T}} = A$ (such as Hessians of smooth functions), the
Rademacher HTE variance simplifies to $\frac{2}{V} \sum_{i \ne j} A_{ij}^2$
(`main.tex` line 278). -/
theorem variance_hteTraceEst_rademacher_of_isSymm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ} (hV : 0 < V)
    {v : Fin V → Ω → Fin d → ℝ} (hv : ∀ k : Fin V, IsRademacherVector P (v k))
    (hindep : iIndepFun (fun k ω ↦ v k ω) P) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    variance (fun ω ↦ hteTraceEst A V (fun k ↦ v k ω)) P =
      (2 / (V : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
  rw [variance_hteTraceEst_rademacher hV hv hindep A]
  have hsymm : ∀ i j : Fin d, A i j ^ 2 + A i j * A j i = 2 * A i j ^ 2 := by
    intro i j
    have hji : A j i = A i j := congr_fun (congr_fun hA i) j
    rw [hji]
    ring
  simp_rw [hsymm, ← Finset.mul_sum]
  ring

/-- **Remark 2** (`main.tex` line 267): if $A$ is diagonal ($A_{ij} = 0$ for all $i \ne j$), then
the Rademacher HTE trace estimator has zero variance. -/
theorem variance_hteTraceEst_rademacher_eq_zero_of_diag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ} (hV : 0 < V)
    {v : Fin V → Ω → Fin d → ℝ} (hv : ∀ k : Fin V, IsRademacherVector P (v k))
    (hindep : iIndepFun (fun k ω ↦ v k ω) P) (A : Matrix (Fin d) (Fin d) ℝ)
    (hdiag : ∀ i j : Fin d, i ≠ j → A i j = 0) :
    variance (fun ω ↦ hteTraceEst A V (fun k ↦ v k ω)) P = 0 := by
  rw [variance_hteTraceEst_rademacher hV hv hindep A]
  suffices hzero : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (A i j ^ 2 + A i j * A j i)) = 0 by
    rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [hdiag i j hij, hdiag j i hij.symm]

/-- Formula printed in `main.tex` Theorem `thm:hte_var` (line 260), which omits the
off-diagonal cross term $A_{ij} A_{ji}$. -/
@[expose] noncomputable def htePaperFormula (A : Matrix (Fin d) (Fin d) ℝ) (V : ℕ) : ℝ :=
  (1 / (V : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, A i j ^ 2

theorem htePaperFormula_def (A : Matrix (Fin d) (Fin d) ℝ) (V : ℕ) :
    htePaperFormula A V = (1 / (V : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 :=
  rfl

/-- **Counterexample to `main.tex` Theorem `thm:hte_var` (line 260)**:
for $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $V = 1$, the true Rademacher HTE
variance is $4$, whereas $\frac{1}{V} \sum_{i \ne j} A_{ij}^2$ evaluates to $2$. -/
theorem htePaperFormula_counterexample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → Fin 2 → ℝ}
    (hv : IsRademacherVector P v) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
    variance (fun ω ↦ quadForm A (v ω)) P = 4 ∧ htePaperFormula A 1 = 2 := by
  intro A
  rw [hv.variance_quadForm A, htePaperFormula_def]
  constructor
  · simp [A, Fin.sum_univ_two]
    norm_num
  · simp [A, Fin.sum_univ_two]
    norm_num

end RademacherHTEVariance

section TwoDComparisonExamples

/-- First 2D harmonic comparison solution $f_1(x_0, x_1) = -k x_0^2 + k x_1^2$
(`main.tex` line 277). -/
@[expose] noncomputable def exampleSol1 (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -k * x 0 ^ 2 + k * x 1 ^ 2

theorem exampleSol1_def (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    exampleSol1 k x = -k * x 0 ^ 2 + k * x 1 ^ 2 :=
  rfl

/-- Second 2D harmonic comparison solution $f_2(x_0, x_1) = k x_0 x_1$ (`main.tex` line 278). -/
@[expose] noncomputable def exampleSol2 (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  k * x 0 * x 1

theorem exampleSol2_def (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    exampleSol2 k x = k * x 0 * x 1 :=
  rfl

/-- Third 2D harmonic comparison solution $f_3(x_0, x_1) = k(-x_0^2 + x_1^2 + x_0 x_1)$
(`main.tex` line 279). -/
@[expose] noncomputable def exampleSol3 (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  k * (-x 0 ^ 2 + x 1 ^ 2 + x 0 * x 1)

theorem exampleSol3_def (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    exampleSol3 k x = k * (-x 0 ^ 2 + x 1 ^ 2 + x 0 * x 1) :=
  rfl

private noncomputable def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordCLM i x = x i :=
  rfl

private lemma coordCLM_single_one {d : ℕ} (i j : Fin d) :
    coordCLM i (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  rw [coordCLM_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
  (coordCLM i).contDiff

private lemma partialDeriv_of_hasFDerivAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f f' x) (i : Fin d) :
    partialDeriv i f x = f' (EuclideanSpace.single i 1) := by
  rw [partialDeriv_def, hf.fderiv]

private lemma laplacian_eq_trace_coordHessianMatrix {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian f x = (coordHessianMatrix f x).trace := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff]
  simp only [Matrix.trace, Matrix.diag, coordHessianMatrix_apply, EuclideanSpace.basisFun_apply]
  rfl

private lemma hasFDerivAt_exampleSol1 (k : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (exampleSol1 k)
      ((-2 * k * y 0) • coordCLM 0 + (2 * k * y 1) • coordCLM 1) y := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -k * z 0 ^ 2)
      ((-k) • (((2 : ℕ) • y 0 ^ 1) • coordCLM 0)) y :=
    ((hasFDerivAt_coord 0 y).pow 2).const_mul (-k)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ k * z 1 ^ 2)
      (k • (((2 : ℕ) • y 1 ^ 1) • coordCLM 1)) y :=
    ((hasFDerivAt_coord 1 y).pow 2).const_mul k
  have h01 := h0.add h1
  have hf_eq :
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ -k * z 0 ^ 2) +
        fun z : EuclideanSpace ℝ (Fin 2) ↦ k * z 1 ^ 2) = exampleSol1 k := by
    ext z
    rfl
  rw [hf_eq] at h01
  convert h01 using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one]
  ring

private lemma partialDeriv_exampleSol1_zero (k : ℝ) :
    partialDeriv 0 (exampleSol1 k) = fun y ↦ -2 * k * y 0 := by
  ext y
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_exampleSol1 k y) 0]
  simp [coordCLM_single_one]

private lemma partialDeriv_exampleSol1_one (k : ℝ) :
    partialDeriv 1 (exampleSol1 k) = fun y ↦ 2 * k * y 1 := by
  ext y
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_exampleSol1 k y) 1]
  simp [coordCLM_single_one]

private lemma hasFDerivAt_exampleSol2 (k : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (exampleSol2 k)
      ((k * y 1) • coordCLM 0 + (k * y 0) • coordCLM 1) y := by
  have hmul := ((hasFDerivAt_coord 0 y).const_mul k).mul (hasFDerivAt_coord 1 y)
  have hf_eq :
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ k * z 0) *
        fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) = exampleSol2 k := by
    ext z
    rfl
  rw [hf_eq] at hmul
  convert hmul using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_exampleSol2_zero (k : ℝ) :
    partialDeriv 0 (exampleSol2 k) = fun y ↦ k * y 1 := by
  ext y
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_exampleSol2 k y) 0]
  simp [coordCLM_single_one]

private lemma partialDeriv_exampleSol2_one (k : ℝ) :
    partialDeriv 1 (exampleSol2 k) = fun y ↦ k * y 0 := by
  ext y
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_exampleSol2 k y) 1]
  simp [coordCLM_single_one]

private lemma contDiff_exampleSol1 (k : ℝ) : ContDiff ℝ 2 (exampleSol1 k) :=
  (contDiff_const.mul ((contDiff_coord 0).pow 2)).add
    (contDiff_const.mul ((contDiff_coord 1).pow 2))

private lemma contDiff_exampleSol2 (k : ℝ) : ContDiff ℝ 2 (exampleSol2 k) :=
  (contDiff_const.mul (contDiff_coord 0)).mul (contDiff_coord 1)

private lemma coordHessianMatrix_exampleSol1 (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordHessianMatrix (exampleSol1 k) x = !![-2 * k, 0; 0, 2 * k] := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two, coordHessianMatrix_apply, partialDeriv_exampleSol1_zero,
    partialDeriv_exampleSol1_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 0 x).const_mul (-2 * k)) 0]
    simp [coordCLM_single_one]
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 1 x).const_mul (2 * k)) 0]
    simp [coordCLM_single_one]
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 0 x).const_mul (-2 * k)) 1]
    simp [coordCLM_single_one]
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 1 x).const_mul (2 * k)) 1]
    simp [coordCLM_single_one]

private lemma coordHessianMatrix_exampleSol2 (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordHessianMatrix (exampleSol2 k) x = !![0, k; k, 0] := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two, coordHessianMatrix_apply, partialDeriv_exampleSol2_zero,
    partialDeriv_exampleSol2_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 1 x).const_mul k) 0]
    simp [coordCLM_single_one]
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 0 x).const_mul k) 0]
    simp [coordCLM_single_one]
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 1 x).const_mul k) 1]
    simp [coordCLM_single_one]
  · rw [partialDeriv_of_hasFDerivAt ((hasFDerivAt_coord 0 x).const_mul k) 1]
    simp [coordCLM_single_one]

private lemma coordHessianMatrix_exampleSol3 (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordHessianMatrix (exampleSol3 k) x = !![-2 * k, k; k, 2 * k] := by
  have heq : exampleSol3 k = exampleSol1 k + exampleSol2 k := by
    ext y
    simp only [Pi.add_apply, exampleSol3_def, exampleSol1_def, exampleSol2_def]
    ring
  have hdiff1 : Differentiable ℝ (exampleSol1 k) :=
    (contDiff_exampleSol1 k).differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (exampleSol2 k) :=
    (contDiff_exampleSol2 k).differentiable (by norm_num)
  have hp_add : ∀ j : Fin 2,
      partialDeriv j (exampleSol3 k) =
        partialDeriv j (exampleSol1 k) + partialDeriv j (exampleSol2 k) := by
    intro j
    ext y
    rw [heq, partialDeriv_def, fderiv_add (hdiff1 y) (hdiff2 y), Pi.add_apply, add_apply,
      ← partialDeriv_def, ← partialDeriv_def]
  have hdiff_p1 : ∀ j : Fin 2, Differentiable ℝ (partialDeriv j (exampleSol1 k)) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [partialDeriv_exampleSol1_zero]
      exact (contDiff_const.mul (contDiff_coord 0)).differentiable (by norm_num)
    · rw [partialDeriv_exampleSol1_one]
      exact (contDiff_const.mul (contDiff_coord 1)).differentiable (by norm_num)
  have hdiff_p2 : ∀ j : Fin 2, Differentiable ℝ (partialDeriv j (exampleSol2 k)) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [partialDeriv_exampleSol2_zero]
      exact (contDiff_const.mul (contDiff_coord 1)).differentiable (by norm_num)
    · rw [partialDeriv_exampleSol2_one]
      exact (contDiff_const.mul (contDiff_coord 0)).differentiable (by norm_num)
  ext i j
  rw [coordHessianMatrix_apply, hp_add j, partialDeriv_def,
    fderiv_add (hdiff_p1 j x) (hdiff_p2 j x), add_apply]
  have h1 := congr_fun (congr_fun (coordHessianMatrix_exampleSol1 k x) i) j
  have h2 := congr_fun (congr_fun (coordHessianMatrix_exampleSol2 k x) i) j
  simp only [coordHessianMatrix_apply, partialDeriv_def] at h1 h2
  rw [h1, h2]
  revert i j
  simp [Fin.forall_fin_two]

private lemma fin2_erase_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide

private lemma fin2_erase_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

/-- **2D Comparison Example 1** (`main.tex` line 277):
for $f_1(x_0, x_1) = -k x_0^2 + k x_1^2$, we have $\Delta f_1(x) = 0$, while for $B = 1$ and
$V = 1$, SDGD has variance $16 k^2$ (from $\frac{d}{B} A_{ii} = \pm 4k$) and Rademacher HTE has
variance $0$. -/
theorem exampleSol1_laplacian_and_variances {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Fin 1 → Ω → Fin 2 → ℝ}
    (hv : ∀ j : Fin 1, IsRademacherVector P (v j))
    (hindep : iIndepFun (fun j ω ↦ v j ω) P)
    (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (exampleSol1 k) x = 0 ∧
      sdgdVariance (coordHessianMatrix (exampleSol1 k) x) 1 = 16 * k ^ 2 ∧
      variance (fun ω ↦ hteTraceEst (coordHessianMatrix (exampleSol1 k) x) 1
        (fun j ↦ v j ω)) P = 0 := by
  have hhess := coordHessianMatrix_exampleSol1 k x
  have htr : (coordHessianMatrix (exampleSol1 k) x).trace = 0 := by
    rw [hhess]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [laplacian_eq_trace_coordHessianMatrix (contDiff_exampleSol1 k) x, htr]
  · rw [sdgdVariance_eq_diagonal_spread _ (by omega) (by omega) (by omega), htr, hhess,
      Fin.sum_univ_two]
    simp
    ring
  · rw [variance_hteTraceEst_rademacher (by omega) hv hindep _, hhess, Fin.sum_univ_two,
      fin2_erase_zero, fin2_erase_one]
    simp

/-- **2D Comparison Example 2** (`main.tex` line 278):
for $f_2(x_0, x_1) = k x_0 x_1$, we have $\Delta f_2(x) = 0$, while for $B = 1$ and $V = 1$,
SDGD has variance $0$ and Rademacher HTE has variance $4 k^2$. -/
theorem exampleSol2_laplacian_and_variances {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Fin 1 → Ω → Fin 2 → ℝ}
    (hv : ∀ j : Fin 1, IsRademacherVector P (v j))
    (hindep : iIndepFun (fun j ω ↦ v j ω) P)
    (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (exampleSol2 k) x = 0 ∧
      sdgdVariance (coordHessianMatrix (exampleSol2 k) x) 1 = 0 ∧
      variance (fun ω ↦ hteTraceEst (coordHessianMatrix (exampleSol2 k) x) 1
        (fun j ↦ v j ω)) P = 4 * k ^ 2 := by
  have hhess := coordHessianMatrix_exampleSol2 k x
  have htr : (coordHessianMatrix (exampleSol2 k) x).trace = 0 := by
    rw [hhess]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [laplacian_eq_trace_coordHessianMatrix (contDiff_exampleSol2 k) x, htr]
  · rw [sdgdVariance_eq_diagonal_spread _ (by omega) (by omega) (by omega), htr, hhess,
      Fin.sum_univ_two]
    simp
  · rw [variance_hteTraceEst_rademacher (by omega) hv hindep _, hhess, Fin.sum_univ_two,
      fin2_erase_zero, fin2_erase_one]
    simp
    ring

/-- **2D Comparison Example 3** (`main.tex` line 279):
for $f_3(x_0, x_1) = k(-x_0^2 + x_1^2 + x_0 x_1)$, we have $\Delta f_3(x) = 0$, while for
$B = 1$ and $V = 1$, SDGD has variance $16 k^2$ (from $\frac{d}{B} A_{ii} = \pm 4k$) and
Rademacher HTE has variance $4 k^2$. -/
theorem exampleSol3_laplacian_and_variances {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Fin 1 → Ω → Fin 2 → ℝ}
    (hv : ∀ j : Fin 1, IsRademacherVector P (v j))
    (hindep : iIndepFun (fun j ω ↦ v j ω) P)
    (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (exampleSol3 k) x = 0 ∧
      sdgdVariance (coordHessianMatrix (exampleSol3 k) x) 1 = 16 * k ^ 2 ∧
      variance (fun ω ↦ hteTraceEst (coordHessianMatrix (exampleSol3 k) x) 1
        (fun j ↦ v j ω)) P = 4 * k ^ 2 := by
  have heq : exampleSol3 k = fun y ↦ exampleSol1 k y + exampleSol2 k y := by
    ext y
    simp only [exampleSol3_def, exampleSol1_def, exampleSol2_def]
    ring
  have hcd : ContDiff ℝ 2 (exampleSol3 k) := by
    rw [heq]
    exact ContDiff.add (contDiff_exampleSol1 k) (contDiff_exampleSol2 k)
  have hhess := coordHessianMatrix_exampleSol3 k x
  have htr : (coordHessianMatrix (exampleSol3 k) x).trace = 0 := by
    rw [hhess]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [laplacian_eq_trace_coordHessianMatrix hcd x, htr]
  · rw [sdgdVariance_eq_diagonal_spread _ (by omega) (by omega) (by omega), htr, hhess,
      Fin.sum_univ_two]
    simp
    ring
  · rw [variance_hteTraceEst_rademacher (by omega) hv hindep _, hhess, Fin.sum_univ_two,
      fin2_erase_zero, fin2_erase_one]
    simp
    ring

end TwoDComparisonExamples

end

end Papers.arxiv_2312_14499
