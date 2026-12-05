module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Striegel, Göran Kauermann, Jonas
   Biehler, "Weighted high dimensional data reduction of finite Element Features -- An
   Application on High Pressure of an Abdominal Aortic Aneurysm", arXiv:2305.03732,
   https://arxiv.org/abs/2305.03732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03732.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Stress Exceedance Frequencies and Graph Gaussian Kernel Weights

Formalization of Sections 2 and 3 of `arXiv:2305.03732v1`
(`paper_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2305_03732.exceedanceFrequency_nonneg`,
  `Papers.arxiv_2305_03732.exceedanceFrequency_le_one`,
  `Papers.arxiv_2305_03732.exceedanceFrequency_antitone_threshold`: bounds and monotonicity for
  empirical high-stress exceedance frequencies $f(s_j)$.
- `Papers.arxiv_2305_03732.gaussianGraphKernel_pos`,
  `Papers.arxiv_2305_03732.gaussianGraphKernel_le_one`,
  `Papers.arxiv_2305_03732.gaussianGraphKernel_lt_one_of_ne`: positivity and strict decay of
  the Gaussian graph-geodesic kernel $K_\sigma(s_j, s_l)$ on connected graphs.
- `Papers.arxiv_2305_03732.kernelSmoothingMatrix_nonneg`,
  `Papers.arxiv_2305_03732.kernelSmoothingMatrix_row_sum`,
  `Papers.arxiv_2305_03732.smoothedWeights_le_one`: row-stochasticity and bounds for the
  Nadaraya–Watson smoothing matrix $S(\sigma^2)$ and smoothed weights $w = S(\sigma^2) f$.
- `Papers.arxiv_2305_03732.normalizedWeights_nonneg`,
  `Papers.arxiv_2305_03732.sum_normalizedWeights_eq_one`: simplex normalization of weights.
- `Papers.arxiv_2305_03732.literalKernelFormula_eq_self`,
  `Papers.arxiv_2305_03732.exists_literalKernelFormula_ne_smoothedWeights`,
  `Papers.arxiv_2305_03732.exists_exceedanceFrequency_literalKernelFormula_ne_smoothedWeights`:
  formal comparison between the literal numerator in the printed smoothing display and
  $S(\sigma^2) f$.

## Source correspondence

- `paper_arxiv.tex`: equation (1) (Section 2), equations (2)–(3) in Section 3 ("Modeling of the
  weights"), and weight simplex normalization in Section 4.1 ("Basis Definition").

## Formalization notes

- In `paper_arxiv.tex` (Section 3, equation (2)), the Gaussian kernel display prints
  $\mathrm{dist}(s_j, s_i)$ with an unbound subscript $s_i$; `gaussianGraphKernel` repairs this to
  $\mathrm{dist}(s_j, s_l)$.
- In `paper_arxiv.tex` (Section 3, equation (3)), the numerator of the kernel smoothing display
  prints $\bm{f}(s_j)$ instead of $\bm{f}(s_l)$, which evaluates identically to $\bm{f}(s_j)$
  rather than the matrix-vector product $\bm{S}(\sigma^2)\bm{f}$ on the next line. Both the
  literal evaluation and the intended Nadaraya–Watson formula are formalized below; see
  `Papers/arxiv_2305_03732/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2305_03732

open Finset Matrix SimpleGraph

section ExceedanceFrequency

variable {ι V : Type*}

/-- Empirical exceedance frequencies are always non-negative. -/
theorem exceedanceFrequency_nonneg (S_train : Finset ι) (Y : ι → V → ℝ) (q : ℝ) (j : V) :
    0 ≤ exceedanceFrequency S_train Y q j := by
  rw [exceedanceFrequency_def]
  positivity

/-- Empirical exceedance frequencies never exceed `1`. -/
theorem exceedanceFrequency_le_one (S_train : Finset ι) (Y : ι → V → ℝ) (q : ℝ) (j : V) :
    exceedanceFrequency S_train Y q j ≤ 1 := by
  rw [exceedanceFrequency_def]
  by_cases hS : S_train.card = 0
  · simp [hS]
  · have hpos : (0 : ℝ) < S_train.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (card_filter_le _ _)

/-- Raising the threshold `q₁ ≤ q₂` decreases or preserves the exceedance frequency. -/
theorem exceedanceFrequency_antitone_threshold (S_train : Finset ι) (Y : ι → V → ℝ)
    {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (j : V) :
    exceedanceFrequency S_train Y q₂ j ≤ exceedanceFrequency S_train Y q₁ j := by
  rw [exceedanceFrequency_def, exceedanceFrequency_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro k hk
  simp only [mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_le_of_lt hq hk.2⟩

/-- If no training realization exceeds `q` at vertex `j`, the exceedance frequency is `0`. -/
theorem exceedanceFrequency_eq_zero_of_forall_le (S_train : Finset ι) (Y : ι → V → ℝ) (q : ℝ)
    (j : V) (h : ∀ k ∈ S_train, Y k j ≤ q) :
    exceedanceFrequency S_train Y q j = 0 := by
  rw [exceedanceFrequency_def]
  have hemp : (S_train.filter fun k ↦ q < Y k j) = ∅ := by
    rw [filter_eq_empty_iff]
    exact fun k hk ↦ not_lt.mpr (h k hk)
  simp [hemp]

/-- If every training realization in a nonempty sample exceeds `q` at `j`, the frequency is `1`. -/
theorem exceedanceFrequency_eq_one_of_forall_gt {S_train : Finset ι} (hS : S_train.Nonempty)
    (Y : ι → V → ℝ) (q : ℝ) (j : V) (h : ∀ k ∈ S_train, q < Y k j) :
    exceedanceFrequency S_train Y q j = 1 := by
  rw [exceedanceFrequency_def]
  have hall : (S_train.filter fun k ↦ q < Y k j) = S_train :=
    filter_true_of_mem h
  have hne : (S_train.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [hall, div_self hne]

end ExceedanceFrequency

section GaussianGraphKernel

variable {V : Type*} (G : SimpleGraph V)

/-- The Gaussian graph kernel is strictly positive everywhere. -/
theorem gaussianGraphKernel_pos (σ : ℝ) (i j : V) :
    0 < gaussianGraphKernel G σ i j := by
  rw [gaussianGraphKernel_def]
  exact Real.exp_pos _

/-- The Gaussian graph kernel is bounded above by `1`. -/
theorem gaussianGraphKernel_le_one (σ : ℝ) (i j : V) :
    gaussianGraphKernel G σ i j ≤ 1 := by
  rw [gaussianGraphKernel_def, Real.exp_le_one_iff]
  have hnum : 0 ≤ (G.dist i j : ℝ) ^ 2 := sq_nonneg _
  have hden : 0 ≤ 2 * σ ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden

/-- On a connected graph with nonzero bandwidth `σ`, distinct vertices have kernel value
strictly less than `1`. -/
theorem gaussianGraphKernel_lt_one_of_ne (hG : G.Connected) {σ : ℝ} (hσ : σ ≠ 0)
    {i j : V} (hne : i ≠ j) :
    gaussianGraphKernel G σ i j < 1 := by
  rw [gaussianGraphKernel_def, Real.exp_lt_one_iff]
  have hdist : G.dist i j ≠ 0 := mt (hG.dist_eq_zero_iff).mp hne
  have hnum : (0 : ℝ) < (G.dist i j : ℝ) ^ 2 := by positivity
  have hden : (0 : ℝ) < 2 * σ ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- On the diagonal `i = j`, the Gaussian graph kernel evaluates to `1`. -/
@[simp, grind =]
theorem gaussianGraphKernel_self (σ : ℝ) (i : V) :
    gaussianGraphKernel G σ i i = 1 := by
  simp [gaussianGraphKernel_def]

/-- The Gaussian graph kernel is symmetric: `K_σ(i, j) = K_σ(j, i)`. -/
theorem gaussianGraphKernel_symm (σ : ℝ) (i j : V) :
    gaussianGraphKernel G σ i j = gaussianGraphKernel G σ j i := by
  simp [gaussianGraphKernel_def, SimpleGraph.dist_comm]

variable [Fintype V]

/-- Every row sum of the Gaussian graph kernel is at least `1` (from the diagonal term `l = i`). -/
theorem one_le_kernelRowSum (σ : ℝ) (i : V) :
    1 ≤ kernelRowSum G σ i := by
  rw [kernelRowSum_def, ← gaussianGraphKernel_self G σ i]
  exact Finset.single_le_sum (fun l _ ↦ (gaussianGraphKernel_pos G σ i l).le) (mem_univ i)

/-- Every row sum of the Gaussian graph kernel is strictly positive. -/
theorem kernelRowSum_pos (σ : ℝ) (i : V) :
    0 < kernelRowSum G σ i :=
  lt_of_lt_of_le zero_lt_one (one_le_kernelRowSum G σ i)

/-- All entries of the kernel smoothing matrix `S(σ²)` are non-negative. -/
theorem kernelSmoothingMatrix_nonneg (σ : ℝ) (i l : V) :
    0 ≤ kernelSmoothingMatrix G σ i l := by
  rw [kernelSmoothingMatrix_apply]
  exact div_nonneg (gaussianGraphKernel_pos G σ i l).le (kernelRowSum_pos G σ i).le

/-- Each row of the kernel smoothing matrix `S(σ²)` sums to `1` (row-stochasticity). -/
theorem kernelSmoothingMatrix_row_sum (σ : ℝ) (i : V) :
    ∑ l : V, kernelSmoothingMatrix G σ i l = 1 := by
  calc ∑ l : V, kernelSmoothingMatrix G σ i l
    _ = ∑ l : V, gaussianGraphKernel G σ i l * (kernelRowSum G σ i)⁻¹ := by
      simp [kernelSmoothingMatrix_apply, div_eq_mul_inv]
    _ = (∑ l : V, gaussianGraphKernel G σ i l) * (kernelRowSum G σ i)⁻¹ := by
      rw [Finset.sum_mul]
    _ = 1 := by
      rw [← kernelRowSum_def]
      exact mul_inv_cancel₀ (kernelRowSum_pos G σ i).ne'

/-- The all-ones vector is invariant under `S(σ²)`: `S(σ²) *ᵥ 1 = 1`. -/
@[simp]
theorem kernelSmoothingMatrix_mulVec_one (σ : ℝ) :
    kernelSmoothingMatrix G σ *ᵥ 1 = 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, kernelSmoothingMatrix_row_sum]

/-- Kernel smoothing preserves non-negativity of the input vector `f`. -/
theorem smoothedWeights_nonneg (σ : ℝ) {f : V → ℝ} (hf : ∀ l, 0 ≤ f l) (i : V) :
    0 ≤ smoothedWeights G σ f i := by
  rw [smoothedWeights_apply]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (kernelSmoothingMatrix_nonneg G σ i l) (hf l)

/-- Kernel smoothing preserves upper bounds `f l ≤ M` at every vertex. -/
theorem smoothedWeights_le_of_forall_le (σ : ℝ) {f : V → ℝ} {M : ℝ} (hf : ∀ l, f l ≤ M) (i : V) :
    smoothedWeights G σ f i ≤ M := by
  rw [smoothedWeights_apply]
  calc ∑ l : V, kernelSmoothingMatrix G σ i l * f l
    _ ≤ ∑ l : V, kernelSmoothingMatrix G σ i l * M :=
      Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (hf l) (kernelSmoothingMatrix_nonneg G σ i l)
    _ = (∑ l : V, kernelSmoothingMatrix G σ i l) * M := by rw [← Finset.sum_mul]
    _ = M := by rw [kernelSmoothingMatrix_row_sum, one_mul]

/-- Kernel smoothing preserves lower bounds `m ≤ f l` at every vertex. -/
theorem le_smoothedWeights_of_forall_le (σ : ℝ) {f : V → ℝ} {m : ℝ} (hf : ∀ l, m ≤ f l) (i : V) :
    m ≤ smoothedWeights G σ f i := by
  rw [smoothedWeights_apply]
  calc m = (∑ l : V, kernelSmoothingMatrix G σ i l) * m := by
        rw [kernelSmoothingMatrix_row_sum, one_mul]
    _ = ∑ l : V, kernelSmoothingMatrix G σ i l * m := by rw [Finset.sum_mul]
    _ ≤ ∑ l : V, kernelSmoothingMatrix G σ i l * f l :=
      Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (hf l) (kernelSmoothingMatrix_nonneg G σ i l)

/-- In particular, smoothing empirical exceedance frequencies produces values in `[0, 1]`. -/
theorem smoothedWeights_le_one (σ : ℝ) {f : V → ℝ} (hf : ∀ l, f l ≤ 1) (i : V) :
    smoothedWeights G σ f i ≤ 1 :=
  smoothedWeights_le_of_forall_le G σ hf i

/-- Literal evaluation of the printed numerator `(∑ l, K_σ(j, l) * f(j)) / (∑ l, K_σ(j, l))`
collapses identically to the unsmoothed value `f(j)`. -/
theorem literalKernelFormula_eq_self (σ : ℝ) (f : V → ℝ) (j : V) :
    (∑ l : V, gaussianGraphKernel G σ j l * f j) /
      (∑ l : V, gaussianGraphKernel G σ j l) = f j := by
  rw [← Finset.sum_mul, ← kernelRowSum_def, mul_div_cancel_left₀ _ (kernelRowSum_pos G σ j).ne']

/-- On a 2-vertex path graph `Fin 2` with `f = ![1, 0]` and `σ = 1`, the Nadaraya–Watson
smoothed weight `(S(σ²) f)(1)` is strictly positive while the literal formula gives `f(1) = 0`. -/
theorem exists_literalKernelFormula_ne_smoothedWeights :
    ∃ (G : SimpleGraph (Fin 2)) (σ : ℝ) (f : Fin 2 → ℝ) (j : Fin 2),
      (∑ l : Fin 2, gaussianGraphKernel G σ j l * f j) /
        (∑ l : Fin 2, gaussianGraphKernel G σ j l) ≠
        smoothedWeights G σ f j := by
  refine ⟨⊤, 1, ![1, 0], 1, ?_⟩
  rw [literalKernelFormula_eq_self, smoothedWeights_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero, ne_eq]
  have hnum : 0 < kernelSmoothingMatrix (⊤ : SimpleGraph (Fin 2)) 1 1 0 := by
    rw [kernelSmoothingMatrix_apply]
    exact div_pos (gaussianGraphKernel_pos _ _ _ _) (kernelRowSum_pos _ _ _)
  linarith

/-- Even under all standing assumptions (`G` connected, `S_train` nonempty, `σ > 0`, and `f`
given by `exceedanceFrequency`), the literal Section 3 line 404 display differs from
`smoothedWeights G σ f`. -/
theorem exists_exceedanceFrequency_literalKernelFormula_ne_smoothedWeights :
    ∃ (G : SimpleGraph (Fin 2)) (S_train : Finset (Fin 1)) (Y : Fin 1 → Fin 2 → ℝ)
      (q σ : ℝ) (j : Fin 2),
      let f := exceedanceFrequency S_train Y q
      G.Connected ∧ S_train.Nonempty ∧ 0 < σ ∧
        (∑ l : Fin 2, gaussianGraphKernel G σ j l * f j) /
          (∑ l : Fin 2, gaussianGraphKernel G σ j l) ≠
          smoothedWeights G σ f j := by
  refine ⟨⊤, Finset.univ, fun _ ↦ ![1, 0], 0, 1, 1, ?_⟩
  refine ⟨SimpleGraph.connected_top, Finset.univ_nonempty, one_pos, ?_⟩
  have hf0 : exceedanceFrequency (Finset.univ : Finset (Fin 1)) (fun _ ↦ ![1, 0]) 0 0 = 1 := by
    refine exceedanceFrequency_eq_one_of_forall_gt Finset.univ_nonempty _ _ _ ?_
    intro k _
    simp
  have hf1 : exceedanceFrequency (Finset.univ : Finset (Fin 1)) (fun _ ↦ ![1, 0]) 0 1 = 0 := by
    refine exceedanceFrequency_eq_zero_of_forall_le _ _ _ _ ?_
    intro k _
    simp
  rw [literalKernelFormula_eq_self, smoothedWeights_apply, Fin.sum_univ_two, hf0, hf1]
  simp only [mul_one, mul_zero, add_zero, ne_eq]
  have hnum : 0 < kernelSmoothingMatrix (⊤ : SimpleGraph (Fin 2)) 1 1 0 := by
    rw [kernelSmoothingMatrix_apply]
    exact div_pos (gaussianGraphKernel_pos _ _ _ _) (kernelRowSum_pos _ _ _)
  linarith

end GaussianGraphKernel

section NormalizedWeights

variable {V : Type*} [Fintype V]

/-- Normalized weights are non-negative whenever `w` is entrywise non-negative. -/
theorem normalizedWeights_nonneg {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (j : V) :
    0 ≤ normalizedWeights w j := by
  rw [normalizedWeights_apply]
  exact div_nonneg (hw j) (Finset.sum_nonneg fun i _ ↦ hw i)

/-- Normalized weights sum to `1` whenever the total weight `∑ i, w i` is nonzero. -/
theorem sum_normalizedWeights_eq_one {w : V → ℝ} (hsum : ∑ i : V, w i ≠ 0) :
    ∑ j : V, normalizedWeights w j = 1 := by
  simp_rw [normalizedWeights_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hsum

end NormalizedWeights

end Papers.arxiv_2305_03732
